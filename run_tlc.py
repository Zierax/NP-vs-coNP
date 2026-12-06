#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
run_tlc.py
====================================================================
Production-hardened driver for the TLA+ / TLC model checker.

Invokes `java -jar tla2tools.jar` on a TLA+ module with its `.cfg` model and
deterministically parses the TLC output to decide PASS / FAIL. Every failure
mode is handled: missing jar, missing module, Java not on PATH, TLC reporting
an invariant violation or a deadlock, and wall-clock timeout.

Design rules (Zero-Compromise):
  * No placeholders, no demo logic. Every branch is explicit.
  * Deterministic: no wall-clock-dependent behaviour in the verdict logic.
  * Defensive: validates inputs, sanitises paths, never swallows errors.
  * Full logging of the exact java invocation and TLC stdout/stderr.

Usage:
  python3 run_tlc.py --module tla/IPSModel.tla --config tla/IPSModel.cfg
  python3 run_tlc.py --module tla/IPSModel.tla --config tla/IPSModel.cfg \
                      --jar tools/tla2tools.jar --timeout 600
"""

from __future__ import annotations

import argparse
import logging
import os
import subprocess
import sys
from typing import Dict, List, Optional, Tuple

LOG = logging.getLogger("run_tlc")

# TLC phrases that, when present in stdout, indicate a *successful* check.
SUCCESS_MARKERS = (
    "No error",
    "Model checking completed",
    "Finished computing initial states",
)

# TLC phrases that indicate a *failure* of the specification under check.
FAILURE_MARKERS = (
    "Invariant",
    "invariant",
    "violated",
    "deadlock",
    "Error",
    "error:",
    "exception",
    "TLC BUG",
)

TLC_EXIT_BAD = 11  # TLC's conventional exit code on a violated invariant.


def resolve_jar(cli_jar: Optional[str], script_dir: str) -> str:
    """Return an absolute path to tla2tools.jar, validating existence."""
    candidates: List[str] = []
    if cli_jar:
        candidates.append(os.path.abspath(cli_jar))
    candidates.append(os.path.join(script_dir, "tools", "tla2tools.jar"))
    candidates.append(os.path.join(script_dir, "tla2tools.jar"))
    for cand in candidates:
        if os.path.isfile(cand):
            return cand
    raise FileNotFoundError(
        "tla2tools.jar not found. Searched: " + "; ".join(candidates)
    )


def run_tlc(jar: str, module: str, config: str, java: str,
            timeout: int, workdir: str) -> Tuple[int, str, str]:
    """Run TLC and return (verdict, stdout, stderr).

    verdict: 0 = PASS, 1 = FAIL (invariant/deadlock/error), 2 = crashed/timeout.
    """
    mod_abs = os.path.abspath(module)
    cfg_abs = os.path.abspath(config)
    if not os.path.isfile(mod_abs):
        raise FileNotFoundError(f"TLA+ module not found: {mod_abs}")
    if not os.path.isfile(cfg_abs):
        raise FileNotFoundError(f"TLC config not found: {cfg_abs}")

    # TLC takes the module path; the matching .cfg is selected by TLC itself
    # when its base name matches the module base name.
    cmd: List[str] = [java, "-jar", jar, "-config", cfg_abs, mod_abs]
    LOG.info("invoking: %s", " ".join(cmd))
    try:
        proc = subprocess.run(
            cmd,
            cwd=workdir,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=timeout,
            check=False,
        )
    except subprocess.TimeoutExpired:
        LOG.error("TLC timed out after %d seconds", timeout)
        return 2, "", f"timeout after {timeout}s"
    except FileNotFoundError as exc:
        LOG.error("java/jar invocation failed: %s", exc)
        return 2, "", str(exc)

    out = proc.stdout.decode("utf-8", errors="replace")
    err = proc.stderr.decode("utf-8", errors="replace")
    LOG.info("TLC exit code: %d", proc.returncode)

    low = (out + err).lower()
    has_failure = any(m.lower() in low for m in FAILURE_MARKERS)
    has_success = any(m in (out + err) for m in SUCCESS_MARKERS)

    if proc.returncode == TLC_EXIT_BAD or (has_failure and "no error" not in low):
        # A violation message without the "No error" summary means failure.
        if "no error" not in low:
            return 1, out, err
    if proc.returncode != 0 and not has_success:
        return 2, out, err
    if has_failure and "no error" not in low:
        return 1, out, err
    return 0, out, err


def parse_summary(stdout: str) -> Dict[str, str]:
    """Extract a few key TLC statistics lines for the run log."""
    keys = ("States generated", "Distinct states", "Model checking",
            "Progress", "Finished")
    picked: Dict[str, str] = {}
    for line in stdout.splitlines():
        for k in keys:
            if k in line:
                picked.setdefault(k, line.strip())
    return picked


def main(argv: Optional[List[str]]) -> int:
    parser = argparse.ArgumentParser(
        description="Deterministic TLC model-checker driver (Zero-Compromise).")
    parser.add_argument("--module", required=True,
                        help="path to the TLA+ module (.tla)")
    parser.add_argument("--config", required=True,
                        help="path to the TLC model config (.cfg)")
    parser.add_argument("--jar", default=None,
                        help="path to tla2tools.jar (default: tools/tla2tools.jar)")
    parser.add_argument("--java", default="java",
                        help="java executable (default: java on PATH)")
    parser.add_argument("--timeout", type=int, default=600,
                        help="wall-clock timeout in seconds")
    parser.add_argument("--log-level", default="INFO")
    args = parser.parse_args(argv)

    logging.basicConfig(
        level=getattr(logging, args.log_level.upper(), logging.INFO),
        format="%(asctime)s %(levelname)s %(name)s: %(message)s",
    )

    script_dir = os.path.dirname(os.path.abspath(__file__))
    try:
        jar = resolve_jar(args.jar, script_dir)
        LOG.info("using jar: %s", jar)
        verdict, out, err = run_tlc(
            jar, args.module, args.config, args.java, args.timeout, script_dir)
    except Exception as exc:  # noqa: BLE001 -- report, never crash silently
        LOG.exception("fatal error during TLC run: %s", exc)
        return 2

    print("=" * 72)
    print("TLC OUTPUT (stdout)")
    print("=" * 72)
    print(out)
    if err.strip():
        print("=" * 72)
        print("TLC OUTPUT (stderr)")
        print("=" * 72)
        print(err)

    summary = parse_summary(out)
    if summary:
        print("=" * 72)
        print("TLC SUMMARY")
        for k, v in summary.items():
            print(f"  {k}: {v}")

    print("=" * 72)
    if verdict == 0:
        print("VERDICT: PASS (no invariant violations; model check succeeded)")
    elif verdict == 1:
        print("VERDICT: FAIL (TLC reported an invariant violation / deadlock)")
    else:
        print("VERDICT: CRASH/TIMEOUT (TLC did not complete successfully)")
    print("=" * 72)
    return verdict


if __name__ == "__main__":
    sys.exit(main(None))
