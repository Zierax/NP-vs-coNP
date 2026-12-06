#!/usr/bin/env bash
# R74_tla_audit.sh -- the acceptance criterion for the TLA+ backbone.
#
#   bash R74_tla_audit.sh
#   (on Windows, if your shell has no Java:  wsl -e bash R74_tla_audit.sh)
#   exit 0 iff every gate passes
#
# REQUIREMENT: Java (any JDK 11+).  The Python gates need only Python.
#
# THREE things are checked, and the third is the one that matters:
#
#   G-A  every module claimed in ALL.md 18.2 actually PASSES when re-run here.
#   G-B  every PASS is NON-VACUOUS, i.e. explores at least one state.
#        (PHP_PermLB_Bridge explores 0 states and its "PASS" is meaningless.)
#   G-C  the checks are FALSIFIABLE: deliberately corrupted variants of the
#        verified module must FAIL. A verifier that cannot fail proves nothing.
set -u

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
JAR="$HERE/tools/tla2tools.jar"
TLA="$HERE/tla"
TIMEOUT="${TLC_TIMEOUT:-900}"
FAIL=0

if [ ! -f "$JAR" ]; then
  echo "FATAL: $JAR missing." >&2
  echo "       Run tools/fetch_tla.sh to download it." >&2
  exit 2
fi

if ! command -v java >/dev/null 2>&1; then
  echo "FATAL: java not found on PATH." >&2
  echo "       The TLA+ checks need a JDK (11+)." >&2
  echo "       On Windows with WSL, run:  wsl -e bash R74_tla_audit.sh" >&2
  exit 3
fi

run_one () {
  local name="$1" expect="$2" cfgname="${3:-$1}"
  local cfg="$TLA/$cfgname.cfg" mod="$TLA/$name.tla"
  if [ ! -f "$cfg" ] || [ ! -f "$mod" ]; then
    printf '%-24s SKIP (no .cfg/.tla)\n' "$name"; return 0
  fi
  local out rc states verdict
  out="$(cd "$HERE" && timeout "$TIMEOUT" java -XX:+UseParallelGC -jar "$JAR" \
          -config "$cfg" "$mod" 2>&1)"
  rc=$?
  states="$(printf '%s' "$out" | grep -oE '[0-9]+ distinct states found' \
            | head -1 | grep -oE '^[0-9]+' || true)"
  [ -z "${states:-}" ] && states="$(printf '%s' "$out" | grep -oE '[0-9]+ distinct states generated' \
            | head -1 | grep -oE '^[0-9]+' || true)"
  : "${states:=0}"

  if [ "$rc" -eq 124 ]; then verdict="TIMEOUT"
  elif printf '%s' "$out" | grep -qi 'Invariant .* is violated'; then verdict="VIOLATION"
  elif printf '%s' "$out" | grep -q 'Model checking completed. No error has been found'; then verdict="PASS"
  elif printf '%s' "$out" | grep -qiE 'Semantic errors|Parse Error'; then verdict="PARSE_ERROR"
  else verdict="ERROR(rc=$rc)"
  fi

  local flag=""
  case "$expect" in
    PASS)
      if [ "$verdict" != "PASS" ]; then flag="  <-- EXPECTED PASS"; FAIL=1; fi
      if [ "$states" -lt 1 ]; then flag="$flag  <-- VACUOUS (0 states)"; FAIL=1; fi
      ;;
    OBSERVE)
      # informational only: the run is expected to find a violating state in
      # the small universe.  It is NOT a gate (see R79 F14).
      flag="  (not a gate)"
      ;;
    VACUOUS)
      # a KNOWN defect: the module is retained only as evidence for ALL.md 24.2.
      # It must still exhibit the defect, otherwise the record is out of date.
      if [ "$states" -ne 0 ]; then
        flag="  <-- NO LONGER VACUOUS: the R74 finding is stale"; FAIL=1
      else
        flag="  (expected: 0 states -- defect still reproduces)"
      fi
      ;;
    VIOLATION)
      if [ "$verdict" != "VIOLATION" ]; then flag="  <-- CONTROL DID NOT FAIL"; FAIL=1; fi
      ;;
  esac

  printf '%-24s %-11s states=%-6s%s\n' "$name" "$verdict" "$states" "$flag"
}

echo "========================================================================"
echo "G-A / G-B  every claimed module passes AND is non-vacuous"
echo "========================================================================"
# The modules ALL.md 18.2 / R49-R65 credit with a PASS.  IPSModel is checked
# under both field configurations (F_2 default and F_3 override).
run_one IPSModel          PASS
run_one IPSModel          PASS IPSModel_F3
run_one CookReckhow       PASS
run_one AC0FregeToIPS     PASS
run_one EGLTChain         PASS
run_one IPSFermatBlock    PASS
run_one AC0pFregePermChain PASS
run_one FullChain         PASS
run_one PHPThresholdReal  PASS

# R76: the uniformity gap.  C1 (sufficiency) must hold; C2 (necessity) must
# FAIL, and the violating state is the strictness certificate.
# R79: the target reduction.  A (sufficiency, ~Frege p-bounded => ~NP≠coNP)
# must PASS under the simulation premise; NegCtrlTarget must FAIL without it.
# B is an OBSERVATION, not a gate: in this *finite* 2-system universe
# UniformHard is satisfiable; the actual T3 theorem (§26.6) is constructive
# and cannot be finite-model checked (see F14 below).
run_one TargetReductionA  PASS
run_one NegCtrlTarget     VIOLATION

echo
echo "OBSERVATION (not a gate): UniformHard satisfiable in the small B universe"
run_one TargetReductionB OBSERVE

echo
echo "KNOWN DEFECT (ALL.md 24.2) -- expected to stay vacuous:"
run_one PHP_PermLB_Bridge VACUOUS

echo
echo "========================================================================"
echo "G-C  falsifiability: corrupted variants MUST fail"
echo "========================================================================"
echo "(a verifier that cannot fail verifies nothing)"
run_one NegCtrl1 VIOLATION
run_one NegCtrl2 VIOLATION
run_one NegCtrlUniformity VIOLATION

echo
echo "========================================================================"
if [ "$FAIL" -ne 0 ]; then
  echo "RESULT: AUDIT FAILED -- see the flags above"
  echo "========================================================================"
  exit 1
fi
echo "RESULT: ALL TLA+ GATES PASS"
echo "========================================================================"
exit 0
