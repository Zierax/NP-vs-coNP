#!/usr/bin/env bash
# R74: run TLC over every TLA+ module in this directory and record the real
# verdict. Converts the "claimed PASS" entries of ALL.md 18.2 into evidence.
#
# Usage (from WSL):
#   bash tools/run_all_tlc.sh            # all modules
#   bash tools/run_all_tlc.sh IPSFermatBlock   # one module
set -u

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
JAR="$HERE/tools/tla2tools.jar"
TLA="$HERE/tla"
LOGDIR="$HERE"

if [ ! -f "$JAR" ]; then
  echo "FATAL: $JAR not found" >&2
  exit 2
fi

run_one () {
  local name="$1" cfg="$TLA/$1.cfg" mod="$TLA/$1.tla"
  if [ ! -f "$cfg" ] || [ ! -f "$mod" ]; then
    echo "SKIP $name (missing .cfg or .tla)"
    return 0
  fi
  echo "=============================================================="
  echo "RUN  $name"
  echo "=============================================================="
  local out rc
  out="$(cd "$HERE" && timeout 900 java -XX:+UseParallelGC -jar "$JAR" \
          -config "$cfg" "$mod" 2>&1)"
  rc=$?
  local verdict="UNKNOWN"
  if [ $rc -eq 124 ]; then verdict="TIMEOUT(900s)"
  elif echo "$out" | grep -q "Model checking completed. No error has been found"; then verdict="PASS"
  elif echo "$out" | grep -qi "Invariant .* is violated"; then verdict="VIOLATION"
  elif [ $rc -ne 0 ]; then verdict="ERROR(rc=$rc)"
  fi
  echo "$out" | grep -E "distinct states|states generated|No error|Invariant|Error|error" | head -8
  echo ">>> $name : $verdict (exit $rc)"
  echo
}

if [ $# -gt 0 ]; then
  for m in "$@"; do run_one "$m"; done
else
  for f in "$TLA"/*.tla; do
    run_one "$(basename "$f" .tla)"
  done
fi
