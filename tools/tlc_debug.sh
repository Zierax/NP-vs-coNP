#!/usr/bin/env bash
# R74 helper: run one TLC module and show the full output (for debugging).
# Usage:  bash tools/tlc_debug.sh <CfgName> [ModuleName]
#   defaults ModuleName to CfgName when omitted.
set -u
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CFG="$1"
MOD="${2:-$1}"
cd "$HERE" || exit 2
java -jar tools/tla2tools.jar -config "tla/$CFG.cfg" "tla/$MOD.tla" 2>&1 | head -60
