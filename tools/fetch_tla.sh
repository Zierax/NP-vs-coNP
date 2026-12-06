#!/usr/bin/env bash
set -euo pipefail

WORK_DIR="./tools"
mkdir -p "$WORK_DIR"
cd "$WORK_DIR"

# Resolve the latest tla2tools.jar release asset URL via the GitHub API.
API_URL="https://api.github.com/repos/tlaplus/tlaplus/releases/latest"
JAR_URL="$(curl -fsSL "$API_URL" | sed -n 's/.*"browser_download_url": *"\([^"]*tla2tools\.jar\)".*/\1/p' | head -1)"

if [ -z "$JAR_URL" ]; then
    echo "ERROR: could not resolve tla2tools.jar URL from GitHub API" >&2
    exit 1
fi

echo "Resolved tla2tools.jar URL: $JAR_URL"
curl -fsSL -o tla2tools.jar "$JAR_URL"
ls -la tla2tools.jar

echo "=== TLC version check ==="
java -jar tla2tools.jar 2>&1 | head -8 || true
