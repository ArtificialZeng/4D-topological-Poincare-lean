#!/usr/bin/env bash
# Reproduce the DS-026 build from the committed sources.
# Usage: bash build.sh <output-dir>
# The DS-025 modules are rebuilt first (they are the frozen dependency).
set -euo pipefail
OUT="${1:?usage: bash build.sh <output-dir>}"
HERE="$(cd "$(dirname "$0")" && pwd)"
LEAN="${LEAN:-/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean}"
BASE="$(python3 -c "import json;d=json.load(open('${HERE}/../../../coord/handoffs/DS-026-environment.json'));print(d['LEAN_PATH'])")"
mkdir -p "$OUT"
# the frozen DS-025 sources
cp "$HERE"/../DS-025-top-cell-shell/TopCellShell.lean "$OUT"/
cp "$HERE"/ModelIsotopy.lean "$OUT"/
cp "$HERE"/TopCellIsotopy.lean "$OUT"/
cp "$HERE"/TopCellShellIsotopySpec.lean "$OUT"/
cp "$HERE"/Contract.lean "$OUT"/
for f in TopCellShell ModelIsotopy TopCellIsotopy TopCellShellIsotopySpec Contract; do
  echo "== $f"
  ( cd "$OUT" && LEAN_PATH="$OUT:$BASE" "$LEAN" --root=. -DautoImplicit=false "$f.lean" -o "$OUT/$f.olean" )
done
echo "DS-026 rebuild complete in $OUT"
