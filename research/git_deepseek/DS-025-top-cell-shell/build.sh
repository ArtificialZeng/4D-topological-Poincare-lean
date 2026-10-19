#!/usr/bin/env bash
# Reproduce the DS-025 build from the committed sources.
# Usage: bash build.sh <output-dir>
# Requires: the official Lean 4.35 toolchain and the DS-025 bridge environment
# (coord/handoffs/DS-025-bridge-environment.json for the mainline build path).
set -euo pipefail
OUT="${1:?usage: bash build.sh <output-dir>}"
HERE="$(cd "$(dirname "$0")" && pwd)"
LEAN="${LEAN:-/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean}"
BASE="$(python3 -c "import json;d=json.load(open('${HERE}/../../../coord/handoffs/DS-025-bridge-environment.json'));print(d['LEAN_PATH'])")"
mkdir -p "$OUT"
cp "$HERE"/TopCellShell.lean "$HERE"/ShellConsumer.lean "$HERE"/ShellTrace.lean "$OUT"/
for f in TopCellShell ShellConsumer ShellTrace; do
  echo "== $f"
  ( cd "$OUT" && LEAN_PATH="$OUT:$BASE" "$LEAN" --root=. -DautoImplicit=false "$f.lean" -o "$OUT/$f.olean" )
done
echo "DS-025 rebuild complete in $OUT"
