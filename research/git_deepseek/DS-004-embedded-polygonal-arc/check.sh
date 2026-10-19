#!/bin/bash
# Development compile only. Official evidence is produced by tools/lean_check.py.
old=/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182
LEAN=$old/toolchains/lean-4.35.0-darwin_aarch64/bin/lean
P=$old/stable435/formal/.lake/packages
PATHV=""
for d in "$P"/*; do [ -d "$d/.lake/build/lib/lean" ] && PATHV="$PATHV:$d/.lake/build/lib/lean"; done
export LEAN_PATH="$P/mathlib/.lake/build/lib/lean:$old/stable435/formal/.lake/build/lib/lean:$old/toolchains/lean-4.35.0-darwin_aarch64/lib/lean$PATHV"
cd "$(dirname "$0")"
exec "$LEAN" -DautoImplicit=false -DmaxHeartbeats=2000000 "$@"
