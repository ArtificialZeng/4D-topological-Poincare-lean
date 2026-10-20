#!/bin/bash
# Build unbuilt DifferentialGeometry library modules (in dependency order) into my own objects dir.
B=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/actual-signed-coface-build
T=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_coface_small_radius_transport/objects
SRC=/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry
LEAN=$(python3 -c "import json;print(json.load(open('$B/environment.json'))['lean'])")
BASE=$(python3 -c "import json;print(json.load(open('$B/environment.json'))['LEAN_PATH'])")
OVL=$B/dg-overlay
export LEAN_PATH="$B/objects:$OVL:$T:$BASE"
unset LEAN_SYSROOT LEAN_SRC_PATH
S=$B
while read m; do
  rel=${m//.//}
  f=$SRC/$rel.lean
  out=$OVL/$rel.olean
  if [ -f "$out" ]; then echo "SKIP $m"; continue; fi
  mkdir -p "$(dirname "$out")"
  start=$(date +%s)
  (cd $SRC && "$LEAN" -DautoImplicit=false -DmaxSynthPendingDepth=3 -DmaxHeartbeats=8000000 --root=$SRC "$f" -o "$out" > $B/dg-last.log 2>&1)
  e=$?
  echo "$m exit=$e secs=$(( $(date +%s) - start ))"
  if [ $e -ne 0 ]; then head -30 $B/dg-last.log; rm -f "$out"; exit 1; fi
done < $B/dg-overlay-modules.txt
echo ALLDONE
