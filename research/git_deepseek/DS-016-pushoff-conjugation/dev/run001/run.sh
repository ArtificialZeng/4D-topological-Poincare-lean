#!/bin/sh
set -e
SCOPE="$(cd "$(dirname "$0")/../.." && pwd)"
LEAN=/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean
BANK=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/centered_fresh_reference_gate/fresh_gate_02/objects
cd "$SCOPE"
echo "+ $LEAN -DautoImplicit=false -DmaxHeartbeats=20000000 -o dev/run001/objects/PushOffConjugation.olean PushOffConjugation.lean"
LEAN_PATH="$SCOPE/dev/run001/objects:$BANK" "$LEAN" -DautoImplicit=false -DmaxHeartbeats=20000000 -o dev/run001/objects/PushOffConjugation.olean PushOffConjugation.lean
echo "+ $LEAN -DautoImplicit=false -DmaxHeartbeats=20000000 dev/AllOwned.lean"
LEAN_PATH="$SCOPE/dev/run001/objects:$BANK" "$LEAN" -DautoImplicit=false -DmaxHeartbeats=20000000 dev/AllOwned.lean
