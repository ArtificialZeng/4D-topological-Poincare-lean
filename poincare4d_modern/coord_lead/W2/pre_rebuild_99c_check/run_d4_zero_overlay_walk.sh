#!/usr/bin/env zsh
# Strictly zero-overlay D4 verification of ScratchRootCheck.lean + walk_root.lean.part
# Usage: zsh coord_lead/W2/pre_rebuild_99c_check/run_d4_zero_overlay_walk.sh
set -eu
R=/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182
P="$R/poincare4d_modern"
PRE="$P/coord_lead/W2/pre_rebuild_99c_check"
TMP="$PRE/.tmp_walk_uncond.lean"

cp "$PRE/ScratchRootCheckUncond.lean.tmpl" "$PRE/ScratchRootCheck.lean"
cp "$PRE/ScratchRootCheck.lean" "$TMP"
python3 - "$P/coord_lead/tools/walk_root.lean.part" >> "$TMP" <<'PY'
import sys
part = open(sys.argv[1], encoding="utf-8").read()
print()
print(part.replace("__ROOTNAME__", "Poincare4DModern.PreRootCheck.scratch_poincare_4d_topological_uncond"))
PY

LP="$PRE/out:$P/coord_lead/root_rebuild_out"
for d in "$R"/stable435/formal/.lake/packages/*/.lake/build/lib/lean; do
  [ -d "$d" ] && LP="$LP:$d"
done
echo "ZERO_OVERLAY_LEAN_PATH=$LP"
# Guard against any forbidden overlay path (check each LEAN_PATH entry individually)
for entry in ${(s/:/)LP}; do
  case "$entry" in
    *"poincare4d_modern/.lake/build"*|*"Accept/.direct"*|*"A9/.direct"*|*"vendor/"*)
      echo "ERROR: FORBIDDEN OVERLAY ENTRY IN LEAN_PATH: $entry" >&2
      exit 99
      ;;
  esac
done

zsh "$R/tmp/lean_slot_exec.sh" env LEAN_PATH="$LP" "$R/toolchains/lean-4.35.0-darwin_aarch64/bin/lean" \
  -Dpp.unicode.fun=true -DautoImplicit=false -DmaxSynthPendingDepth=3 "$TMP"
rm -f "$TMP"
