#!/bin/zsh
# usage: gate_C.sh <worker scope> <GateName> <namespace of the scene constant> [<namespace of the package constant>]
# The lead's gate for task C of round 18 (same checks for both models): T1, the three closed terms of T2 and T3 with the
# exact statements of the brief, elaborated in the context of the statements; kernel re-check of the importers of
# PlacementGeometry.
cd /Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch
SP=/private/tmp/claude-502/-Users-zeng-Lean4D-worktrees-claude/8d7177f7-d0b0-45ee-ac5f-f61ce3a9d2e1/scratchpad
scope=$1; gate=$2; ns=$3; pns=${4:-$3}
T3='5 ≤ bActiveModelSceneR5F.slabCount ∧ (0 < bActiveModelSceneR5F.Bcount 1) ∧ (∀ i, PathConnectedSpace (bActiveModelSceneR5F.Xmiddle i)) ∧ (bActiveModelPackageR5F.middle.Bpair 1 0).first ≠ (bActiveModelPackageR5F.middle.Bpair 1 0).second ∧ (∀ i x, bActiveModelSceneR5F.charBHeight i x = bActiveModelSceneR5F.Bcut1 i) ∧ (∀ i x, bActiveModelSceneR5F.charXHeight i x = bActiveModelSceneR5F.Xcut1 i) ∧ (∀ i, Bijective (bActiveModelSceneR5F.unverifiedMap i)) ∧ (∀ i j, RelativeGaugeExtension (rootR_pos _) (bActiveModelPackageR5F.towers.minusSourceFraming i j).read.seamGauge (bActiveModelPackageR5F.towers.minusSourceFraming i j).read.outerGauge) ∧ (∀ i j, RelativeGaugeExtension (rootR_pos _) (bActiveModelPackageR5F.towers.minusTargetFraming i j).read.seamGauge (bActiveModelPackageR5F.towers.minusTargetFraming i j).read.outerGauge) ∧ (∀ i j, range (bActiveModelPackageR5F.middle.BminusCollar i j).frame ⊆ bActiveModelPackageR5F.middle.BminusCarrier i j)'
date -u +"start %FT%TZ"
LEAD_GATE_MAX_SECONDS=5400 python3 tools/mkgate.py "$scope" "$gate" "$scope/environment/environment.json" \
  --prelude-file $SP/prelude_C.lean \
  --expect Poincare4D.H3Y.activePackageR5F_inhabited "∃ S : Poincare4D.H3Y.H3SceneR5F, Poincare4D.H3Y.ActivePackageR5F S" \
  --expect $ns.bActiveModelSceneR5F "H3SceneR5F" \
  --expect $pns.bActiveModelPackageR5F "PackageR5F bActiveModelSceneR5F" \
  --expect Poincare4D.H3Y.bActiveModel_is_active "ActivePackageR5F bActiveModelSceneR5F" \
  --expect Poincare4D.H3Y.bActiveModel_obstruction_free "$T3" \
  --recheck-importers PlacementGeometry 2>&1 \
  | grep -E "ACCEPT|_OK|_PASS|exit_code|error|FAILED|_FAIL|Nonstandard|UNKNOWN|Unsafe|Missing|WORKER_MODULES|WATCHDOG|does not|EXPECT" | cut -c1-1200
echo "rc=${pipestatus[1]}"; date -u +"end %FT%TZ"
