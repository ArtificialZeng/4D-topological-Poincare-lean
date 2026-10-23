"""Generate source/GateStagePositiveInjection.lean from my accepted reconstruction gate (71a2a46e9): exact upstream
producer clause, private/generated counts, this scope's names.

Two changes:
- The frozen target names root's SEALED `actualRay`, whose definition value reaches canonical `nodeBlock` (through
  root's `rayCompatible`). Its collaring clause is therefore the refined one from my successor gate (277c1cada): every
  such name must lie in closure(actualRay) ∩ closure(nodeBlock).
- Root's uncommitted avoidance modules (`StageSpineSeam*`, `StageRayAway*`) make the gate throw if imported."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', '71a2a46e9:research/git_claude/actual_positive_seam_reconstruction/'
                             'source/GatePositiveSeamReconstruction.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`PositiveSeamReconstructionTarget, `PositiveSeamReconstructionRaw,
    `PositiveSeamReconstruction, `GatePositiveSeamReconstruction]''', '''#[`StagePositiveInjectionTarget, `StagePositiveInjectionRaw,
    `StagePositiveInjection, `GateStagePositiveInjection]''')
audit = audit.replace('`GatePositiveSeamReconstruction\n', '`GateStagePositiveInjection\n')
assert 'GatePositiveSeamReconstruction' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualPositiveSeamReconstructionProof.positiveSeamReconstructionTarget_holds\n',
            '  let root := `Poincare4D.ActualStagePositiveInjectionProof.stagePositiveInjectionTarget_holds\n')
audit = one(audit, '''  for t in [`Poincare4D.ActualPositiveSeamReconstructionNext.positiveSeamReconstructionTarget] do
    for n in (closureOf t).toList do
      if suspicious n then throwError "Collaring-type name in a FROZEN target closure: {n}"
''', '''  let viaRay := closureOf `Poincare4D.ActualFiniteStageRays.actualRay
  let viaNode0 := closureOf `Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock
  let mut tgtUp : Nat := 0
  for n in (closureOf `Poincare4D.ActualStagePositiveInjectionNext.stagePositiveInjectionTarget).toList do
    if suspicious n then
      unless viaRay.contains n && viaNode0.contains n do
        throwError "Collaring-type name in the frozen target NOT via root's sealed actualRay/canonical nodeBlock: {n}"
      tgtUp := tgtUp + 1
  liftIO <| IO.println s!"TARGET-COLLARING\\t{tgtUp}\\tall via root's sealed actualRay and canonical nodeBlock"
''')
audit = one(audit, 'frozen targets: 0; owned direct refs: 0', 'owned direct refs: 0')
i = audit.index("  -- root's UNCOMMITTED Stage ray drafts")
j = audit.index('  -- collaring-type names: allowed ONLY')
audit = audit[:i] + '''  -- root's UNCOMMITTED avoidance modules are NOT imported (the sealed StageRay* modules of f6be9c053 are allowed)
  for m in moduleNames do
    if (m.toString.splitOn "StageSpineSeam").length > 1 || (m.toString.splitOn "StageRayAway").length > 1 then
      throwError "Unexpectedly imported uncommitted avoidance module: {m}"
  for m in [`StageSpineSeam, `StageRayAway] do
    liftIO <| IO.println s!"NOT-IMPORTED\\t{m}"
  for m in [`StageRayPieces, `StageRayPasting, `StageRayOverlap, `StageRaySpine, `StageRaySeam] do
    unless moduleNames.contains m do throwError "Sealed root module not imported: {m}"
    liftIO <| IO.println s!"IMPORTED-SEALED\\t{m}"
  let required : Array Name := #[`Poincare4D.ActualFiniteStageRays.actualRay,
    `Poincare4D.ActualFiniteStageRays.actualRay_local,
    `Poincare4D.ActualFiniteStageRays.piece_cover,
    `Poincare4D.ActualFiniteStageRays.localRay,
    `Poincare4D.ActualFiniteStageRays.cutLift,
    `Poincare4D.ActualFiniteStageRays.positiveLift,
    `Poincare4D.ActualFiniteStageRays.radii,
    `Poincare4D.ActualGlobalPortRay.globalRay_injOn_positive,
    `Poincare4D.ActualPositiveSeamReconstructionProof.parent_reconstruct,
    `Poincare4D.ActualPositiveSeamReconstructionProof.child_global_reconstruct,
    `Poincare4D.ActualPositiveSeamReconstructionProof.child_block_reconstruct,
    `Poincare4D.ActualPositiveSeamReconstructionProof.clock_unique,
    `Poincare4D.ActualPositiveSeamReconstructionProof.blockRay_inj_positive,
    `Poincare4D.ActualFiniteStageOffSeam.same_level,
    `Poincare4D.ActualFiniteStageOffSeam.adjacent_level,
    `Poincare4D.ActualFiniteStageOffSeam.far_levels,
    `Poincare4D.ActualFiniteStageOffSeam.nodeBlock_eq_of_stage,
    `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff,
    `Poincare4D.ActualCorrectedInfiniteCasson.complete_corrected_seam,
    `Poincare4D.ActualCorrectedInfiniteCasson.isClosedEmbedding_stageBlock]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import StagePositiveInjection
import StagePositiveInjectionRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-STAGE-POSITIVE-INJECTION.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`StagePositiveInjectionTarget` and `StagePositiveInjectionRaw`, the proof `StagePositiveInjection`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, an unsafe constant in the producer closure, or an imported uncommitted
avoidance module (`StageSpineSeam*`, `StageRayAway*`).

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - root's sealed `actualRay`, `actualRay_local`, `piece_cover`, `localRay`, `cutLift`, `positiveLift`, `radii` and
    `globalRay_injOn_positive`;
  - my `parent_reconstruct`, `child_global_reconstruct`, `child_block_reconstruct`, `clock_unique` and
    `blockRay_inj_positive` (`71a2a46e9`);
  - the level classification (`same_level`, `adjacent_level`, `far_levels`, `nodeBlock_eq_of_stage`);
  - canonical `adjacent_block_equal_iff`, root's `complete_corrected_seam`, and closed `stageBlock`.
- Collaring-type names:
  - in the frozen target, only via root's sealed `actualRay` and canonical `nodeBlock`;
  - in the producer closure, only via `nodeBlock`;
  - no owned direct reference.

NOT claimed: avoidance, cover and negative fields (root's), the full Stage MC, infinite Casson, DET, the original
theorem. -/

#print axioms Poincare4D.ActualStagePositiveInjectionProof.stagePositiveInjectionTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualStagePositiveInjectionGate
open Poincare4D.ActualStagePositiveInjectionNext
open Poincare4D.ActualStagePositiveInjectionProof (stagePositiveInjectionTarget_holds)

example : stagePositiveInjectionTarget := stagePositiveInjectionTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_stagePositiveInjection : stagePositiveInjectionTarget := stagePositiveInjectionTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw stagePositiveInjectionTarget_holds

end Poincare4D.ActualStagePositiveInjectionGate

''' + audit
open(os.path.join(src, 'GateStagePositiveInjection.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
