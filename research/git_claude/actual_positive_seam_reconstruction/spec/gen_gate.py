"""Generate source/GatePositiveSeamReconstruction.lean from my accepted parametric-seam gate (29618909f): strict
frozen-target collaring clause, exact upstream producer clause, private/generated counts, this scope's names. EVERY
imported module whose name starts with `StageRay` (root's uncommitted drafts) makes the gate throw."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', '29618909f:research/git_claude/actual_parametric_port_seam/'
                             'source/GateParametricPortSeam.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`ParametricPortSeamTarget, `ParametricPortSeamRaw,
    `ParametricPortSeam, `GateParametricPortSeam]''', '''#[`PositiveSeamReconstructionTarget, `PositiveSeamReconstructionRaw,
    `PositiveSeamReconstruction, `GatePositiveSeamReconstruction]''')
audit = audit.replace('`GateParametricPortSeam\n', '`GatePositiveSeamReconstruction\n')
assert 'GateParametricPortSeam' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualParametricPortSeamProof.parametricPortSeamTarget_holds\n',
            '  let root := `Poincare4D.ActualPositiveSeamReconstructionProof.positiveSeamReconstructionTarget_holds\n')
audit = one(audit, '  for t in [`Poincare4D.ActualParametricPortSeamNext.parametricPortSeamTarget] do',
            '  for t in [`Poincare4D.ActualPositiveSeamReconstructionNext.positiveSeamReconstructionTarget] do')
i = audit.index("  -- root's UNCOMMITTED Stage ray drafts")
j = audit.index('  -- collaring-type names: allowed ONLY')
audit = audit[:i] + '''  -- root's UNCOMMITTED Stage ray drafts (actual_finite_stage_mapping_cylinder/StageRay*) are NOT imported
  for m in moduleNames do
    if (m.toString.splitOn "StageRay").length > 1 then throwError "Unexpectedly imported live draft: {m}"
  for m in [`StageRayCover, `StageRayNegative, `StageRayOverlap, `StageRayPasting, `StageRayPieces,
      `StageRaySeam, `StageRaySpine] do
    liftIO <| IO.println s!"NOT-IMPORTED\\t{m}"
  let required : Array Name := #[`Poincare4D.ActualParametricPortSeamNext.radialMark,
    `Poincare4D.ActualParametricPortSeamProof.parent_seam,
    `Poincare4D.ActualParametricPortSeamProof.child_block_seam,
    `Poincare4D.ActualParametricPortSeamProof.child_global_seam,
    `Poincare4D.ActualGlobalPortRay.globalRay,
    `Poincare4D.ActualGlobalPortRay.globalRay_injOn_positive,
    `Poincare4D.ActualGlobalPortRay.globalRay_time_zero_of_core,
    `Poincare4D.ActualKinkyBlockMappingCylinder.blockRay,
    `Poincare4D.ActualKinkyBlockMappingCylinder.blockRay_positive,
    `Poincare4D.ActualKinkyBlockMappingCylinder.positiveRay_injective,
    `Poincare4D.ActualKinkyBlockMappingCylinder.positiveRay_away,
    `Poincare4D.ActualReembeddingContract.coreBoundary_subset_core,
    `Poincare4D.ActualMultiportCoreNDR.allPortSpine,
    `Poincare4D.ExplicitFiniteGeneratorTubes.center,
    `Poincare4D.CoreFramedTubeBridge.explicitAttachMap,
    `Poincare4D.FiniteCorrectedOuterMark.correctedMark,
    `Poincare4D.FiniteCorrectedOuterMark.torusBoundary]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import PositiveSeamReconstruction
import PositiveSeamReconstructionRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-POSITIVE-SEAM-RECONSTRUCTION.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`PositiveSeamReconstructionTarget` and `PositiveSeamReconstructionRaw`, the proof `PositiveSeamReconstruction`, and
this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, an unsafe constant in the producer closure, or ANY imported `StageRay*`
module.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - my committed `radialMark` and the forward `parent_seam`/`child_block_seam`/`child_global_seam` (`29618909f`);
  - root's actual `globalRay`, `globalRay_injOn_positive` and `globalRay_time_zero_of_core`;
  - the block MC's `blockRay`, `blockRay_positive`, `positiveRay_injective` and `positiveRay_away`;
  - the original `coreBoundary_subset_core`, `allPortSpine`, `center`, `explicitAttachMap`, `correctedMark` and
    `torusBoundary`.
- Collaring-type names: the frozen target contains none, and producer-closure names (if any) occur only via canonical
  `nodeBlock`.

NOT claimed: the Stage positive-time injectivity (root's), the full Stage MC, framing, infinite Casson/DET/product, the
original theorem. -/

#print axioms Poincare4D.ActualPositiveSeamReconstructionProof.positiveSeamReconstructionTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPositiveSeamReconstructionGate
open Poincare4D.ActualPositiveSeamReconstructionNext
open Poincare4D.ActualPositiveSeamReconstructionProof (positiveSeamReconstructionTarget_holds)

example : positiveSeamReconstructionTarget := positiveSeamReconstructionTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_positiveSeamReconstruction : positiveSeamReconstructionTarget := positiveSeamReconstructionTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw positiveSeamReconstructionTarget_holds

end Poincare4D.ActualPositiveSeamReconstructionGate

''' + audit
open(os.path.join(src, 'GatePositiveSeamReconstruction.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
