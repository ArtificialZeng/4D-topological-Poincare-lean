"""Generate source/GateStageNegativeCorner.lean from my accepted finite-stage-atlas gate (4f238add9), whose audit
already contains the EXACT upstream collaring check (Gate-002 there), with this scope's owned modules, producer,
required and avoided names."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', '4f238add9:research/git_claude/actual_finite_stage_atlas/'
                             'source/GateFiniteStageAtlas.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
OWN = '''#[`StageNegativeCornerTarget, `StageNegativeCornerRaw, `StageNegativeCorner,
    `GateStageNegativeCorner]'''
audit = one(audit, '''#[`FiniteStageAtlasTarget, `FiniteStageAtlasRaw, `StageOffSeam,
    `StageAtlasAssembly, `FiniteStageAtlas, `GateFiniteStageAtlas]''', OWN)
audit = audit.replace('`GateFiniteStageAtlas\n', '`GateStageNegativeCorner\n')
assert 'GateFiniteStageAtlas' not in audit, 'leftover module name'
audit = one(audit, '  let root := `Poincare4D.ActualFiniteStageAtlasProof.finiteStageAtlasTarget_holds\n',
            '  let root := `Poincare4D.ActualStageNegativeCornerProof.stageNegativeCornerTarget_holds\n')
audit = one(audit, '''  for t in [`Poincare4D.ActualFiniteStageAtlasNext.finiteStageAtlasTarget,
      `Poincare4D.ActualFiniteStageAtlasNext.finiteStageAssemblyTarget] do''',
'''  for t in [`Poincare4D.ActualStageNegativeCornerNext.stageNegativeCornerTarget] do''')
i = audit.index('  -- not routed through the OLD finite attachment atlas')
j = audit.index('  -- collaring-type names: allowed ONLY')
audit = audit[:i] + '''  -- root's live, unfrozen MC geometry module is NOT imported; the MC presentation is not used
  for m in [`StageMappingCylinderGeometry] do
    if moduleNames.contains m then throwError "Unexpectedly imported live module: {m}"
    liftIO <| IO.println s!"NOT-IMPORTED\\t{m}"
  let forbidden : Array Name := #[`Poincare4D.ActualFiniteStageMappingCylinder.StageMappingCylinderPresentation.corner_eq,
    `Poincare4D.ActualFiniteStageMappingCylinder.finiteStageMappingCylinderTarget]
  for f in forbidden do
    unless env.contains f do throwError "Forbidden name not in the environment (typo guard): {f}"
    if seen.contains f then throwError "A forbidden producer is used: {f}"
    liftIO <| IO.println s!"AVOIDS\\t{f}"
  let required : Array Name := #[`Poincare4D.ActualFiniteStageMappingCylinder.positiveBoundary,
    `Poincare4D.ActualFiniteStageMappingCylinder.negativeFace,
    `Poincare4D.ActualCorrectedInfiniteCasson.stageRootMark,
    `Poincare4D.ActualKinkyBlockCorner.actualKinkyCornerTarget_holds,
    `Poincare4D.ActualFiniteStageOffSeam.offSeam_boundary_iff,
    `Poincare4D.ActualFiniteStageOffSeam.isOpen_offSeamSet,
    `Poincare4D.ActualFiniteStageOffSeam.offSeam_subset_range,
    `Poincare4D.ActualFiniteStageOffSeam.same_level,
    `Poincare4D.ActualFiniteStageOffSeam.adjacent_level,
    `Poincare4D.ActualFiniteStageOffSeam.far_levels,
    `Poincare4D.ActualStageRetainedBoundary.explicit_ne_corrected,
    `Poincare4D.ActualStageRetainedBoundary.stageBlock_mem_iff,
    `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff,
    `Poincare4D.ActualCorrectedInfiniteCasson.isClosedEmbedding_stageBlock]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import StageNegativeCorner
import StageNegativeCornerRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-STAGE-NEGATIVE-CORNER.

It audits ALL declarations of the owned modules (the frozen `StageNegativeCornerTarget` and `StageNegativeCornerRaw`,
the proof `StageNegativeCorner`, this gate).

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The producer closure USES root's literal `positiveBoundary`/`negativeFace`/`stageRootMark`, root's PROVED block corner,
  my open off-seam patch and classification (`4f238add9`), `explicit_ne_corrected`, and the canonical adjacent-block
  relation.
- It AVOIDS the MC presentation's `corner_eq` field and the MC target; root's live `StageMappingCylinderGeometry` is
  not imported.
- Collaring-type names: exact upstream check (only via canonical `nodeBlock`; none in the frozen target; none
  referenced directly by owned declarations).

NOT claimed: full MC, smooth/Kirby structure, Lemma 4.3, DET, the product. -/

#print axioms Poincare4D.ActualStageNegativeCornerProof.stageNegativeCornerTarget_holds

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageNegativeCornerGate
open Poincare4D.ActualStageNegativeCornerNext
open Poincare4D.ActualStageNegativeCornerProof (stageNegativeCornerTarget_holds)

example : stageNegativeCornerTarget := stageNegativeCornerTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_stageNegativeCorner : stageNegativeCornerTarget := stageNegativeCornerTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw stageNegativeCornerTarget_holds

end Poincare4D.ActualStageNegativeCornerGate

''' + audit
open(os.path.join(src, 'GateStageNegativeCorner.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
