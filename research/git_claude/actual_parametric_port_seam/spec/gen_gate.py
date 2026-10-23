"""Generate source/GateParametricPortSeam.lean from my accepted global-negative gate (cd6042b6a): strict frozen-target
collaring clause, exact upstream producer clause, private/generated counts, this scope's names. Root's uncommitted
draft modules (StageRay*) are asserted NOT imported."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', 'cd6042b6a:research/git_claude/actual_global_port_negative/'
                             'source/GateGlobalPortNegative.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`GlobalPortNegativeTarget, `GlobalPortNegativeRaw,
    `GlobalPortNegative, `GateGlobalPortNegative]''', '''#[`ParametricPortSeamTarget, `ParametricPortSeamRaw,
    `ParametricPortSeam, `GateParametricPortSeam]''')
audit = audit.replace('`GateGlobalPortNegative\n', '`GateParametricPortSeam\n')
assert 'GateGlobalPortNegative' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualGlobalPortNegativeProof.globalPortNegativeTarget_holds\n',
            '  let root := `Poincare4D.ActualParametricPortSeamProof.parametricPortSeamTarget_holds\n')
audit = one(audit, '  for t in [`Poincare4D.ActualGlobalPortNegativeNext.globalPortNegativeTarget] do',
            '  for t in [`Poincare4D.ActualParametricPortSeamNext.parametricPortSeamTarget] do')
i = audit.index("  -- root's in-development positive-injection module is NOT imported")
j = audit.index('  -- collaring-type names: allowed ONLY')
audit = audit[:i] + '''  -- root's UNCOMMITTED Stage ray drafts (actual_finite_stage_mapping_cylinder) are NOT imported
  for m in [`StageRayOverlap, `StageRayPasting, `StageRayPieces, `StageRaySpine] do
    if moduleNames.contains m then throwError "Unexpectedly imported live module: {m}"
    liftIO <| IO.println s!"NOT-IMPORTED\\t{m}"
  let required : Array Name := #[`Poincare4D.ActualParametricPortSeamNext.radialMark,
    `Poincare4D.ActualGlobalPortRay.globalRay,
    `Poincare4D.ActualGlobalPortRay.annularBase,
    `Poincare4D.ActualGlobalPortRay.globalRay_param,
    `Poincare4D.ActualGlobalPortRay.globalRay_exterior,
    `Poincare4D.ActualOriginalPortRay.portRay_inner,
    `Poincare4D.ActualStageSpineRelativeCollapse.widePositiveChart_restrict,
    `Poincare4D.ActualMultiportAnnularProof.annulusHomeomorph_apply,
    `Poincare4D.CoreFramedTubeBridge.explicitAttachMap,
    `Poincare4D.FiniteCorrectedOuterMark.correctedMark,
    `Poincare4D.FiniteCorrectedOuterMark.torusBoundary,
    `Poincare4D.ActualKinkyBlockMappingCylinder.blockRay,
    `Poincare4D.ActualKinkyBlockCorner.actualKinkyCornerTarget_holds,
    `Poincare4D.FiniteKinkRetraction.homotopyFun_outerMark,
    `Poincare4D.ActualKinkyBlockFiberedCollapse.markingTwist_contraction,
    `Poincare4D.ActualExteriorPortRaysProof.negative_mem_exterior,
    `Poincare4D.ActualMultiportAnnularProof.cut_eq]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import ParametricPortSeam
import ParametricPortSeamRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-PARAMETRIC-PORT-SEAM.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`ParametricPortSeamTarget` and `ParametricPortSeamRaw`, the proof `ParametricPortSeam`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - the frozen `radialMark`;
  - root's actual `globalRay`, `annularBase`, `globalRay_param`, `globalRay_exterior`, `portRay_inner` and
    `widePositiveChart_restrict`;
  - the original `explicitAttachMap`, `correctedMark`, `torusBoundary` and `blockRay`, the block corner and
    `homotopyFun_outerMark`;
  - root's `markingTwist_contraction` (`50123c16d`);
  - my `annulusHomeomorph_apply`, `negative_mem_exterior` and `cut_eq`.
- Root's uncommitted `StageRay*` drafts are not imported.
- Collaring-type names: the frozen target contains none, and producer-closure names (if any) occur only via canonical
  `nodeBlock`.

NOT claimed: the Stage global pasting (root's), the all-height Stage MC, infinite Casson, DET, the original theorem. -/

#print axioms Poincare4D.ActualParametricPortSeamProof.parametricPortSeamTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualParametricPortSeamGate
open Poincare4D.ActualParametricPortSeamNext
open Poincare4D.ActualParametricPortSeamProof (parametricPortSeamTarget_holds)

example : parametricPortSeamTarget := parametricPortSeamTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_parametricPortSeam : parametricPortSeamTarget := parametricPortSeamTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw parametricPortSeamTarget_holds

end Poincare4D.ActualParametricPortSeamGate

''' + audit
open(os.path.join(src, 'GateParametricPortSeam.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
