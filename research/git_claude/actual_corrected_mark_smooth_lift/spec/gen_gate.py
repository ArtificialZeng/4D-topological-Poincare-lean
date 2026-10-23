"""Generate source/GateCorrectedMarkSmoothLift.lean from my accepted seam-corner gate (3576b7b30): exact upstream
producer clause, private/generated counts, nodeBlock-only frozen-target collaring clause, this scope's names.

The gate throws if any module of root's parent-side periodic smooth pieces (`BoundarySmoothPieces*`; Gate-001 used the wrong substring `PeriodicBoundarySmooth`, kept as a receipt), interior smooth
atlas (`InteriorSmooth`), live collar or boundary-layer scopes is imported."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', '3576b7b30:research/git_claude/actual_seam_corner_locus/'
                             'source/GateSeamCornerLocus.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`SeamCornerLocusTarget, `SeamCornerLocusRaw,
    `SeamCornerLocus, `GateSeamCornerLocus]''', '''#[`CorrectedMarkSmoothLiftTarget, `CorrectedMarkSmoothLiftRaw,
    `CorrectedMarkSmoothLift, `GateCorrectedMarkSmoothLift]''')
audit = audit.replace('`GateSeamCornerLocus\n', '`GateCorrectedMarkSmoothLift\n')
assert 'GateSeamCornerLocus' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualSeamCornerLocusProof.seamCornerLocusTarget_holds\n',
            '  let root := `Poincare4D.ActualCorrectedMarkSmoothLiftProof.correctedMarkSmoothLiftTarget_holds\n')
audit = one(audit, '`Poincare4D.ActualSeamCornerLocusNext.seamCornerLocusTarget',
            '`Poincare4D.ActualCorrectedMarkSmoothLiftNext.correctedMarkSmoothLiftTarget')
i = audit.index("  -- root's interior smooth atlas")
j = audit.index('  -- collaring-type names: allowed ONLY')
audit = audit[:i] + '''  -- root's parent-side periodic pieces, interior smooth atlas, collar and boundary-layer scopes are NOT imported
  for m in moduleNames do
    if (m.toString.splitOn "BoundarySmoothPieces").length > 1 || (m.toString.splitOn "InteriorSmooth").length > 1 ||
        (m.toString.splitOn "PositiveStageCollar").length > 1 || (m.toString.splitOn "StageBoundaryLayers").length > 1 then
      throwError "Unexpectedly imported root module: {m}"
  for m in [`BoundarySmoothPiecesMain, `BoundarySmoothPiecesCells, `BoundarySmoothPiecesMaps,
      `FiniteInteriorSmoothMain, `PositiveStageCollarMain] do
    liftIO <| IO.println s!"NOT-IMPORTED\\t{m}"
  let required : Array Name := #[`Poincare4D.ActualCorrectedMarkSmoothLiftNext.lift,
    `Poincare4D.ActualCorrectedMarkSmoothLiftNext.physical,
    `Complex.contDiff_exp,
    `Circle.coe_exp,
    `Circle.exp_add,
    `Circle.exp_intCast_mul,
    `Poincare4D.FiniteCorrectedOuterMark.markingTwist,
    `Poincare4D.FiniteCorrectedOuterMark.markingTwist_base,
    `Poincare4D.FiniteCorrectedOuterMark.markingTwist_normal_parameter,
    `Poincare4D.FiniteCorrectedOuterMark.markingTwist_norm,
    `Poincare4D.FiniteCorrectedOuterMark.markingTwist_boundary_iff,
    `Poincare4D.FiniteCorrectedOuterMark.correctedMark,
    `Poincare4D.FiniteCorrectedOuterMark.correction,
    `Poincare4D.FiniteOuterCoordinates.circleCoordinate_symm_coe,
    `Poincare4D.FiniteOuterTorusTwist.phaseCoordinate_real,
    `Poincare4D.FiniteKinkPorts.outerMark,
    `Poincare4D.FiniteKinkPlumbing.outsideInclusion]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import CorrectedMarkSmoothLift
import CorrectedMarkSmoothLiftRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-CORRECTED-MARK-SMOOTH-LIFT.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`CorrectedMarkSmoothLiftTarget` and `CorrectedMarkSmoothLiftRaw`, the proof `CorrectedMarkSmoothLift`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, an unsafe constant in the producer closure, or an imported module of root's
parent periodic pieces, interior smooth atlas, collar or boundary-layer scopes.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - the frozen `lift` and `physical`;
  - `Complex.contDiff_exp`, `Circle.coe_exp`, `Circle.exp_add` and `Circle.exp_intCast_mul`;
  - the canonical `markingTwist`, `markingTwist_base`/`_normal_parameter`/`_norm`/`_boundary_iff`, `correctedMark`,
    `correction`, `circleCoordinate_symm_coe` and `phaseCoordinate_real`;
  - the canonical outside representative `FiniteKinkPorts.outerMark` and `FiniteKinkPlumbing.outsideInclusion`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

NOT claimed: a smooth Stage structure, K1/K3 framing, Whitney/DET, Casson standardness, 4.3. -/

#print axioms Poincare4D.ActualCorrectedMarkSmoothLiftProof.correctedMarkSmoothLiftTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCorrectedMarkSmoothLiftGate
open Poincare4D.ActualCorrectedMarkSmoothLiftNext
open Poincare4D.ActualCorrectedMarkSmoothLiftProof (correctedMarkSmoothLiftTarget_holds)

example : correctedMarkSmoothLiftTarget := correctedMarkSmoothLiftTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_correctedMarkSmoothLift : correctedMarkSmoothLiftTarget := correctedMarkSmoothLiftTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw correctedMarkSmoothLiftTarget_holds

end Poincare4D.ActualCorrectedMarkSmoothLiftGate

''' + audit
open(os.path.join(src, 'GateCorrectedMarkSmoothLift.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
