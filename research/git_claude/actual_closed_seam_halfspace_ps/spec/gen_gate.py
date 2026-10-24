"""Generate source/GateClosedSeamHalfspace.lean from my accepted closed-normal gate (977e69632, Gate-001):
exact upstream producer clause, private/generated counts, nodeBlock-only frozen-target collaring clause, this scope's
names.

These MUST be imported: my sealed `ClosedNormalSeam*` (977e69632) and root's sealed `OutsideSheetTarget` /
`OutsideSheetRank` (6bbdd0c86). Root's `OutsideSheetTarget` imports `FiniteOuterCornerMain`, which TRANSITIVELY imports root's sealed seam-immersion
chain and my earlier sealed scopes. Gate-probe 007 found this; my first exclusion list wrongly forbade them. The gate
therefore enforces an EXACT whitelist of the 33 non-canonical sealed modules, all pinned with matching receipts. It
throws if any module of these is imported:
- root's live concave scopes (`Concave`);
- root's sheet-cover consumers `FiniteBoundaryRegularCover` / `OutsideSheetMain`;
- my `ClosedPortTransitions`;
- the interior atlas, collar or boundary layers.

It also requires root's GLOBAL kernel `physical_derivative_kernel` and `physical_contDiff` to be in the producer
closure; the polar derivative is not re-derived."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', '977e69632:research/git_claude/actual_closed_normal_seam/'
                             'source/GateClosedNormalSeam.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`ClosedNormalSeamTarget, `ClosedNormalSeamRaw,
    `ClosedNormalSeam, `GateClosedNormalSeam]''', '''#[`ClosedSeamHalfspaceTarget, `ClosedSeamHalfspaceRaw,
    `ClosedSeamHalfspace, `GateClosedSeamHalfspace]''')
audit = audit.replace('`GateClosedNormalSeam\n', '`GateClosedSeamHalfspace\n')
assert 'GateClosedNormalSeam' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualClosedNormalSeamProof.closedNormalSeamTarget_holds\n',
            '  let root := `Poincare4D.ActualClosedSeamHalfspaceProof.closedSeamHalfspaceTarget_holds\n')
audit = one(audit, '`Poincare4D.ActualClosedNormalSeamNext.closedNormalSeamTarget',
            '`Poincare4D.ActualClosedSeamHalfspaceNext.closedSeamHalfspaceTarget')
i = audit.index("  -- only canonical suppliers:")
j = audit.index('  -- collaring-type names: allowed ONLY')
REQUIRED = [
    # this scope's frozen objects
    'Poincare4D.ActualClosedSeamHalfspaceNext.domain',
    'Poincare4D.ActualClosedSeamHalfspaceNext.zOf',
    'Poincare4D.ActualClosedSeamHalfspaceNext.wOf',
    'Poincare4D.ActualClosedSeamHalfspaceNext.seamPair',
    'Poincare4D.ActualClosedSeamHalfspaceNext.chartPoint',
    'Poincare4D.ActualClosedSeamHalfspaceNext.halfspaceChart',
    'Poincare4D.ActualClosedSeamHalfspaceNext.lowPhysical',
    'Poincare4D.ActualClosedSeamHalfspaceNext.highPhysical',
    # my sealed closed-normal seam (977e69632)
    'Poincare4D.ActualClosedNormalSeamNext.closedSource',
    'Poincare4D.ActualClosedNormalSeamNext.finiteClosedSeamMap',
    'Poincare4D.ActualClosedNormalSeamProof.isOpenEmbedding_finiteClosedSeamMap',
    'Poincare4D.ActualClosedNormalSeamProof.finite_mem_boundary_iff',
    'Poincare4D.ActualClosedNormalSeamProof.finite_port',
    'Poincare4D.ActualClosedNormalSeamProof.finite_low',
    'Poincare4D.ActualClosedNormalSeamProof.finite_high',
    'Poincare4D.ActualClosedNormalSeamProof.finite_high_coordinates',
    'Poincare4D.ActualClosedNormalSeamProof.portPoint',
    # root's sealed sheet map and GLOBAL kernel (6bbdd0c86)
    'Poincare4D.ActualFiniteOutsideSheetPS.raw',
    'Poincare4D.ActualFiniteOutsideSheetPS.physical',
    'Poincare4D.ActualFiniteOutsideSheetPS.physical_contDiff',
    'Poincare4D.ActualFiniteOutsideSheetPS.physical_derivative_kernel',
    # canonical windows, realization, switch
    'Poincare4D.PlumbingCorner.radialWindow',
    'Poincare4D.PlumbingCorner.isOpenEmbedding_radialWindow',
    'Poincare4D.BoundaryPhaseCoordinates.phaseWindow_coe',
    'Poincare4D.GlobalPlumbingSeam.tubeMap_realization',
    'Poincare4D.PlumbingOrientationTransitions.localChange',
    'Poincare4D.FiniteKinkBoundary.boundarySet',
    'Poincare4D.FiniteKinkPlumbing.localInclusion',
    'Poincare4D.FiniteKinkPlumbing.outsideInclusion',
    'Poincare4D.FiniteKinkPorts.outsidePort',
    'ContinuousLinearEquiv.comp_fderiv',
    'fderiv_add_const',
    'Complex.norm_mul_exp_arg_mul_I',
]
MUST = ['ClosedNormalSeam', 'ClosedNormalSeamTarget', 'OutsideSheetTarget', 'OutsideSheetRank']
# the exact sealed transitive non-canonical import set (found by probe 006-Imp)
WL = ['BoundaryPieceCoordinates', 'BoundaryPieceImmersionMain', 'BoundaryPieceImmersionTarget', 'BoundaryPieceRadial', 'BoundarySmoothPiecesCells', 'BoundarySmoothPiecesMain', 'BoundarySmoothPiecesMaps', 'BoundarySmoothPiecesTarget', 'ClosedNormalSeam', 'ClosedNormalSeamTarget', 'CornerExtensionRank', 'CornerPLCoordinates', 'CornerPolarRank', 'CorrectedMarkSmoothLift', 'CorrectedMarkSmoothLiftTarget', 'CorrectedSeamImmersionMain', 'CorrectedSeamImmersionTarget', 'CorrectedSeamSmoothPieces', 'CorrectedSeamSmoothPiecesTarget', 'FiniteOuterCornerGeometry', 'FiniteOuterCornerMain', 'FiniteOuterCornerTarget', 'OutsideDifferential', 'OutsideJacobian', 'OutsideSheetRank', 'OutsideSheetTarget', 'OutsideStripMain', 'OutsideStripTarget', 'SeamChildImmersion', 'SeamCornerLocus', 'SeamCornerLocusTarget', 'SeamParameters', 'SeamParentImmersion']
audit = audit[:i] + '''  -- required sealed suppliers ARE imported
  for m in [''' + ', '.join('`' + m for m in MUST) + '''] do
    unless moduleNames.contains m do throwError "Sealed supplier module not imported: {m}"
    liftIO <| IO.println s!"IMPORTED-SEALED\\t{m}"
  -- EXACT whitelist of non-canonical imports: the sealed transitive closure of my closed-normal seam and root's
  -- OutsideSheetTarget/Rank (root's outer-corner -> seam-immersion chain and my earlier sealed scopes); every one is
  -- pinned with a matching receipt in SUPPLIER_PINS.json
  let canonRoots : Array Name := #[`Mathlib, `Poincare4D, `DifferentialGeometry, `Lean, `Init, `Std, `Batteries,
    `Aesop, `Qq, `ProofWidgets, `ImportGraph, `LeanSearchClient, `Plausible, `Lake]
  let whitelist : Array Name := #[''' + ', '.join('`' + m for m in WL) + ''']
  let mut noncanon : Nat := 0
  for m in moduleNames do
    unless canonRoots.contains m.getRoot || owned.contains m do
      unless whitelist.contains m do throwError "Non-canonical import outside the sealed whitelist: {m}"
      noncanon := noncanon + 1
    if (m.toString.splitOn "Concave").length > 1 || (m.toString.splitOn "FiniteBoundaryRegularCover").length > 1 ||
        (m.toString.splitOn "OutsideSheetMain").length > 1 || (m.toString.splitOn "ClosedPortTransitions").length > 1 ||
        (m.toString.splitOn "InteriorSmooth").length > 1 || (m.toString.splitOn "PositiveStageCollar").length > 1 ||
        (m.toString.splitOn "StageBoundaryLayers").length > 1 then
      throwError "Unexpectedly imported module: {m}"
  liftIO <| IO.println s!"NONCANONICAL-IMPORTS\\t{noncanon}\\tall in the sealed whitelist"
  for m in [`ConcaveCoverage, `FiniteConcaveCollarMain, `FiniteBoundaryRegularCover, `OutsideSheetMain,
      `ClosedPortTransitions, `FiniteInteriorSmoothMain, `PositiveStageCollarMain] do
    liftIO <| IO.println s!"NOT-IMPORTED\\t{m}"
  let required : Array Name := #[''' + ',\n    '.join('`' + r for r in REQUIRED) + ''']
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import ClosedSeamHalfspace
import ClosedSeamHalfspaceRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-CLOSED-SEAM-HALFSPACE-PS.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`ClosedSeamHalfspaceTarget` and `ClosedSeamHalfspaceRaw`, the proof `ClosedSeamHalfspace`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- a missing sealed supplier, or an excluded module.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - the frozen chart objects;
  - my sealed closed-normal seam laws;
  - root's sheet map `physical` with its `physical_contDiff` and GLOBAL `physical_derivative_kernel`;
  - the canonical `radialWindow`/`phaseWindow_coe`, `tubeMap_realization` and `localChange`;
  - the finite boundary set, the port inclusions, `comp_fderiv`, `fderiv_add_const` and
    `Complex.norm_mul_exp_arg_mul_I`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

NOT claimed: quotient differentiability, Stage PS, framing, DET. -/

#print axioms Poincare4D.ActualClosedSeamHalfspaceProof.closedSeamHalfspaceTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualClosedSeamHalfspaceGate
open Poincare4D.ActualClosedSeamHalfspaceNext
open Poincare4D.ActualClosedSeamHalfspaceProof (closedSeamHalfspaceTarget_holds)

example : closedSeamHalfspaceTarget := closedSeamHalfspaceTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_closedSeamHalfspace : closedSeamHalfspaceTarget := closedSeamHalfspaceTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw closedSeamHalfspaceTarget_holds

end Poincare4D.ActualClosedSeamHalfspaceGate

''' + audit
open(os.path.join(src, 'GateClosedSeamHalfspace.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
