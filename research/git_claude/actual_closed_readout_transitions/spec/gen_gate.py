"""Generate source/GateClosedReadoutTransitions.lean from my accepted closed-seam halfspace gate (057141356, Gate-001):
exact upstream producer clause, private/generated counts, nodeBlock-only frozen-target collaring clause, this scope's
names.

These MUST be imported: root's frozen `RegularBoundaryTarget` (`b121dbdd4`) and my sealed `ClosedPortTransitions*`
(`5c0cb5b04`). `RegularBoundaryTarget` TRANSITIVELY imports root's sealed boundary-inverse, outside-sheet, concave
and seam chains and my earlier sealed scopes. The gate enforces an EXACT whitelist of these 51 non-canonical sealed
modules, found by diagnostic probe 003-Imp and all pinned with matching receipts.

It throws on any other non-canonical import, including:
- root's exclusive proof assembly (`RegularBoundaryMain` / `Coordinates` / `Families` / `Seam`,
  `AuditRegularBoundary`);
- root's relative-transition consumer;
- interior atlas, collar, boundary layers."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', '057141356:research/git_claude/actual_closed_seam_halfspace_ps/'
                             'source/GateClosedSeamHalfspace.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`ClosedSeamHalfspaceTarget, `ClosedSeamHalfspaceRaw,
    `ClosedSeamHalfspace, `GateClosedSeamHalfspace]''', '''#[`ClosedReadoutTransitionsTarget, `ClosedReadoutTransitionsRaw,
    `ClosedReadoutTransitions, `GateClosedReadoutTransitions]''')
audit = audit.replace('`GateClosedSeamHalfspace\n', '`GateClosedReadoutTransitions\n')
assert 'GateClosedSeamHalfspace' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualClosedSeamHalfspaceProof.closedSeamHalfspaceTarget_holds\n',
            '  let root := `Poincare4D.ActualClosedReadoutTransitionsProof.closedReadoutTransitionsTarget_holds\n')
audit = one(audit, '`Poincare4D.ActualClosedSeamHalfspaceNext.closedSeamHalfspaceTarget',
            '`Poincare4D.ActualClosedReadoutTransitionsNext.closedReadoutTransitionsTarget')
i = audit.index('  -- required sealed suppliers ARE imported')
j = audit.index('  -- collaring-type names: allowed ONLY')
MUST = ['RegularBoundaryTarget', 'ClosedPortTransitions', 'ClosedPortTransitionsTarget']
WL = ('BoundaryInverse BoundaryInverseRaw BoundaryInverseTarget BoundaryPieceCoordinates BoundaryPieceImmersionMain '
      'BoundaryPieceImmersionTarget BoundaryPieceRadial BoundarySmoothPiecesCells BoundarySmoothPiecesMain '
      'BoundarySmoothPiecesMaps BoundarySmoothPiecesTarget ClosedNormalSeamTarget ClosedPortTransitions '
      'ClosedPortTransitionsTarget ClosedSeamHalfspaceTarget ConcaveCoordinateRank ConcaveCoverage '
      'ConcaveCoverageTarget ConcaveExtensionRank ConcaveGeometry ConcaveParameters CornerExtensionRank '
      'CornerPLCoordinates CornerPolarRank CorrectedMarkSmoothLift CorrectedMarkSmoothLiftTarget '
      'CorrectedSeamImmersionMain CorrectedSeamImmersionTarget CorrectedSeamSmoothPieces '
      'CorrectedSeamSmoothPiecesTarget FiniteBoundaryRegularCover FiniteConcaveCollarMain FiniteConcaveCollarTarget '
      'FiniteOuterCornerGeometry FiniteOuterCornerMain FiniteOuterCornerTarget OutsideDifferential OutsideJacobian '
      'OutsideSheetGeometry OutsideSheetMain OutsideSheetParameters OutsideSheetRank OutsideSheetTarget '
      'OutsideStripMain OutsideStripTarget RegularBoundaryTarget SeamChildImmersion SeamCornerLocus '
      'SeamCornerLocusTarget SeamParameters SeamParentImmersion').split()
assert len(WL) == 51
REQUIRED = [
    # this scope's frozen objects
    'Poincare4D.ActualClosedReadoutTransitionsNext.change',
    'Poincare4D.ActualClosedReadoutTransitionsNext.flip',
    # root's frozen readout
    'Poincare4D.ActualFiniteRegularBoundaryAtlas.PhysicalReadout',
    # my sealed closed-port objects and laws (5c0cb5b04), consumed and not re-proved
    'Poincare4D.ActualClosedPortTransitionsNext.portTransition',
    'Poincare4D.ActualClosedPortTransitionsNext.portTransitionInv',
    'Poincare4D.ActualClosedPortTransitionsProof.equality_clause',
    'Poincare4D.ActualClosedPortTransitionsProof.contDiff_portTransition',
    'Poincare4D.ActualClosedPortTransitionsProof.contDiff_portTransitionInv',
    'Poincare4D.ActualClosedPortTransitionsProof.portTransition_leftInverse',
    'Poincare4D.ActualClosedPortTransitionsProof.portTransition_rightInverse',
    'Poincare4D.ActualClosedPortTransitionsProof.injective_fderiv_portTransition',
    # canonical quotient injectivity and switch
    'Poincare4D.FiniteKinkPlumbing.isClosedEmbedding_localsInclusion',
    'Poincare4D.FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion',
    'Poincare4D.PlumbingOrientationTransitions.localChange',
    'isClosed_eq',
]
audit = audit[:i] + '''  -- required sealed suppliers ARE imported
  for m in [''' + ', '.join('`' + m for m in MUST) + '''] do
    unless moduleNames.contains m do throwError "Sealed supplier module not imported: {m}"
    liftIO <| IO.println s!"IMPORTED-SEALED\\t{m}"
  -- EXACT whitelist of non-canonical imports (the sealed transitive closure), all pinned with matching receipts
  let canonRoots : Array Name := #[`Mathlib, `Poincare4D, `DifferentialGeometry, `Lean, `Init, `Std, `Batteries,
    `Aesop, `Qq, `ProofWidgets, `ImportGraph, `LeanSearchClient, `Plausible, `Lake]
  let whitelist : Array Name := #[''' + ', '.join('`' + m for m in WL) + ''']
  let mut noncanon : Nat := 0
  for m in moduleNames do
    unless canonRoots.contains m.getRoot || owned.contains m do
      unless whitelist.contains m do throwError "Non-canonical import outside the sealed whitelist: {m}"
      noncanon := noncanon + 1
  liftIO <| IO.println s!"NONCANONICAL-IMPORTS\\t{noncanon}\\tall in the sealed whitelist"
  for m in [`RegularBoundaryMain, `RegularBoundaryCoordinates, `RegularBoundaryFamilies, `RegularBoundarySeam,
      `AuditRegularBoundary, `ClosedNormalSeam, `ClosedSeamHalfspace, `FiniteInteriorSmoothMain] do
    if moduleNames.contains m then throwError "Unexpectedly imported module: {m}"
    liftIO <| IO.println s!"NOT-IMPORTED\\t{m}"
  let required : Array Name := #[''' + ',\n    '.join('`' + r for r in REQUIRED) + ''']
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import ClosedReadoutTransitions
import ClosedReadoutTransitionsRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-CLOSED-READOUT-TRANSITIONS.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`ClosedReadoutTransitionsTarget` and `ClosedReadoutTransitionsRaw`, the proof `ClosedReadoutTransitions`, and this
gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- a missing sealed supplier, or a non-canonical import outside the 51-module sealed whitelist.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - the frozen `change`/`flip`;
  - root's `PhysicalReadout`;
  - my sealed `portTransition`/`portTransitionInv` and their `equality_clause`, smoothness, inverse and derivative
    laws;
  - the canonical `isClosedEmbedding_localsInclusion`/`outsideInclusion`;
  - `localChange` and `isClosed_eq`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

NOT claimed: global smoothness across seams, chart-overlap regularity, Stage PS, K4, DET. -/

#print axioms Poincare4D.ActualClosedReadoutTransitionsProof.closedReadoutTransitionsTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualClosedReadoutTransitionsGate
open Poincare4D.ActualClosedReadoutTransitionsNext
open Poincare4D.ActualClosedReadoutTransitionsProof (closedReadoutTransitionsTarget_holds)

example : closedReadoutTransitionsTarget.{0} := closedReadoutTransitionsTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_closedReadoutTransitions : closedReadoutTransitionsTarget.{0} := closedReadoutTransitionsTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw.{0} closedReadoutTransitionsTarget_holds

end Poincare4D.ActualClosedReadoutTransitionsGate

''' + audit
open(os.path.join(src, 'GateClosedReadoutTransitions.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
