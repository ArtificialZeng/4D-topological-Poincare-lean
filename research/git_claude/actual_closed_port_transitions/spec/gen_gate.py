"""Generate source/GateClosedPortTransitions.lean from my accepted seam gate (ad9765a2d, Gate-001):
exact upstream producer clause, private/generated counts, nodeBlock-only frozen-target collaring clause, this scope's
names.

My sealed seam modules `CorrectedSeamSmoothPieces*` (ad9765a2d) and root's sealed `BoundarySmoothPieces*`
(c76c08247) MUST be imported. The gate throws if any module of these root scopes is imported (real names checked by
`ls`):
- the seam rank scope `actual_corrected_seam_immersion` (`CorrectedSeamImmersion*`, `SeamParameters`,
  `SeamParentImmersion`, `SeamChildImmersion`, `AuditCorrectedSeamImmersion`);
- the live concave-collar scope `actual_finite_concave_collar_ps` (`FiniteConcaveCollar*`, `Concave*`,
  `AuditFiniteConcaveCollar`: substring `Concave`);
- `BoundaryPiece*`, `InteriorSmooth`, `PositiveStageCollar`, `StageBoundaryLayers`."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', 'ad9765a2d:research/git_claude/actual_corrected_seam_smooth_pieces/'
                             'source/GateCorrectedSeamSmoothPieces.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`CorrectedSeamSmoothPiecesTarget, `CorrectedSeamSmoothPiecesRaw,
    `CorrectedSeamSmoothPieces, `GateCorrectedSeamSmoothPieces]''', '''#[`ClosedPortTransitionsTarget, `ClosedPortTransitionsRaw,
    `ClosedPortTransitions, `GateClosedPortTransitions]''')
audit = audit.replace('`GateCorrectedSeamSmoothPieces\n', '`GateClosedPortTransitions\n')
assert 'GateCorrectedSeamSmoothPieces' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualCorrectedSeamSmoothPiecesProof.correctedSeamSmoothPiecesTarget_holds\n',
            '  let root := `Poincare4D.ActualClosedPortTransitionsProof.closedPortTransitionsTarget_holds\n')
audit = one(audit, '`Poincare4D.ActualCorrectedSeamSmoothPiecesNext.correctedSeamSmoothPiecesTarget',
            '`Poincare4D.ActualClosedPortTransitionsNext.closedPortTransitionsTarget')
i = audit.index("  -- root's sealed parent pieces ARE imported")
j = audit.index('  -- collaring-type names: allowed ONLY')
REQUIRED = [
    # this scope's frozen objects
    'Poincare4D.ActualClosedPortTransitionsNext.portTransition',
    'Poincare4D.ActualClosedPortTransitionsNext.portTransitionInv',
    'Poincare4D.ActualClosedPortTransitionsNext.portPair',
    # my sealed 19-piece seam objects and producers
    'Poincare4D.ActualCorrectedSeamSmoothPiecesNext.piece',
    'Poincare4D.ActualCorrectedSeamSmoothPiecesNext.physicalMap',
    'Poincare4D.ActualCorrectedSeamSmoothPiecesNext.outsideF',
    'Poincare4D.ActualCorrectedSeamSmoothPiecesNext.seamPoint',
    'Poincare4D.ActualCorrectedSeamSmoothPiecesNext.firstHalf',
    'Poincare4D.ActualCorrectedSeamSmoothPiecesProof.local_clause',
    'Poincare4D.ActualCorrectedSeamSmoothPiecesProof.outside_clause',
    'Poincare4D.ActualPeriodicBoundarySmoothPieces.cells_cover',
    # the canonical switch and port gluing
    'Poincare4D.PlumbingOrientationTransitions.localChange',
    'Poincare4D.PlumbingOrientationTransitions.localChange_involutive',
    'Poincare4D.PlumbingOrientationTransitions.det_localChange',
    'Poincare4D.KinkyPlumbing.closedRealization',
    'Poincare4D.KinkyPlumbing.signedSwap',
    'Poincare4D.GlobalSelfPlumbing.localPorts',
    'Poincare4D.FiniteKinkPlumbing.locals_eq_outside_iff',
    'Poincare4D.FiniteKinkPlumbing.localInclusion',
    'Poincare4D.FiniteKinkPlumbing.outsideInclusion',
    'Poincare4D.FiniteKinkPorts.outsidePort',
    'Poincare4D.FiniteKinkPorts.center',
    'DifferentialGeometry.Topology.adjunction_coherence',
    # endpoint geometry
    'Poincare4D.FiniteKinkGeneratorTubes.center_formula',
    'Poincare4D.FiniteKinkGeneratorTubes.blockCenter',
    'Poincare4D.BoundaryPeriodicOutside.gamma_one',
    'Poincare4D.BoundaryPeriodicOutside.gamma_zero',
    'Poincare4D.BoundaryPeriodicOutside.norm_direction',
    'AddCircle.coe_period',
    'Poincare4D.CoreFramedTubeBridge.explicitAttachMap',
]
audit = audit[:i] + '''  -- my sealed seam modules and root's sealed parent pieces ARE imported; root's seam-rank, concave-collar,
  -- boundary-piece immersion, interior smooth atlas, collar and boundary-layer scopes are NOT
  for m in moduleNames do
    if (m.toString.splitOn "SeamImmersion").length > 1 || (m.toString.splitOn "SeamParameters").length > 1 ||
        (m.toString.splitOn "SeamParentImmersion").length > 1 || (m.toString.splitOn "SeamChildImmersion").length > 1 ||
        (m.toString.splitOn "Concave").length > 1 || (m.toString.splitOn "BoundaryPiece").length > 1 ||
        (m.toString.splitOn "InteriorSmooth").length > 1 || (m.toString.splitOn "PositiveStageCollar").length > 1 ||
        (m.toString.splitOn "StageBoundaryLayers").length > 1 then
      throwError "Unexpectedly imported root module: {m}"
  for m in [`CorrectedSeamImmersionMain, `SeamParameters, `SeamParentImmersion, `SeamChildImmersion,
      `FiniteConcaveCollarMain, `ConcaveGeometry, `ConcaveParameters, `BoundaryPieceImmersionMain,
      `FiniteInteriorSmoothMain, `PositiveStageCollarMain] do
    liftIO <| IO.println s!"NOT-IMPORTED\\t{m}"
  for m in [`CorrectedSeamSmoothPieces, `CorrectedSeamSmoothPiecesTarget, `BoundarySmoothPiecesMain,
      `BoundarySmoothPiecesMaps, `BoundarySmoothPiecesCells, `BoundarySmoothPiecesTarget] do
    unless moduleNames.contains m do throwError "Sealed supplier module not imported: {m}"
    liftIO <| IO.println s!"IMPORTED-SEALED\\t{m}"
  let required : Array Name := #[''' + ',\n    '.join('`' + r for r in REQUIRED) + ''']
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import ClosedPortTransitions
import ClosedPortTransitionsRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-CLOSED-PORT-TRANSITIONS.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`ClosedPortTransitionsTarget` and `ClosedPortTransitionsRaw`, the proof `ClosedPortTransitions`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- an imported module of root's seam-rank, concave-collar, boundary-piece immersion, interior smooth atlas, collar or
  boundary-layer scopes.

My sealed `CorrectedSeamSmoothPieces*` and root's sealed `BoundarySmoothPieces*` must be imported.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - the frozen `portTransition`, `portTransitionInv` and `portPair`;
  - my sealed `piece`, `physicalMap`, `outsideF`, `seamPoint`, `firstHalf`, `local_clause` and `outside_clause`, plus
    root's `cells_cover`;
  - the canonical `localChange`, `localChange_involutive`/`det_localChange`, `closedRealization`, `signedSwap`,
    `localPorts`, `locals_eq_outside_iff`, `localInclusion`/`outsideInclusion`, `outsidePort`, `center` and
    `adjunction_coherence`;
  - `center_formula`, `blockCenter`, `gamma_one`/`gamma_zero`, `norm_direction`, `AddCircle.coe_period` and
    `explicitAttachMap`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

NOT claimed: full Stage PS, generator-disk general position, K4, DET, the theorem. -/

#print axioms Poincare4D.ActualClosedPortTransitionsProof.closedPortTransitionsTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualClosedPortTransitionsGate
open Poincare4D.ActualClosedPortTransitionsNext
open Poincare4D.ActualClosedPortTransitionsProof (closedPortTransitionsTarget_holds)

example : closedPortTransitionsTarget := closedPortTransitionsTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_closedPortTransitions : closedPortTransitionsTarget := closedPortTransitionsTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw closedPortTransitionsTarget_holds

end Poincare4D.ActualClosedPortTransitionsGate

''' + audit
open(os.path.join(src, 'GateClosedPortTransitions.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
