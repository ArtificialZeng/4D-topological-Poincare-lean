"""Generate source/GateCorrectedSeamSmoothPieces.lean from my accepted corrected-mark gate (cd9fbf30d, Gate-002):
exact upstream producer clause, private/generated counts, nodeBlock-only frozen-target collaring clause, this scope's
names.

Root's sealed parent pieces `BoundarySmoothPieces*` (c76c08247) ARE imported here by contract. The gate throws if any
module of root's differential-rank scope `actual_boundary_piece_immersion` (`BoundaryPieceImmersion*`,
`BoundaryPieceCoordinates`, `BoundaryPieceRadial`, `AuditBoundaryPieceImmersion`: substring `BoundaryPiece`), interior
smooth atlas (`InteriorSmooth`), live collar or boundary-layer scopes is imported."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', 'cd9fbf30d:research/git_claude/actual_corrected_mark_smooth_lift/'
                             'source/GateCorrectedMarkSmoothLift.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`CorrectedMarkSmoothLiftTarget, `CorrectedMarkSmoothLiftRaw,
    `CorrectedMarkSmoothLift, `GateCorrectedMarkSmoothLift]''', '''#[`CorrectedSeamSmoothPiecesTarget, `CorrectedSeamSmoothPiecesRaw,
    `CorrectedSeamSmoothPieces, `GateCorrectedSeamSmoothPieces]''')
audit = audit.replace('`GateCorrectedMarkSmoothLift\n', '`GateCorrectedSeamSmoothPieces\n')
assert 'GateCorrectedMarkSmoothLift' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualCorrectedMarkSmoothLiftProof.correctedMarkSmoothLiftTarget_holds\n',
            '  let root := `Poincare4D.ActualCorrectedSeamSmoothPiecesProof.correctedSeamSmoothPiecesTarget_holds\n')
audit = one(audit, '`Poincare4D.ActualCorrectedMarkSmoothLiftNext.correctedMarkSmoothLiftTarget',
            '`Poincare4D.ActualCorrectedSeamSmoothPiecesNext.correctedSeamSmoothPiecesTarget')
i = audit.index("  -- root's parent-side periodic pieces")
j = audit.index('  -- collaring-type names: allowed ONLY')
audit = audit[:i] + '''  -- root's sealed parent pieces ARE imported; its differential-rank (immersion) scope, interior smooth atlas, collar
  -- and boundary-layer scopes are NOT
  for m in moduleNames do
    if (m.toString.splitOn "BoundaryPiece").length > 1 || (m.toString.splitOn "InteriorSmooth").length > 1 ||
        (m.toString.splitOn "PositiveStageCollar").length > 1 || (m.toString.splitOn "StageBoundaryLayers").length > 1 then
      throwError "Unexpectedly imported root module: {m}"
  for m in [`BoundaryPieceImmersionMain, `BoundaryPieceImmersionTarget, `BoundaryPieceCoordinates,
      `BoundaryPieceRadial, `AuditBoundaryPieceImmersion, `FiniteInteriorSmoothMain, `PositiveStageCollarMain] do
    liftIO <| IO.println s!"NOT-IMPORTED\\t{m}"
  for m in [`BoundarySmoothPiecesMain, `BoundarySmoothPiecesMaps, `BoundarySmoothPiecesCells,
      `BoundarySmoothPiecesTarget] do
    unless moduleNames.contains m do throwError "Root's sealed parent piece module not imported: {m}"
    liftIO <| IO.println s!"IMPORTED-SEALED\\t{m}"
  let required : Array Name := #[REQUIRED]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
REQUIRED = [
    # this scope's frozen objects
    'Poincare4D.ActualCorrectedSeamSmoothPiecesNext.piece',
    'Poincare4D.ActualCorrectedSeamSmoothPiecesNext.physicalMap',
    'Poincare4D.ActualCorrectedSeamSmoothPiecesNext.outsideF',
    'Poincare4D.ActualCorrectedSeamSmoothPiecesNext.outsideF_literal',
    'Poincare4D.ActualCorrectedSeamSmoothPiecesNext.seamPoint',
    # root's sealed 18 parent pieces
    'Poincare4D.ActualPeriodicBoundarySmoothPieces.cell_closed',
    'Poincare4D.ActualPeriodicBoundarySmoothPieces.cell_convex',
    'Poincare4D.ActualPeriodicBoundarySmoothPieces.cells_cover',
    'Poincare4D.ActualPeriodicBoundarySmoothPieces.extension_contDiff',
    'Poincare4D.ActualPeriodicBoundarySmoothPieces.extension_agrees',
    'Poincare4D.ActualPeriodicBoundarySmoothPieces.outsidePhysical_contDiff',
    # the original attachment and its coherence
    'Poincare4D.CoreFramedTubeBridge.explicitAttachMap',
    'Poincare4D.CoreFramedTubeBridge.corrected_coherence',
    'Poincare4D.CoreFramedTubeBridge.childrenInclusion',
    'Poincare4D.CoreFramedTubeBridge.parentInclusion',
    # finite tube transfer
    'Poincare4D.ExplicitFiniteGeneratorTubes.coordinateLift_periodicFamily',
    'Poincare4D.FiniteKinkGeneratorTubes.isOpenEmbedding_oldMap',
    'Poincare4D.FiniteKinkGeneratorTubes.oldMap_local',
    'Poincare4D.FiniteKinkGeneratorTubes.oldMap_outside',
    'Poincare4D.FiniteKinkGeneratorTubes.actualMap',
    'Poincare4D.FiniteKinkGeneratorTubes.commonPort',
    'Poincare4D.FiniteKinkGeneratorTubes.translatedOutside',
    'Poincare4D.FiniteKinkPlumbing.localInclusion',
    'Poincare4D.FiniteKinkPlumbing.outsideInclusion',
    'Poincare4D.FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion',
    'Poincare4D.GlobalSelfPlumbing.isClosedEmbedding_outsideInclusion',
    # adjunction (ports through coherence)
    'ADJ_CELL_EQ_LOWER',
    'ADJ_COHERENCE',
    'ADJ_COVER',
    # my sealed single-kink suppliers
    'Poincare4D.ActualSeamCornerLocusProof.periodicFamily_first_half',
    'Poincare4D.ActualSeamCornerLocusProof.periodicFamily_second_half',
    'Poincare4D.ActualSeamCornerLocusProof.localPoint_realization',
    'Poincare4D.ActualCorrectedMarkSmoothLiftProof.twist_base',
    'Poincare4D.ActualCorrectedMarkSmoothLiftProof.twist_normal',
    'Poincare4D.ActualCorrectedMarkSmoothLiftNext.physical',
    # child mark and counterexample
    'Poincare4D.FiniteCorrectedOuterMark.correctedMark',
    'Poincare4D.FiniteCorrectedOuterMark.markingTwist',
    'Poincare4D.FiniteKinkPorts.outerMark',
    'Poincare4D.BoundaryPeriodicOutside.gamma_zero',
    'Poincare4D.BoundaryPeriodicOutside.gamma_one',
]
NAMES = {
    'ADJ_CELL_EQ_LOWER': 'DifferentialGeometry.Topology.adjunction_cell_eq_lower_iff',
    'ADJ_COHERENCE': 'DifferentialGeometry.Topology.adjunction_coherence',
    'ADJ_COVER': 'DifferentialGeometry.Topology.Manifold.Attachment.adjunction_inclusions_cover',
}
REQUIRED = [NAMES.get(r, r) for r in REQUIRED]
audit = one(audit, '#[REQUIRED]', '#[' + ',\n    '.join('`' + r for r in REQUIRED) + ']')
gate = '''import CorrectedSeamSmoothPieces
import CorrectedSeamSmoothPiecesRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-CORRECTED-SEAM-SMOOTH-PIECES.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`CorrectedSeamSmoothPiecesTarget` and `CorrectedSeamSmoothPiecesRaw`, the proof `CorrectedSeamSmoothPieces`, and this
gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, an unsafe constant in the producer closure, or an imported module of root's
differential-rank scope (`BoundaryPiece*`), interior smooth atlas, collar or boundary-layer scopes. Root's SEALED
parent pieces `BoundarySmoothPieces*` must be imported.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - the frozen `piece`, `physicalMap`, `outsideF`, `outsideF_literal` and `seamPoint`;
  - root's `cell_closed`/`cell_convex`/`cells_cover`/`extension_contDiff`/`extension_agrees`/
    `outsidePhysical_contDiff`;
  - the original `explicitAttachMap`, `corrected_coherence`, `childrenInclusion` and `parentInclusion`;
  - the finite tube transfer `coordinateLift_periodicFamily`, `isOpenEmbedding_oldMap`, `oldMap_local`/`_outside`,
    `actualMap`, `commonPort`, `translatedOutside`, `localInclusion`, `outsideInclusion` and its closed embedding;
  - the adjunction port lemmas;
  - my sealed `periodicFamily_first_half`/`_second_half`, `localPoint_realization`, `twist_base`/`_normal`, `physical`;
  - `correctedMark`, `markingTwist`, `outerMark`, `gamma_zero` and `gamma_one`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

NOT claimed: Kirby zero framing, a full Stage PS atlas, differential rank, general position, 4.3, DET. -/

#print axioms Poincare4D.ActualCorrectedSeamSmoothPiecesProof.correctedSeamSmoothPiecesTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCorrectedSeamSmoothPiecesGate
open Poincare4D.ActualCorrectedSeamSmoothPiecesNext
open Poincare4D.ActualCorrectedSeamSmoothPiecesProof (correctedSeamSmoothPiecesTarget_holds)

example : correctedSeamSmoothPiecesTarget := correctedSeamSmoothPiecesTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_correctedSeamSmoothPieces : correctedSeamSmoothPiecesTarget := correctedSeamSmoothPiecesTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw correctedSeamSmoothPiecesTarget_holds

end Poincare4D.ActualCorrectedSeamSmoothPiecesGate

''' + audit
open(os.path.join(src, 'GateCorrectedSeamSmoothPieces.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
