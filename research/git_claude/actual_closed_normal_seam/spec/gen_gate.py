"""Generate source/GateClosedNormalSeam.lean from my accepted closed-port gate (5c0cb5b04, Gate-001):
exact upstream producer clause, private/generated counts, nodeBlock-only frozen-target collaring clause, this scope's
names.

The gate throws if any module of these scopes is imported (real names checked by `ls`):
- root's live concave scopes `actual_concave_collar_coverage` (`ConcaveCoverage*`, `AuditConcaveCoverage`) and
  `actual_finite_concave_collar_ps` (`FiniteConcaveCollar*`, `Concave*`): substring `Concave`;
- root's seam-rank scope (`SeamImmersion`, `SeamParameters`, `SeamParentImmersion`, `SeamChildImmersion`);
- my other scopes (`CorrectedSeamSmoothPieces`, `ClosedPortTransitions`);
- `BoundaryPiece`, `InteriorSmooth`, `PositiveStageCollar`, `StageBoundaryLayers`.

It also throws if the producer closure contains the STRICT openness results `GlobalPlumbingSeam.isOpen_source`,
`GlobalPlumbingSeamOpen.isOpenMap_seamMap` or `GlobalPlumbingSeamOpen.isOpenEmbedding_seamMap`. The contract requires
a new relative-openness proof."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', '5c0cb5b04:research/git_claude/actual_closed_port_transitions/'
                             'source/GateClosedPortTransitions.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`ClosedPortTransitionsTarget, `ClosedPortTransitionsRaw,
    `ClosedPortTransitions, `GateClosedPortTransitions]''', '''#[`ClosedNormalSeamTarget, `ClosedNormalSeamRaw,
    `ClosedNormalSeam, `GateClosedNormalSeam]''')
audit = audit.replace('`GateClosedPortTransitions\n', '`GateClosedNormalSeam\n')
assert 'GateClosedPortTransitions' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualClosedPortTransitionsProof.closedPortTransitionsTarget_holds\n',
            '  let root := `Poincare4D.ActualClosedNormalSeamProof.closedNormalSeamTarget_holds\n')
audit = one(audit, '`Poincare4D.ActualClosedPortTransitionsNext.closedPortTransitionsTarget',
            '`Poincare4D.ActualClosedNormalSeamNext.closedNormalSeamTarget')
i = audit.index("  -- my sealed seam modules and root's sealed parent pieces ARE imported")
j = audit.index('  -- collaring-type names: allowed ONLY')
REQUIRED = [
    # this scope's frozen objects
    'Poincare4D.ActualClosedNormalSeamNext.closedSource',
    'Poincare4D.ActualClosedNormalSeamNext.closedSeamMap',
    'Poincare4D.ActualClosedNormalSeamNext.finiteClosedSeamMap',
    'Poincare4D.ActualClosedNormalSeamNext.lowTube',
    'Poincare4D.ActualClosedNormalSeamNext.highOutside',
    'Poincare4D.ActualClosedNormalSeamNext.highCorridor',
    # the canonical single-kink seam objects (same tube map, same quotient)
    'Poincare4D.GlobalPlumbingSeam.tubeMap',
    'Poincare4D.GlobalPlumbingSeam.tubeMap_realization',
    'Poincare4D.GlobalPlumbingSeam.tubeMap_eq_port',
    'Poincare4D.GlobalPlumbingSeam.injective_tubeMap',
    'Poincare4D.GlobalPlumbingSeam.localPorts_realization',
    'Poincare4D.GlobalPlumbingSeam.seamMap',
    'Poincare4D.GlobalPlumbingSeam.seamMap_low',
    'Poincare4D.GlobalPlumbingSeam.seamMap_high',
    'Poincare4D.GlobalPlumbingBoundarySeam.seamMap',
    'Poincare4D.GlobalPlumbingBoundarySeam.seamMap_low',
    'Poincare4D.GlobalPlumbingBoundarySeam.seamMap_high',
    'Poincare4D.GlobalPlumbingBoundarySeam.boundarySeamMap',
    'Poincare4D.GlobalSelfPlumbing.innerPort_coherence',
    'Poincare4D.GlobalSelfPlumbing.localInclusion',
    'Poincare4D.GlobalSelfPlumbing.outsideInclusion',
    'DifferentialGeometry.Topology.adjunction_cell_eq_lower_iff',
    'DifferentialGeometry.Topology.isQuotientMap_adjunctionMk',
    'Poincare4D.KinkyPlumbing.closedPlumbingHomeomorph',
    'Poincare4D.PlumbingOrientationTransitions.localChange',
    # boundary predicates
    'Poincare4D.GlobalPlumbingBoundaryDefs.boundarySet',
    'Poincare4D.GlobalPlumbingBoundaryDefs.localInclusion_mem_iff',
    'Poincare4D.GlobalPlumbingBoundaryDefs.outsideInclusion_mem_iff',
    'Poincare4D.FiniteKinkBoundary.boundarySet',
    'Poincare4D.FiniteKinkBoundary.localInclusion_mem_iff',
    'Poincare4D.FiniteKinkBoundary.outsideInclusion_mem_iff',
    # the SAME finite common quotient
    'Poincare4D.FiniteOrientationTransitions.commonRangeHomeomorph',
    'Poincare4D.FiniteKinkGeneratorTubes.oldMap',
    'Poincare4D.FiniteKinkGeneratorTubes.actualMap',
    'Poincare4D.FiniteKinkGeneratorTubes.isOpenEmbedding_oldMap',
    'Poincare4D.FiniteKinkGeneratorTubes.isOpenEmbedding_actualMap',
    'Poincare4D.FiniteKinkGeneratorTubes.oldMap_local',
    'Poincare4D.FiniteKinkGeneratorTubes.oldMap_outside',
    'Poincare4D.FiniteKinkGeneratorTubes.local_mem_oldMap',
    'Poincare4D.FiniteKinkGeneratorTubes.outside_mem_oldMap',
    'Poincare4D.FiniteKinkGeneratorTubes.translatedOutside',
    'Poincare4D.FiniteKinkGeneratorTubes.translation_hole',
    'Poincare4D.FiniteKinkPlumbing.localInclusion',
    'Poincare4D.FiniteKinkPlumbing.outsideInclusion',
    'Poincare4D.FiniteKinkPorts.outsidePort',
    'DifferentialGeometry.Topology.adjunction_coherence',
    'isOpen_induced_iff',
]
FORBIDDEN = ['Poincare4D.GlobalPlumbingSeam.isOpen_source',
             'Poincare4D.GlobalPlumbingSeamOpen.isOpenMap_seamMap',
             'Poincare4D.GlobalPlumbingSeamOpen.isOpenEmbedding_seamMap']
audit = audit[:i] + '''  -- only canonical suppliers: root's concave, seam-rank, boundary-piece immersion, interior atlas, collar and
  -- boundary-layer scopes and my other scopes are NOT imported
  for m in moduleNames do
    if (m.toString.splitOn "Concave").length > 1 || (m.toString.splitOn "SeamImmersion").length > 1 ||
        (m.toString.splitOn "SeamParameters").length > 1 || (m.toString.splitOn "SeamParentImmersion").length > 1 ||
        (m.toString.splitOn "SeamChildImmersion").length > 1 || (m.toString.splitOn "BoundaryPiece").length > 1 ||
        (m.toString.splitOn "CorrectedSeamSmoothPieces").length > 1 ||
        (m.toString.splitOn "ClosedPortTransitions").length > 1 ||
        (m.toString.splitOn "InteriorSmooth").length > 1 || (m.toString.splitOn "PositiveStageCollar").length > 1 ||
        (m.toString.splitOn "StageBoundaryLayers").length > 1 then
      throwError "Unexpectedly imported non-canonical module: {m}"
  for m in [`ConcaveCoverage, `FiniteConcaveCollarMain, `CorrectedSeamImmersionMain, `BoundaryPieceImmersionMain,
      `CorrectedSeamSmoothPieces, `ClosedPortTransitions, `FiniteInteriorSmoothMain, `PositiveStageCollarMain] do
    liftIO <| IO.println s!"NOT-IMPORTED\\t{m}"
  -- the STRICT openness results are not used: the relative openness is proved anew
  let forbidden : Array Name := #[''' + ',\n    '.join('`' + r for r in FORBIDDEN) + ''']
  for r in forbidden do
    if seen.contains r then throwError "The producer uses the strict openness result {r}"
    liftIO <| IO.println s!"NOT-USED\\t{r}"
  let required : Array Name := #[''' + ',\n    '.join('`' + r for r in REQUIRED) + ''']
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import ClosedNormalSeam
import ClosedNormalSeamRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-CLOSED-NORMAL-SEAM.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`ClosedNormalSeamTarget` and `ClosedNormalSeamRaw`, the proof `ClosedNormalSeam`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- an imported non-canonical module (root's concave, seam-rank, boundary-piece, interior-atlas, collar or
  boundary-layer scopes, or my other scopes);
- a STRICT openness result (`isOpen_source`, `isOpenMap_seamMap`, `isOpenEmbedding_seamMap`) in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - the frozen closed source and maps;
  - the canonical `tubeMap` and its realization and port lemmas;
  - the strict and boundary `seamMap`s;
  - the single-kink and finite boundary predicates;
  - the SAME `FiniteKinkGeneratorTubes` common quotient (`commonRangeHomeomorph`, `oldMap`/`actualMap` and their
    open embeddings and formulas);
  - `isOpen_induced_iff`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

NOT claimed: full Stage PS, framing, DET, infinite Casson. -/

#print axioms Poincare4D.ActualClosedNormalSeamProof.closedNormalSeamTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualClosedNormalSeamGate
open Poincare4D.ActualClosedNormalSeamNext
open Poincare4D.ActualClosedNormalSeamProof (closedNormalSeamTarget_holds)

example : closedNormalSeamTarget := closedNormalSeamTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_closedNormalSeam : closedNormalSeamTarget := closedNormalSeamTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw closedNormalSeamTarget_holds

end Poincare4D.ActualClosedNormalSeamGate

''' + audit
open(os.path.join(src, 'GateClosedNormalSeam.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
