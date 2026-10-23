"""Generate source/GateSeamCornerLocus.lean from my accepted open-tube gate (0022c78f8): exact upstream producer
clause, private/generated counts, nodeBlock-only frozen-target collaring clause, this scope's names.

The gate throws if anything from root's interior smooth atlas scope (FiniteInteriorSmooth*) or root's live collar or
boundary-layer modules is imported."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', '0022c78f8:research/git_claude/actual_terminal_open_tubes/'
                             'source/GateTerminalOpenTubes.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`TerminalOpenTubesTarget, `TerminalOpenTubesRaw,
    `TerminalOpenTubes, `GateTerminalOpenTubes]''', '''#[`SeamCornerLocusTarget, `SeamCornerLocusRaw,
    `SeamCornerLocus, `GateSeamCornerLocus]''')
audit = audit.replace('`GateTerminalOpenTubes\n', '`GateSeamCornerLocus\n')
assert 'GateTerminalOpenTubes' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualTerminalOpenTubesProof.terminalOpenTubesTarget_holds\n',
            '  let root := `Poincare4D.ActualSeamCornerLocusProof.seamCornerLocusTarget_holds\n')
audit = one(audit, '`Poincare4D.ActualTerminalOpenTubesNext.terminalOpenTubesTarget',
            '`Poincare4D.ActualSeamCornerLocusNext.seamCornerLocusTarget')
i = audit.index("  -- root's live positive Stage collar")
j = audit.index('  -- collaring-type names: allowed ONLY')
audit = audit[:i] + '''  -- root's interior smooth atlas, live collar and boundary-layer scopes are NOT imported
  for m in moduleNames do
    if (m.toString.splitOn "InteriorSmooth").length > 1 || (m.toString.splitOn "PositiveStageCollar").length > 1 ||
        (m.toString.splitOn "StageBoundaryLayers").length > 1 then
      throwError "Unexpectedly imported root module: {m}"
  for m in [`FiniteInteriorSmoothAtlasMain, `PositiveStageCollarMain, `StageBoundaryLayersMain] do
    liftIO <| IO.println s!"NOT-IMPORTED\\t{m}"
  let required : Array Name := #[`Poincare4D.ExplicitFiniteGeneratorTubes.tube,
    `Poincare4D.ExplicitFiniteGeneratorTubes.coordinateLift_spec,
    `Poincare4D.FiniteKinkGeneratorTubes.oldMap_local,
    `Poincare4D.FiniteKinkGeneratorTubes.actualMap_local,
    `Poincare4D.FiniteKinkGeneratorTubes.isOpenEmbedding_actualMap,
    `Poincare4D.FiniteKinkGeneratorTubes.isOpenEmbedding_oldMap,
    `Poincare4D.ExplicitProtectedTube.tube_apply,
    `Poincare4D.BoundaryPeriodicFamily.periodicFamily_interval,
    `Poincare4D.BoundaryPeriodicFamily.faces_one,
    `Poincare4D.BoundaryPeriodicLocal.polarMap,
    `Poincare4D.BoundaryPeriodicLocal.localCoordinates,
    `Poincare4D.BoundaryPeriodicLocal.longitudinal,
    `Poincare4D.LocalPlumbingBoundary.firstRadius,
    `Poincare4D.LocalPlumbingBoundary.secondRadius,
    `Poincare4D.KinkyPlumbing.closedPlumbingHomeomorph,
    `Poincare4D.KinkyPlumbing.signedSwap_apply,
    `Poincare4D.GlobalSelfPlumbing.isClosedEmbedding_localInclusion,
    `DifferentialGeometry.Topology.adjunction_cell_eq_lower_iff,
    `Poincare4D.ActualSeamCornerLocusNext.cornerTorus,
    `Poincare4D.ActualSeamCornerLocusNext.tubeCornerParams]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import SeamCornerLocus
import SeamCornerLocusRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-SEAM-CORNER-LOCUS.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`SeamCornerLocusTarget` and `SeamCornerLocusRaw`, the proof `SeamCornerLocus`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, an unsafe constant in the producer closure, or an imported module of root's
interior smooth atlas, live collar or boundary-layer scopes.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - the original finite tube transfer (`tube`, `coordinateLift_spec`, `oldMap_local`/`actualMap_local`, injective
    `actualMap`/`oldMap`);
  - `tube_apply`, `periodicFamily_interval` and `faces_one`;
  - `polarMap`, `localCoordinates`, `longitudinal`, `firstRadius`/`secondRadius`, `closedPlumbingHomeomorph` and
    `signedSwap_apply`;
  - the single-kink `isClosedEmbedding_localInclusion` and `adjunction_cell_eq_lower_iff`;
  - the frozen `cornerTorus` and `tubeCornerParams`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

NOT claimed: piecewise smoothness, framing, sign-specific counts, 4.3, CH, DET. -/

#print axioms Poincare4D.ActualSeamCornerLocusProof.seamCornerLocusTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSeamCornerLocusGate
open Poincare4D.ActualSeamCornerLocusNext
open Poincare4D.ActualSeamCornerLocusProof (seamCornerLocusTarget_holds)

example : seamCornerLocusTarget := seamCornerLocusTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_seamCornerLocus : seamCornerLocusTarget := seamCornerLocusTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw seamCornerLocusTarget_holds

end Poincare4D.ActualSeamCornerLocusGate

''' + audit
open(os.path.join(src, 'GateSeamCornerLocus.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
