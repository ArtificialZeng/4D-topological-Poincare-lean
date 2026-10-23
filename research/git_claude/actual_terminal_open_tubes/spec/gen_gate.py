"""Generate source/GateTerminalOpenTubes.lean from my accepted terminal-circle gate (b543a9ca8): exact upstream
producer clause, private/generated counts, nodeBlock-only frozen-target collaring clause, this scope's names.

The gate throws if anything from root's live `actual_positive_stage_collar` (PositiveStageCollar*) or from root's
boundary-layer scope is imported."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', 'b543a9ca8:research/git_claude/actual_terminal_attaching_circles/'
                             'source/GateTerminalAttachingCircles.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`TerminalAttachingCirclesTarget, `TerminalAttachingCirclesRaw,
    `TerminalAttachingCircles, `GateTerminalAttachingCircles]''', '''#[`TerminalOpenTubesTarget, `TerminalOpenTubesRaw,
    `TerminalOpenTubes, `GateTerminalOpenTubes]''')
audit = audit.replace('`GateTerminalAttachingCircles\n', '`GateTerminalOpenTubes\n')
assert 'GateTerminalAttachingCircles' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualTerminalAttachingCirclesProof.terminalAttachingCirclesTarget_holds\n',
            '  let root := `Poincare4D.ActualTerminalOpenTubesProof.terminalOpenTubesTarget_holds\n')
audit = one(audit, '`Poincare4D.ActualTerminalAttachingCirclesNext.terminalAttachingCirclesTarget',
            '`Poincare4D.ActualTerminalOpenTubesNext.terminalOpenTubesTarget')
i = audit.index("  -- root's boundary-layer scope")
j = audit.index('  -- collaring-type names: allowed ONLY')
audit = audit[:i] + '''  -- root's live positive Stage collar and its boundary-layer scope are NOT imported
  for m in moduleNames do
    if (m.toString.splitOn "PositiveStageCollar").length > 1 || (m.toString.splitOn "StageBoundaryLayers").length > 1 ||
        (m.toString.splitOn "StageLayerGeometry").length > 1 || (m.toString.splitOn "StageAnnularShadow").length > 1 then
      throwError "Unexpectedly imported live/boundary-layer module: {m}"
  for m in [`PositiveStageCollarTarget, `PositiveStageCollarMain, `StageBoundaryLayersMain, `StageAnnularShadow] do
    liftIO <| IO.println s!"NOT-IMPORTED\\t{m}"
  let required : Array Name := #[`Poincare4D.ExplicitFiniteGeneratorTubes.isOpenEmbedding_interiorBoundaryTube,
    `Poincare4D.ExplicitFiniteGeneratorTubes.interiorBoundaryTube,
    `Poincare4D.ExplicitFiniteGeneratorTubes.tube,
    `Poincare4D.ExplicitFiniteGeneratorTubes.disjoint_tubes,
    `Poincare4D.ActualCorrectedInfiniteCasson.stageBlock,
    `Poincare4D.ActualCorrectedInfiniteCasson.isClosedEmbedding_stageBlock,
    `Poincare4D.ActualAttachingCoreNDR.originalTube_mem_positive,
    `Poincare4D.ActualFiniteStageRays.localIn,
    `Poincare4D.ActualFiniteStageRays.originalTube_not_negative,
    `Poincare4D.ActualFiniteStageOffSeam.offSeamSet,
    `Poincare4D.ActualFiniteStageOffSeam.isOpen_offSeamSet,
    `Poincare4D.ActualFiniteStageOffSeam.offSeam_subset_range,
    `Poincare4D.ActualFiniteStageOffSeam.isOpenEmbedding_restrict,
    `Poincare4D.ActualFiniteStageOffSeam.offSeam_boundary_iff,
    `Poincare4D.ActualFiniteStageOffSeam.same_level,
    `Poincare4D.ActualFiniteStageOffSeam.adjacent_level,
    `Poincare4D.ActualFiniteStageOffSeam.far_levels,
    `Poincare4D.ActualFiniteStageOffSeam.nodeBlock_eq_of_stage,
    `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff,
    `Poincare4D.ActualStagePositiveSuccessorProof.positiveBoundary_eq,
    `Poincare4D.ActualTerminalAttachingCirclesProof.tube_ne_rootMark,
    `Poincare4D.ActualTerminalAttachingCirclesProof.terminalCircle,
    `Poincare4D.ActualFiniteStageMappingCylinder.negativeFace,
    `Poincare4D.ActualFiniteStageMappingCylinder.positiveBoundary]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import TerminalOpenTubes
import TerminalOpenTubesRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-TERMINAL-OPEN-TUBES.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`TerminalOpenTubesTarget` and `TerminalOpenTubesRaw`, the proof `TerminalOpenTubes`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, an unsafe constant in the producer closure, or an imported module of root's
live positive-collar or boundary-layer scopes.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - the canonical open boundary tube (`interiorBoundaryTube`, `isOpenEmbedding_interiorBoundaryTube`), `tube` and
    `disjoint_tubes`;
  - the original `stageBlock` (closed) and `originalTube_mem_positive`, and root's `localIn` and
    `originalTube_not_negative`;
  - my off-seam machinery (`offSeamSet`, `isOpen_offSeamSet`, `offSeam_subset_range`, `isOpenEmbedding_restrict`,
    `offSeam_boundary_iff`) and the level classification;
  - my `positiveBoundary_eq`, `tube_ne_rootMark` and `terminalCircle`;
  - the frozen `negativeFace` and `positiveBoundary`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

NOT claimed: the positive Stage collar (root's), smooth/Kirby/prescribed framing, Casson moves, 4.3, CH, DET. -/

#print axioms Poincare4D.ActualTerminalOpenTubesProof.terminalOpenTubesTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualTerminalOpenTubesGate
open Poincare4D.ActualTerminalOpenTubesNext
open Poincare4D.ActualTerminalOpenTubesProof (terminalOpenTubesTarget_holds)

example : terminalOpenTubesTarget := terminalOpenTubesTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_terminalOpenTubes : terminalOpenTubesTarget := terminalOpenTubesTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw terminalOpenTubesTarget_holds

end Poincare4D.ActualTerminalOpenTubesGate

''' + audit
open(os.path.join(src, 'GateTerminalOpenTubes.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
