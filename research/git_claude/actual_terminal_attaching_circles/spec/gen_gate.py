"""Generate source/GateTerminalAttachingCircles.lean from my accepted injection gate (6898962dc): exact upstream
producer clause, private/generated counts, this scope's names.

Changes:
- Frozen-target collaring clause: every such name must lie in closure(canonical nodeBlock); no actualRay here.
- Root's boundary-layer modules (actual_stage_boundary_layers: StageLayerGeometry, StageAnnularShadow,
  StageBoundaryLayers*) make the gate throw if imported. Root's uncommitted avoidance modules are no longer relevant:
  they are sealed in eee4df8e5, and StageSpineSeam is imported on purpose for `originalTube_not_negative`."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', '6898962dc:research/git_claude/actual_stage_positive_injection/'
                             'source/GateStagePositiveInjection.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`StagePositiveInjectionTarget, `StagePositiveInjectionRaw,
    `StagePositiveInjection, `GateStagePositiveInjection]''', '''#[`TerminalAttachingCirclesTarget, `TerminalAttachingCirclesRaw,
    `TerminalAttachingCircles, `GateTerminalAttachingCircles]''')
audit = audit.replace('`GateStagePositiveInjection\n', '`GateTerminalAttachingCircles\n')
assert 'GateStagePositiveInjection' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualStagePositiveInjectionProof.stagePositiveInjectionTarget_holds\n',
            '  let root := `Poincare4D.ActualTerminalAttachingCirclesProof.terminalAttachingCirclesTarget_holds\n')
audit = one(audit, '''  let viaRay := closureOf `Poincare4D.ActualFiniteStageRays.actualRay
  let viaNode0 := closureOf `Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock
  let mut tgtUp : Nat := 0
  for n in (closureOf `Poincare4D.ActualStagePositiveInjectionNext.stagePositiveInjectionTarget).toList do
    if suspicious n then
      unless viaRay.contains n && viaNode0.contains n do
        throwError "Collaring-type name in the frozen target NOT via root's sealed actualRay/canonical nodeBlock: {n}"
      tgtUp := tgtUp + 1
  liftIO <| IO.println s!"TARGET-COLLARING\\t{tgtUp}\\tall via root's sealed actualRay and canonical nodeBlock"
''', '''  let viaNode0 := closureOf `Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock
  let mut tgtUp : Nat := 0
  for n in (closureOf `Poincare4D.ActualTerminalAttachingCirclesNext.terminalAttachingCirclesTarget).toList do
    if suspicious n then
      unless viaNode0.contains n do
        throwError "Collaring-type name in the frozen target NOT via canonical nodeBlock: {n}"
      tgtUp := tgtUp + 1
  liftIO <| IO.println s!"TARGET-COLLARING\\t{tgtUp}\\tall via canonical nodeBlock"
''')
i = audit.index("  -- root's UNCOMMITTED avoidance modules")
j = audit.index('  -- collaring-type names: allowed ONLY')
audit = audit[:i] + '''  -- root's boundary-layer scope (actual_stage_boundary_layers) is NOT imported
  for m in moduleNames do
    if (m.toString.splitOn "StageBoundaryLayers").length > 1 || (m.toString.splitOn "StageLayerGeometry").length > 1 ||
        (m.toString.splitOn "StageAnnularShadow").length > 1 then
      throwError "Unexpectedly imported boundary-layer module: {m}"
  for m in [`StageBoundaryLayersTarget, `StageLayerGeometry, `StageAnnularShadow, `StageBoundaryLayersMain] do
    liftIO <| IO.println s!"NOT-IMPORTED\\t{m}"
  let required : Array Name := #[`Poincare4D.ActualCorrectedInfiniteCasson.stageBlock,
    `Poincare4D.ActualCorrectedInfiniteCasson.isClosedEmbedding_stageBlock,
    `Poincare4D.ExplicitFiniteGeneratorTubes.coreCircle,
    `Poincare4D.ExplicitFiniteGeneratorTubes.injective_coreCircle,
    `Poincare4D.ExplicitFiniteGeneratorTubes.disjoint_tubes,
    `Poincare4D.ActualAttachingCoreNDR.originalTube_mem_positive,
    `Poincare4D.ActualFiniteStageRays.localIn,
    `Poincare4D.ActualFiniteStageRays.originalTube_not_negative,
    `Poincare4D.ActualFiniteStageOffSeam.same_level,
    `Poincare4D.ActualFiniteStageOffSeam.adjacent_level,
    `Poincare4D.ActualFiniteStageOffSeam.far_levels,
    `Poincare4D.ActualFiniteStageOffSeam.nodeBlock_eq_of_stage,
    `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff,
    `Poincare4D.ActualFiniteStageMappingCylinder.negativeFace,
    `Poincare4D.ActualFiniteStageMappingCylinder.positiveBoundary,
    `Poincare4D.ActualStagePositiveBlockCoverNext.localPositivePiece]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import TerminalAttachingCircles
import TerminalAttachingCirclesRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-TERMINAL-ATTACHING-CIRCLES (first package).

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`TerminalAttachingCirclesTarget` and `TerminalAttachingCirclesRaw`, the proof `TerminalAttachingCircles`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, an unsafe constant in the producer closure, or any imported module from
root's boundary-layer scope.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - the original `stageBlock` (closed), `coreCircle`, `injective_coreCircle`, `disjoint_tubes` and
    `originalTube_mem_positive`;
  - root's `localIn` and `originalTube_not_negative`;
  - the level classification (`same_level`, `adjacent_level`, `far_levels`, `nodeBlock_eq_of_stage`) and canonical
    `adjacent_block_equal_iff`;
  - the frozen `negativeFace`, `positiveBoundary` and `localPositivePiece`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`; there are no owned direct references.

NOT claimed: zero-time projection injectivity, boundary layers/annuli (root's), smooth/locally-flat/Kirby structure,
4.3, CH, DET. -/

#print axioms Poincare4D.ActualTerminalAttachingCirclesProof.terminalAttachingCirclesTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualTerminalAttachingCirclesGate
open Poincare4D.ActualTerminalAttachingCirclesNext
open Poincare4D.ActualTerminalAttachingCirclesProof (terminalAttachingCirclesTarget_holds)

example : terminalAttachingCirclesTarget := terminalAttachingCirclesTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_terminalAttachingCircles : terminalAttachingCirclesTarget := terminalAttachingCirclesTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw terminalAttachingCirclesTarget_holds

end Poincare4D.ActualTerminalAttachingCirclesGate

''' + audit
open(os.path.join(src, 'GateTerminalAttachingCircles.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
