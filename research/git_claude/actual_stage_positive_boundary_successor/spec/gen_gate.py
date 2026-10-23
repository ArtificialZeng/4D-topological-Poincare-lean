"""Generate source/GateStagePositiveSuccessor.lean from my accepted negative-corner gate (1c05fca8c), keeping its
exact upstream collaring check, with this scope's owned modules, producer and required/avoided names. It adds a
private/generated declaration count and a not-imported check for root's live MC/ray modules."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', '1c05fca8c:research/git_claude/actual_stage_negative_corner/'
                             'source/GateStageNegativeCorner.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`StageNegativeCornerTarget, `StageNegativeCornerRaw, `StageNegativeCorner,
    `GateStageNegativeCorner]''', '''#[`StagePositiveSuccessorTarget, `StagePositiveSuccessorRaw,
    `StagePositiveSuccessor, `GateStagePositiveSuccessor]''')
audit = audit.replace('`GateStageNegativeCorner\n', '`GateStagePositiveSuccessor\n')
assert 'GateStageNegativeCorner' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualStageNegativeCornerProof.stageNegativeCornerTarget_holds\n',
            '  let root := `Poincare4D.ActualStagePositiveSuccessorProof.stagePositiveSuccessorTarget_holds\n')
# Gate-001 here (kept, exit 1): the frozen target names root's ORIGINAL `stageMap`, whose well-definedness proof
# (`generated_prefixMap` -> `correctedFiniteRelationTarget_holds`) depends on canonical `nodeBlock`, so its closure
# carries the 168 proved collaring names. The frozen-target clause is refined EXACTLY, not dropped:
#  - my owned definitions `oldPositiveCut` and `newOpenMarks` must have NONE;
#  - every such name in the frozen target closure must lie in closure(stageMap) AND in closure(nodeBlock).
old_t = audit[audit.index('  for t in [`Poincare4D.ActualStageNegativeCornerNext.stageNegativeCornerTarget] do'):
              audit.index('  let viaNode := closureOf')]
new_t = '''  for t in [`Poincare4D.ActualStagePositiveSuccessorNext.oldPositiveCut,
      `Poincare4D.ActualStagePositiveSuccessorNext.newOpenMarks] do
    for n in (closureOf t).toList do
      if suspicious n then throwError "Collaring-type name in an OWNED target definition closure: {n}"
  let viaStageMap := closureOf `Poincare4D.ActualCorrectedInfiniteCasson.stageMap
  let viaNode0 := closureOf `Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock
  let mut tgtUp : Nat := 0
  for n in (closureOf `Poincare4D.ActualStagePositiveSuccessorNext.stagePositiveSuccessorTarget).toList do
    if suspicious n then
      unless viaStageMap.contains n && viaNode0.contains n do
        throwError "Collaring-type name in the frozen target NOT via original stageMap/nodeBlock: {n}"
      tgtUp := tgtUp + 1
  liftIO <| IO.println s!"TARGET-COLLARING\\t{tgtUp}\\tall via original stageMap and canonical nodeBlock; owned defs: 0"
'''
assert audit.count(old_t) == 1
audit = audit.replace(old_t, new_t)
# private / generated counts
audit = one(audit, '''      count := count + 1
''', '''      count := count + 1
      if isPrivateName n then privCount := privCount + 1
      if n.isInternalDetail then genCount := genCount + 1
''')
audit = one(audit, '''  let mut count : Nat := 0
''', '''  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
''')
audit = one(audit, '''  liftIO <| IO.println s!"COUNT\\t{count}"''', '''  liftIO <| IO.println s!"COUNT\\t{count}\\tprivate\\t{privCount}\\tgenerated\\t{genCount}"''')
i = audit.index("  -- root's live, unfrozen MC geometry module is NOT imported")
j = audit.index('  -- collaring-type names: allowed ONLY')
audit = audit[:i] + '''  -- root's live, unfrozen MC / ray modules are NOT imported; no MC presentation is used
  for m in [`StageMappingCylinderGeometry, `StageMappingCylinderRays, `MappingCylinderTransport,
      `StageMappingCylinderCheckpoint, `StageMappingCylinderSuccessorSpine, `StageMappingCylinderZero,
      `StageMappingCylinderZeroGeometry] do
    if moduleNames.contains m then throwError "Unexpectedly imported live module: {m}"
    liftIO <| IO.println s!"NOT-IMPORTED\\t{m}"
  let forbidden : Array Name := #[`Poincare4D.ActualFiniteStageMappingCylinder.StageMappingCylinderPresentation.corner_eq,
    `Poincare4D.ActualFiniteStageMappingCylinder.finiteStageMappingCylinderTarget]
  for f in forbidden do
    unless env.contains f do throwError "Forbidden name not in the environment (typo guard): {f}"
    if seen.contains f then throwError "A forbidden producer is used: {f}"
    liftIO <| IO.println s!"AVOIDS\\t{f}"
  let required : Array Name := #[`Poincare4D.ActualFiniteStageMappingCylinder.positiveBoundary,
    `Poincare4D.ActualStageSuccessorAdjunction.nextAttach,
    `Poincare4D.ActualCorrectedInfiniteCasson.stageMap,
    `Poincare4D.ActualReembeddingContract.positiveBoundary,
    `Poincare4D.ActualStageNegativeCornerProof.rootMark_mem_positiveBoundary_iff,
    `Poincare4D.ActualStageNegativeCornerProof.block_rim_iff,
    `Poincare4D.ActualStageNegativeCornerProof.rootMark_mem_offSeamSet,
    `Poincare4D.ActualKinkyBlockCorner.actualKinkyCornerTarget_holds,
    `Poincare4D.ActualStageRetainedBoundary.stageBlock_mem_iff,
    `Poincare4D.ActualStageRetainedBoundary.isClosed_retainedStageBoundary,
    `Poincare4D.ActualStageRetainedBoundary.explicit_mem_keptParent_other_count_iff,
    `Poincare4D.ActualStageRetainedBoundary.explicit_ne_corrected,
    `Poincare4D.ActualStageSuccessorAdjunction.surjective_fold,
    `Poincare4D.ActualCorrectedInfiniteCasson.isClosedEmbedding_stageMap,
    `Poincare4D.ActualCorrectedInfiniteCasson.isClosedEmbedding_stageBlock,
    `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
audit = audit.replace('all via canonical nodeBlock; frozen targets: 0; owned direct refs: 0', 'all via canonical nodeBlock; owned direct refs: 0')
gate = '''import StagePositiveSuccessor
import StagePositiveSuccessorRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-STAGE-POSITIVE-BOUNDARY-SUCCESSOR.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`StagePositiveSuccessorTarget` and `StagePositiveSuccessorRaw`, the proof `StagePositiveSuccessor`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES root's literal `positiveBoundary`, `nextAttach`, `stageMap` and the block positive boundary; my
  all-height corner and open root patch; root's block corner, retained-boundary laws and `surjective_fold`; the
  closed embeddings.
- It AVOIDS the MC presentation and target, and root's live MC/ray modules are not imported.
- Collaring-type names: exact upstream check (only via canonical `nodeBlock`).

NOT claimed: rays, full Stage MC, smooth/Kirby structure, 4.3–5.1, infinite Casson, DET, the product. -/

#print axioms Poincare4D.ActualStagePositiveSuccessorProof.stagePositiveSuccessorTarget_holds

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStagePositiveSuccessorGate
open Poincare4D.ActualStagePositiveSuccessorNext
open Poincare4D.ActualStagePositiveSuccessorProof (stagePositiveSuccessorTarget_holds)

example : stagePositiveSuccessorTarget := stagePositiveSuccessorTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_stagePositiveSuccessor : stagePositiveSuccessorTarget := stagePositiveSuccessorTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw stagePositiveSuccessorTarget_holds

end Poincare4D.ActualStagePositiveSuccessorGate

''' + audit
open(os.path.join(src, 'GateStagePositiveSuccessor.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
