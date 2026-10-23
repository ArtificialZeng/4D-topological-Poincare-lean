"""Generate source/GateStagePositiveBlockCover.lean from my accepted global-negative gate (cd6042b6a): strict
frozen-target collaring clause, exact upstream producer clause, private/generated counts, this scope's names."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', 'cd6042b6a:research/git_claude/actual_global_port_negative/'
                             'source/GateGlobalPortNegative.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`GlobalPortNegativeTarget, `GlobalPortNegativeRaw,
    `GlobalPortNegative, `GateGlobalPortNegative]''', '''#[`StagePositiveBlockCoverTarget, `StagePositiveBlockCoverRaw,
    `StagePositiveBlockCover, `GateStagePositiveBlockCover]''')
audit = audit.replace('`GateGlobalPortNegative\n', '`GateStagePositiveBlockCover\n')
assert 'GateGlobalPortNegative' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualGlobalPortNegativeProof.globalPortNegativeTarget_holds\n',
            '  let root := `Poincare4D.ActualStagePositiveBlockCoverProof.stagePositiveBlockCoverTarget_holds\n')
audit = one(audit, '  for t in [`Poincare4D.ActualGlobalPortNegativeNext.globalPortNegativeTarget] do',
            '  for t in [`Poincare4D.ActualStagePositiveBlockCoverNext.stagePositiveBlockCoverTarget] do')
i = audit.index("  -- root's in-development positive-injection module is NOT imported")
j = audit.index('  -- collaring-type names: allowed ONLY')
audit = audit[:i] + '''  -- root's live relative-MC / ray-gluing module is NOT imported
  for m in [`GlobalPortRelative] do
    if moduleNames.contains m then throwError "Unexpectedly imported live module: {m}"
    liftIO <| IO.println s!"NOT-IMPORTED\\t{m}"
  let required : Array Name := #[`Poincare4D.ActualFiniteStageMappingCylinder.positiveBoundary,
    `Poincare4D.ActualCorrectedInfiniteCasson.stageBlock,
    `Poincare4D.ActualStageRetainedBoundary.stageBlock_mem_iff,
    `Poincare4D.ActualCorrectedInfiniteCasson.isClosedEmbedding_stageBlock,
    `Poincare4D.ActualStagePositiveSuccessorProof.positiveBoundary_eq,
    `Poincare4D.ActualStagePositiveSuccessorProof.blockPositive_eq,
    `Poincare4D.ActualStagePositiveSuccessorProof.isClosedEmbedding_mapsTo_restrict,
    `Poincare4D.ActualStageNegativeCornerProof.rootMark_mem_offSeamSet,
    `Poincare4D.ActualFiniteStageOffSeam.exists_block,
    `Poincare4D.ActualMultiportAnnularProof.isClosed_cut,
    `Poincare4D.ActualMultiportAnnularProof.admissible_radii,
    `Poincare4D.ActualStagePositiveBlockCoverProof.parentMark_open_iff]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import StagePositiveBlockCover
import StagePositiveBlockCoverRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-STAGE-POSITIVE-BLOCK-COVER.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`StagePositiveBlockCoverTarget` and `StagePositiveBlockCoverRaw`, the proof `StagePositiveBlockCover`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - root's literal `positiveBoundary`, `stageBlock`, `stageBlock_mem_iff` and closed `stageBlock`;
  - my `positiveBoundary_eq`, `blockPositive_eq`, the closed-restriction lemma and the open root patch;
  - `exists_block`, `isClosed_cut`/`admissible_radii`, and the open-port identification.
- Root's live `GlobalPortRelative` is not imported.
- Collaring-type names: the frozen target contains none, and producer-closure names occur only via canonical
  `nodeBlock`.

NOT claimed: the all-height MC, smooth/Kirby structure, infinite Casson, Whitney/DET, the product. -/

#print axioms Poincare4D.ActualStagePositiveBlockCoverProof.stagePositiveBlockCoverTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualStagePositiveBlockCoverGate
open Poincare4D.ActualStagePositiveBlockCoverNext
open Poincare4D.ActualStagePositiveBlockCoverProof (stagePositiveBlockCoverTarget_holds)

example : stagePositiveBlockCoverTarget := stagePositiveBlockCoverTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_stagePositiveBlockCover : stagePositiveBlockCoverTarget := stagePositiveBlockCoverTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw stagePositiveBlockCoverTarget_holds

end Poincare4D.ActualStagePositiveBlockCoverGate

''' + audit
open(os.path.join(src, 'GateStagePositiveBlockCover.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
