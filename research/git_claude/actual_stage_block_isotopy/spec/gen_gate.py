"""Generate source/GateStageBlockIsotopy.lean from my accepted positive-ray gate (f83202f09, Gate-001).

Under the contract's efficiency clause it KEEPS:
- the all-owned Kernel/std3/safety audit, private and generated counts included;
- the transitive closure (no unsafe constant) with REQUIRED direct-supplier names;
- `@exactRaw`;
- the nodeBlock-only collaring clause.

There is NO import whitelist and NO transitive supplier census. Only direct suppliers are pinned (`spec/pins.py`)."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', 'f83202f09:research/git_claude/actual_positive_ray_open/'
                             'source/GatePositiveRayOpen.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`PositiveRayOpenTarget, `PositiveRayOpenRaw,
    `PositiveRayOpen, `GatePositiveRayOpen]''', '''#[`StageBlockIsotopyTarget, `StageBlockIsotopyRaw,
    `StageBlockIsotopy, `GateStageBlockIsotopy]''')
audit = audit.replace('`GatePositiveRayOpen\n', '`GateStageBlockIsotopy\n')
assert 'GatePositiveRayOpen' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualPositiveRayOpenProof.positiveRayOpenTarget_holds\n',
            '  let root := `Poincare4D.ActualStageBlockIsotopyProof.stageBlockIsotopyTarget_holds\n')
audit = one(audit, '`Poincare4D.ActualPositiveRayOpenNext.positiveRayOpenTarget',
            '`Poincare4D.ActualStageBlockIsotopyNext.stageBlockIsotopyTarget')
i = audit.index('  let required : Array Name := #[')
j = audit.index('  -- collaring-type names: allowed ONLY')
REQUIRED = [
    'Poincare4D.ActualFiniteStageOffSeam.same_level',
    'Poincare4D.ActualFiniteStageOffSeam.adjacent_level',
    'Poincare4D.ActualFiniteStageOffSeam.far_levels',
    'Poincare4D.ActualFiniteStageOffSeam.nodeBlock_eq_of_stage',
    'Poincare4D.ActualFiniteStageOffSeam.exists_block',
    'Poincare4D.ActualFiniteStageOffSeam.otherBlocks',
    'Poincare4D.ActualFiniteStageOffSeam.isClosed_otherBlocks',
    'Poincare4D.ActualFiniteStageOffSeam.mem_otherBlocks',
    'Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff',
    'Poincare4D.CoreFramedTubeBridge.explicitAttachMap_mem_boundary',
    'Poincare4D.ActualStageRetainedBoundary.corrected_mem_boundary',
    'Poincare4D.ActualStageRetainedBoundary.stageBlock_mem_iff',
    'Poincare4D.ActualCorrectedInfiniteCasson.isClosedEmbedding_stageBlock',
    'Poincare4D.ActualCorrectedInfiniteCasson.injective_stageBlock',
    'Poincare4D.ActualCorrectedInfiniteCasson.stageBlock',
    'ContinuousOn.union_of_isClosed',
]
audit = audit[:i] + '''  let required : Array Name := #[''' + ',\n    '.join('`' + r for r in REQUIRED) + ''']
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import StageBlockIsotopy
import StageBlockIsotopyRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-STAGE-BLOCK-ISOTOPY.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`StageBlockIsotopyTarget` and `StageBlockIsotopyRaw`, the proof `StageBlockIsotopy` (with `exact_consumer` and
`expanded_consumer`), and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - my `StageOffSeam` classification: `same_level`/`adjacent_level`/`far_levels`/`nodeBlock_eq_of_stage`,
    `exists_block` and `otherBlocks` with `isClosed_otherBlocks`/`mem_otherBlocks`;
  - the original seam law `adjacent_block_equal_iff`, with `explicitAttachMap_mem_boundary` and root's
    `corrected_mem_boundary`;
  - root's `stageBlock_mem_iff`, `isClosedEmbedding_stageBlock`/`injective_stageBlock`;
  - Mathlib `ContinuousOn.union_of_isClosed`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

Per the contract's efficiency clause there is NO import whitelist and no transitive supplier census. NOT claimed:
changed `C_j`, Casson moves, framing, 4.3, DET. -/

#print axioms Poincare4D.ActualStageBlockIsotopyProof.stageBlockIsotopyTarget_holds
#print axioms Poincare4D.ActualStageBlockIsotopyProof.expanded_consumer

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageBlockIsotopyGate
open Poincare4D.ActualStageBlockIsotopyNext
open Poincare4D.ActualStageBlockIsotopyProof (stageBlockIsotopyTarget_holds)

example : stageBlockIsotopyTarget := stageBlockIsotopyTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_stageBlockIsotopy : stageBlockIsotopyTarget := stageBlockIsotopyTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw stageBlockIsotopyTarget_holds

end Poincare4D.ActualStageBlockIsotopyGate

''' + audit
if __name__ == '__main__':
    open(os.path.join(src, 'GateStageBlockIsotopy.lean'), 'w').write(gate)
    print('ok', len(gate.splitlines()))
