"""Generate source/GateNativeAnnularFullDisk.lean from my accepted band-embedding gate (ec0811eef, Gate-001).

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
g = subprocess.check_output(['git', '-C', REPO, 'show', 'ec0811eef:research/git_claude/actual_native_band_embedding/'
                             'source/GateNativeBandEmbedding.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`NativeBandEmbeddingTarget, `NativeBandEmbeddingRaw,
    `NativeBandEmbedding, `GateNativeBandEmbedding]''', '''#[`NativeAnnularFullDiskTarget, `NativeAnnularFullDiskRaw,
    `NativeAnnularFullDisk, `GateNativeAnnularFullDisk]''')
audit = audit.replace('`GateNativeBandEmbedding\n', '`GateNativeAnnularFullDisk\n')
assert 'GateNativeBandEmbedding' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualNativeBandEmbeddingProof.nativeBandEmbeddingTarget_holds\n',
            '  let root := `Poincare4D.ActualNativeAnnularFullDiskProof.nativeAnnularFullDiskTarget_holds\n')
audit = one(audit, '`Poincare4D.ActualNativeBandEmbeddingNext.nativeBandEmbeddingTarget',
            '`Poincare4D.ActualNativeAnnularFullDiskNext.nativeAnnularFullDiskTarget')
i = audit.index('  let required : Array Name := #[')
j = audit.index('  -- collaring-type names: allowed ONLY')
REQUIRED = [
    'Poincare4D.ActualKinkyBlockMappingCylinder.positiveRay_injective',
    'Poincare4D.ActualKinkyBlockMappingCylinder.positiveRay',
    'Poincare4D.ActualAttachingCoreNDR.originalTube_mem_positive',
    'Poincare4D.ExplicitFiniteGeneratorTubes.isClosedEmbedding_tube',
    'Poincare4D.ExplicitFiniteGeneratorTubes.disjoint_tubes',
    'Poincare4D.ExplicitFiniteGeneratorTubes.tube',
    'Poincare4D.ActualNativeBandEmbeddingProof.clock_pos',
    'Poincare4D.ActualNativeBandEmbeddingProof.clock_injective',
    'Poincare4D.FiniteKinkRetraction.continuous_homotopyFun',
    'Continuous.isClosedEmbedding',
]
audit = audit[:i] + '''  let required : Array Name := #[''' + ',\n    '.join('`' + r for r in REQUIRED) + ''']
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import NativeAnnularFullDisk
import NativeAnnularFullDiskRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-NATIVE-ANNULAR-FULL-DISK.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`NativeAnnularFullDiskTarget` (with its literal `fullBand`) and `NativeAnnularFullDiskRaw`, the proof
`NativeAnnularFullDisk` (with `exact_consumer`), and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - root's `positiveRay`/`positiveRay_injective` and `originalTube_mem_positive`;
  - the canonical `tube`, `isClosedEmbedding_tube` and `disjoint_tubes`;
  - my ec0811eef `clock_pos`/`clock_injective`;
  - `continuous_homotopyFun` and Mathlib `Continuous.isClosedEmbedding`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

Per the contract's efficiency clause there is NO import whitelist and no transitive supplier census. NOT claimed:
openness/local flatness, framing, changed `C_j`, 4.3. -/

#print axioms Poincare4D.ActualNativeAnnularFullDiskProof.nativeAnnularFullDiskTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeAnnularFullDiskGate
open Poincare4D.ActualNativeAnnularFullDiskNext
open Poincare4D.ActualNativeAnnularFullDiskProof (nativeAnnularFullDiskTarget_holds)

example : nativeAnnularFullDiskTarget := nativeAnnularFullDiskTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_nativeAnnularFullDisk : nativeAnnularFullDiskTarget := nativeAnnularFullDiskTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw nativeAnnularFullDiskTarget_holds

end Poincare4D.ActualNativeAnnularFullDiskGate

''' + audit
if __name__ == '__main__':
    open(os.path.join(src, 'GateNativeAnnularFullDisk.lean'), 'w').write(gate)
    print('ok', len(gate.splitlines()))
