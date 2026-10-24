"""Generate source/GateNativeBandEmbedding.lean from my accepted finite-band gate (06f540abb, Gate-001).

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
g = subprocess.check_output(['git', '-C', REPO, 'show', '06f540abb:research/git_claude/actual_finite_native_band_core/'
                             'source/GateFiniteNativeBandCore.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`FiniteNativeBandCoreTarget, `FiniteNativeBandCoreRaw,
    `FiniteNativeBandCore, `GateFiniteNativeBandCore]''', '''#[`NativeBandEmbeddingTarget, `NativeBandEmbeddingRaw,
    `NativeBandEmbedding, `GateNativeBandEmbedding]''')
audit = audit.replace('`GateFiniteNativeBandCore\n', '`GateNativeBandEmbedding\n')
assert 'GateFiniteNativeBandCore' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualFiniteNativeBandCoreProof.finiteNativeBandCoreTarget_holds\n',
            '  let root := `Poincare4D.ActualNativeBandEmbeddingProof.nativeBandEmbeddingTarget_holds\n')
audit = one(audit, '`Poincare4D.ActualFiniteNativeBandCoreNext.finiteNativeBandCoreTarget',
            '`Poincare4D.ActualNativeBandEmbeddingNext.nativeBandEmbeddingTarget')
i = audit.index('  let required : Array Name := #[')
j = audit.index('  -- collaring-type names: allowed ONLY')
REQUIRED = [
    'Poincare4D.ActualKinkyBlockMappingCylinder.positiveRay_injective',
    'Poincare4D.ActualKinkyBlockMappingCylinder.positiveRay',
    'Poincare4D.ActualAttachingCoreNDR.originalTube_mem_positive',
    'Poincare4D.ExplicitFiniteGeneratorTubes.injective_coreCircle',
    'Poincare4D.ExplicitFiniteGeneratorTubes.disjoint_tubes',
    'Poincare4D.ActualTerminalCompactChartCover.nativeBand_continuous',
    'Poincare4D.ActualTerminalCompactChartCover.nativeBand',
    'Continuous.isClosedEmbedding',
]
audit = audit[:i] + '''  let required : Array Name := #[''' + ',\n    '.join('`' + r for r in REQUIRED) + ''']
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import NativeBandEmbedding
import NativeBandEmbeddingRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-NATIVE-BAND-EMBEDDING.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`NativeBandEmbeddingTarget` and `NativeBandEmbeddingRaw`, the proof `NativeBandEmbedding` (with `exact_consumer`), and
this gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - root's `positiveRay`/`positiveRay_injective` and `originalTube_mem_positive`;
  - the canonical `injective_coreCircle` and `disjoint_tubes`;
  - root's `nativeBand`/`nativeBand_continuous`;
  - Mathlib `Continuous.isClosedEmbedding`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

Per the contract's efficiency clause there is NO import whitelist and no transitive supplier census. NOT claimed:
changed `C_j`, 4.3, DET. -/

#print axioms Poincare4D.ActualNativeBandEmbeddingProof.nativeBandEmbeddingTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeBandEmbeddingGate
open Poincare4D.ActualNativeBandEmbeddingNext
open Poincare4D.ActualNativeBandEmbeddingProof (nativeBandEmbeddingTarget_holds)

example : nativeBandEmbeddingTarget := nativeBandEmbeddingTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_nativeBandEmbedding : nativeBandEmbeddingTarget := nativeBandEmbeddingTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw nativeBandEmbeddingTarget_holds

end Poincare4D.ActualNativeBandEmbeddingGate

''' + audit
if __name__ == '__main__':
    open(os.path.join(src, 'GateNativeBandEmbedding.lean'), 'w').write(gate)
    print('ok', len(gate.splitlines()))
