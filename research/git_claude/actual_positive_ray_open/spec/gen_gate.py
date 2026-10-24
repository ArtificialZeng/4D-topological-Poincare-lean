"""Generate source/GatePositiveRayOpen.lean from my accepted full-disk gate (0c2c12779, Gate-001).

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
g = subprocess.check_output(['git', '-C', REPO, 'show', '0c2c12779:research/git_claude/actual_native_annular_full_disk/'
                             'source/GateNativeAnnularFullDisk.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`NativeAnnularFullDiskTarget, `NativeAnnularFullDiskRaw,
    `NativeAnnularFullDisk, `GateNativeAnnularFullDisk]''', '''#[`PositiveRayOpenTarget, `PositiveRayOpenRaw,
    `PositiveRayOpen, `GatePositiveRayOpen]''')
audit = audit.replace('`GateNativeAnnularFullDisk\n', '`GatePositiveRayOpen\n')
assert 'GateNativeAnnularFullDisk' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualNativeAnnularFullDiskProof.nativeAnnularFullDiskTarget_holds\n',
            '  let root := `Poincare4D.ActualPositiveRayOpenProof.positiveRayOpenTarget_holds\n')
audit = one(audit, '`Poincare4D.ActualNativeAnnularFullDiskNext.nativeAnnularFullDiskTarget',
            '`Poincare4D.ActualPositiveRayOpenNext.positiveRayOpenTarget')
i = audit.index('  let required : Array Name := #[')
j = audit.index('  -- collaring-type names: allowed ONLY')
REQUIRED = [
    'Poincare4D.ActualKinkyBlockMappingCylinder.positiveRay',
    'Poincare4D.ActualKinkyBlockMappingCylinder.positiveRay_injective',
    'Poincare4D.ActualKinkyBlockMappingCylinder.positiveRay_away',
    'Poincare4D.ActualKinkyBlockMappingCylinder.positiveRay_cover',
    'Poincare4D.ActualKinkyBlockMappingCylinder.blockRay_zero',
    'Poincare4D.ActualKinkyBlockMappingCylinder.blockRay_positive',
    'Poincare4D.ActualKinkyBlockMappingCylinder.blockPresentation',
    'Poincare4D.ActualKinkyBlockMappingCylinder.compactPositive',
    'Continuous.isClosedMap',
    'IsClosedMap.restrictPreimage',
    'isHomeomorph_iff_continuous_isClosedMap_bijective',
]
audit = audit[:i] + '''  let required : Array Name := #[''' + ',\n    '.join('`' + r for r in REQUIRED) + ''']
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import PositiveRayOpen
import PositiveRayOpenRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-POSITIVE-RAY-OPEN.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`PositiveRayOpenTarget` and `PositiveRayOpenRaw`, the proof `PositiveRayOpen` (with `exact_consumer`), and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - root's `positiveRay` with `_injective`/`_away`/`_cover`, `blockRay_zero`/`_positive`, `blockPresentation` and
    `compactPositive`;
  - Mathlib's closed-map and homeomorphism criteria.
- No projection injectivity is used.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

Per the contract's efficiency clause there is NO import whitelist and no transitive supplier census. NOT claimed:
framing, Casson moves, 4.3, DET. -/

#print axioms Poincare4D.ActualPositiveRayOpenProof.positiveRayOpenTarget_holds

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualPositiveRayOpenGate
open Poincare4D.ActualPositiveRayOpenNext
open Poincare4D.ActualPositiveRayOpenProof (positiveRayOpenTarget_holds)

example : positiveRayOpenTarget := positiveRayOpenTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_positiveRayOpen : positiveRayOpenTarget := positiveRayOpenTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw positiveRayOpenTarget_holds

end Poincare4D.ActualPositiveRayOpenGate

''' + audit
if __name__ == '__main__':
    open(os.path.join(src, 'GatePositiveRayOpen.lean'), 'w').write(gate)
    print('ok', len(gate.splitlines()))
