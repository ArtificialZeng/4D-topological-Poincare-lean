"""Generate source/GateFiniteSmoothImageTransport.lean from my accepted smooth-piece gate (e95956e5f, Gate-001).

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
g = subprocess.check_output(['git', '-C', REPO, 'show', 'e95956e5f:research/git_claude/actual_smooth_piece_localization/'
                             'source/GateSmoothPieceLocalization.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`SmoothPieceLocalizationTarget, `SmoothPieceLocalizationRaw,
    `SmoothPieceLocalization, `GateSmoothPieceLocalization]''', '''#[`FiniteSmoothImageTransportTarget, `FiniteSmoothImageTransportRaw,
    `FiniteSmoothImageTransport, `GateFiniteSmoothImageTransport]''')
audit = audit.replace('`GateSmoothPieceLocalization\n', '`GateFiniteSmoothImageTransport\n')
assert 'GateSmoothPieceLocalization' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualSmoothPieceLocalizationProof.smoothPieceLocalizationTarget_holds\n',
            '  let root := `Poincare4D.ActualFiniteSmoothImageTransportProof.finiteSmoothImageTransportTarget_holds\n')
audit = one(audit, '`Poincare4D.ActualSmoothPieceLocalizationNext.smoothPieceLocalizationTarget',
            '`Poincare4D.ActualFiniteSmoothImageTransportNext.finiteSmoothImageTransportTarget')
i = audit.index('  let required : Array Name := #[')
j = audit.index('  -- collaring-type names: allowed ONLY')
REQUIRED = [
    'Poincare4D.ActualFiniteChartRelativeAvoidance.SmoothChartTransport',
    'Poincare4D.FiniteOrientationTransitions.chartMap',
    'Poincare4D.FiniteOrientationTransitions.isOpenEmbedding_chartMap',
    'Subtype.isCompact_iff',
    'isCompact_iUnion',
    'ContDiff.comp',
]
audit = audit[:i] + '''  let required : Array Name := #[''' + ',\n    '.join('`' + r for r in REQUIRED) + ''']
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import FiniteSmoothImageTransport
import FiniteSmoothImageTransportRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-FINITE-SMOOTH-IMAGE-TRANSPORT.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`FiniteSmoothImageTransportTarget` and `FiniteSmoothImageTransportRaw`, the proof `FiniteSmoothImageTransport` (with
its named `exact_consumer`), and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - root 06e3707c9's `SmoothChartTransport`;
  - the canonical `chartMap` and `isOpenEmbedding_chartMap`;
  - Mathlib `Subtype.isCompact_iff`, `isCompact_iUnion` and `ContDiff.comp`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

Per the contract's efficiency clause there is NO import whitelist and no transitive supplier census. NOT claimed:
at-most-two closure under composition, target-core clearing, finite composition, DET. -/

#print axioms Poincare4D.ActualFiniteSmoothImageTransportProof.finiteSmoothImageTransportTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteSmoothImageTransportGate
open Poincare4D.ActualFiniteSmoothImageTransportNext
open Poincare4D.ActualFiniteSmoothImageTransportProof (finiteSmoothImageTransportTarget_holds)

example : finiteSmoothImageTransportTarget := finiteSmoothImageTransportTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_finiteSmoothImageTransport : finiteSmoothImageTransportTarget :=
  finiteSmoothImageTransportTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw finiteSmoothImageTransportTarget_holds

end Poincare4D.ActualFiniteSmoothImageTransportGate

''' + audit
if __name__ == '__main__':
    open(os.path.join(src, 'GateFiniteSmoothImageTransport.lean'), 'w').write(gate)
    print('ok', len(gate.splitlines()))
