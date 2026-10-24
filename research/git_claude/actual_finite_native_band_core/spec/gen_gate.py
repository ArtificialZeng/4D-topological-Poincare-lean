"""Generate source/GateFiniteNativeBandCore.lean from my accepted image-transport gate (bce3e76d3, Gate-001).

Under the contract's efficiency clause it KEEPS:
- the all-owned Kernel/std3/safety audit, private and generated counts included. This covers
  `specializes_single_band` too.
- the transitive closure (no unsafe constant) with REQUIRED direct-supplier names;
- `@exactRaw`;
- the nodeBlock-only collaring clause.

There is NO import whitelist and NO transitive supplier census. Only direct suppliers are pinned (`spec/pins.py`)."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', 'bce3e76d3:research/git_claude/actual_finite_smooth_image_transport/'
                             'source/GateFiniteSmoothImageTransport.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`FiniteSmoothImageTransportTarget, `FiniteSmoothImageTransportRaw,
    `FiniteSmoothImageTransport, `GateFiniteSmoothImageTransport]''', '''#[`FiniteNativeBandCoreTarget, `FiniteNativeBandCoreRaw,
    `FiniteNativeBandCore, `GateFiniteNativeBandCore]''')
audit = audit.replace('`GateFiniteSmoothImageTransport\n', '`GateFiniteNativeBandCore\n')
assert 'GateFiniteSmoothImageTransport' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualFiniteSmoothImageTransportProof.finiteSmoothImageTransportTarget_holds\n',
            '  let root := `Poincare4D.ActualFiniteNativeBandCoreProof.finiteNativeBandCoreTarget_holds\n')
audit = one(audit, '`Poincare4D.ActualFiniteSmoothImageTransportNext.finiteSmoothImageTransportTarget',
            '`Poincare4D.ActualFiniteNativeBandCoreNext.finiteNativeBandCoreTarget')
i = audit.index('  let required : Array Name := #[')
j = audit.index('  -- collaring-type names: allowed ONLY')
REQUIRED = [
    'Poincare4D.ActualFiniteChartRelativeAvoidance.finiteChartRegularAvoidanceTarget_holds',
    'Poincare4D.ActualAnnulusOneChartLocalizationProof.block_local',
    'Poincare4D.ActualAnnulusOneChartLocalizationProof.isCompact_chartImage',
    'Poincare4D.ActualSmoothPieceLocalizationProof.smoothPieceLocalizationTarget_holds',
    'Poincare4D.ActualAnnulusIntersectionSupportCoverProof.local_ball',
    'Poincare4D.ActualAnnulusIntersectionSupportCoverProof.band_interior',
    'Poincare4D.ActualTerminalCompactChartCover.nativeBand_continuous',
    'Poincare4D.FiniteOrientationTransitions.chartMap_not_mem_boundary',
    'Poincare4D.ActualFiniteNativeBandCoreProof.merged_bands',
    'Set.iUnion_sigma',
    'IsCompact.elim_finite_subcover',
]
audit = audit[:i] + '''  let required : Array Name := #[''' + ',\n    '.join('`' + r for r in REQUIRED) + ''']
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import FiniteNativeBandCore
import FiniteNativeBandCoreRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-FINITE-NATIVE-BAND-CORE.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`FiniteNativeBandCoreTarget` and `FiniteNativeBandCoreRaw`, the proof `FiniteNativeBandCore` (with `merged_bands`,
`specializes_single_band` and `exact_consumer`), and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - root 06e3707c9's `finiteChartRegularAvoidanceTarget_holds`, called ONCE with the merged family;
  - my cf1c23d39 `block_local`/`isCompact_chartImage`, e95956e5f `smoothPieceLocalizationTarget_holds`, and
    06f377a51 `local_ball`/`band_interior`;
  - root's `nativeBand_continuous` and the canonical `chartMap_not_mem_boundary`;
  - `merged_bands`, `Set.iUnion_sigma` and `IsCompact.elim_finite_subcover`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

Per the contract's efficiency clause there is NO import whitelist and no transitive supplier census. NOT claimed: the
finite multi-chart iteration (root), changed `C_j` arcs, 4.2/4.3, infinite Casson, DET. -/

#print axioms Poincare4D.ActualFiniteNativeBandCoreProof.finiteNativeBandCoreTarget_holds
#print axioms Poincare4D.ActualFiniteNativeBandCoreProof.specializes_single_band

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteNativeBandCoreGate
open Poincare4D.ActualFiniteNativeBandCoreNext
open Poincare4D.ActualFiniteNativeBandCoreProof (finiteNativeBandCoreTarget_holds)

example : finiteNativeBandCoreTarget := finiteNativeBandCoreTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_finiteNativeBandCore : finiteNativeBandCoreTarget := finiteNativeBandCoreTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw finiteNativeBandCoreTarget_holds

end Poincare4D.ActualFiniteNativeBandCoreGate

''' + audit
if __name__ == '__main__':
    open(os.path.join(src, 'GateFiniteNativeBandCore.lean'), 'w').write(gate)
    print('ok', len(gate.splitlines()))
