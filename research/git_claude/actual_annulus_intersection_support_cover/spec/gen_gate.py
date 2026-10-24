"""Generate source/GateAnnulusIntersectionSupportCover.lean from my accepted one-chart gate (cf1c23d39, Gate-001).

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
g = subprocess.check_output(['git', '-C', REPO, 'show', 'cf1c23d39:research/git_claude/actual_annulus_one_chart_localization/'
                             'source/GateAnnulusOneChartLocalization.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`AnnulusOneChartLocalizationTarget, `AnnulusOneChartLocalizationRaw,
    `AnnulusOneChartLocalization, `GateAnnulusOneChartLocalization]''', '''#[`AnnulusIntersectionSupportCoverTarget, `AnnulusIntersectionSupportCoverRaw,
    `AnnulusIntersectionSupportCover, `GateAnnulusIntersectionSupportCover]''')
audit = audit.replace('`GateAnnulusOneChartLocalization\n', '`GateAnnulusIntersectionSupportCover\n')
assert 'GateAnnulusOneChartLocalization' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualAnnulusOneChartLocalizationProof.annulusOneChartLocalizationTarget_holds\n',
            '  let root := `Poincare4D.ActualAnnulusIntersectionSupportCoverProof.annulusIntersectionSupportCoverTarget_holds\n')
audit = one(audit, '`Poincare4D.ActualAnnulusOneChartLocalizationNext.annulusOneChartLocalizationTarget',
            '`Poincare4D.ActualAnnulusIntersectionSupportCoverNext.annulusIntersectionSupportCoverTarget')
i = audit.index('  let required : Array Name := #[')
j = audit.index('  -- collaring-type names: allowed ONLY')
REQUIRED = [
    'Poincare4D.ActualAnnulusOneChartLocalizationProof.block_local',
    'Poincare4D.ActualAnnulusOneChartLocalizationProof.isCompact_chartImage',
    'Poincare4D.ActualTerminalRayBlockInteriorProof.ray_not_mem',
    'Poincare4D.ActualTerminalRayBlockInteriorProof.convexComb_lt_one',
    'Poincare4D.ActualTerminalCompactChartCover.nativeBand',
    'Poincare4D.ActualTerminalCompactChartCover.nativeBand_continuous',
    'Poincare4D.FiniteOrientationTransitions.exists_chartMap',
    'Poincare4D.FiniteOrientationTransitions.chartMap_not_mem_boundary',
    'Poincare4D.FiniteOrientationTransitions.isOpenEmbedding_chartMap',
    'Poincare4D.FiniteOrientationTransitions.isOpen_sourceSet',
    'Poincare4D.FiniteKinkBoundary.boundarySet',
    'IsCompact.elim_finite_subcover',
]
audit = audit[:i] + '''  let required : Array Name := #[''' + ',\n    '.join('`' + r for r in REQUIRED) + ''']
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import AnnulusIntersectionSupportCover
import AnnulusIntersectionSupportCoverRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-ANNULUS-INTERSECTION-SUPPORT-COVER.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`AnnulusIntersectionSupportCoverTarget` and `AnnulusIntersectionSupportCoverRaw`, the proof
`AnnulusIntersectionSupportCover`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - my cf1c23d39 `block_local`/`isCompact_chartImage` and af868319e `ray_not_mem`;
  - root's `nativeBand`;
  - the canonical `exists_chartMap`, `chartMap_not_mem_boundary` and `boundarySet`;
  - Mathlib `IsCompact.elim_finite_subcover`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

Per the contract's efficiency clause there is NO import whitelist and no transitive supplier census. NOT claimed:
multi-chart iteration, changed `C_j` arcs, framing, 4.2/4.3, infinite Casson, DET. -/

#print axioms Poincare4D.ActualAnnulusIntersectionSupportCoverProof.annulusIntersectionSupportCoverTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAnnulusIntersectionSupportCoverGate
open Poincare4D.ActualAnnulusIntersectionSupportCoverNext
open Poincare4D.ActualAnnulusIntersectionSupportCoverProof (annulusIntersectionSupportCoverTarget_holds)

example : annulusIntersectionSupportCoverTarget := annulusIntersectionSupportCoverTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_annulusIntersectionSupportCover : annulusIntersectionSupportCoverTarget :=
  annulusIntersectionSupportCoverTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw annulusIntersectionSupportCoverTarget_holds

end Poincare4D.ActualAnnulusIntersectionSupportCoverGate

''' + audit
if __name__ == '__main__':
    open(os.path.join(src, 'GateAnnulusIntersectionSupportCover.lean'), 'w').write(gate)
    print('ok', len(gate.splitlines()))
