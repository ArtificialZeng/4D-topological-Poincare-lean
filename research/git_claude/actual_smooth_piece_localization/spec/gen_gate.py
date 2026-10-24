"""Generate source/GateSmoothPieceLocalization.lean from my accepted support-cover gate (06f377a51, Gate-001).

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
g = subprocess.check_output(['git', '-C', REPO, 'show', '06f377a51:research/git_claude/actual_annulus_intersection_support_cover/'
                             'source/GateAnnulusIntersectionSupportCover.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`AnnulusIntersectionSupportCoverTarget, `AnnulusIntersectionSupportCoverRaw,
    `AnnulusIntersectionSupportCover, `GateAnnulusIntersectionSupportCover]''', '''#[`SmoothPieceLocalizationTarget, `SmoothPieceLocalizationRaw,
    `SmoothPieceLocalization, `GateSmoothPieceLocalization]''')
audit = audit.replace('`GateAnnulusIntersectionSupportCover\n', '`GateSmoothPieceLocalization\n')
assert 'GateAnnulusIntersectionSupportCover' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualAnnulusIntersectionSupportCoverProof.annulusIntersectionSupportCoverTarget_holds\n',
            '  let root := `Poincare4D.ActualSmoothPieceLocalizationProof.smoothPieceLocalizationTarget_holds\n')
audit = one(audit, '`Poincare4D.ActualAnnulusIntersectionSupportCoverNext.annulusIntersectionSupportCoverTarget',
            '`Poincare4D.ActualSmoothPieceLocalizationNext.smoothPieceLocalizationTarget')
i = audit.index('  let required : Array Name := #[')
j = audit.index('  -- collaring-type names: allowed ONLY')
REQUIRED = [
    'Poincare4D.ActualAnnulusOneChartLocalizationProof.transition_contDiff',
    'Poincare4D.ActualAnnulusOneChartLocalizationProof.isCompact_chartImage',
    'Poincare4D.FiniteOrientationTransitions.chartMap_overlap_transition',
    'Poincare4D.FiniteOrientationTransitions.transition',
    'Poincare4D.FiniteOrientationTransitions.chartMap',
    'Poincare4D.FiniteOrientationTransitions.isOpenEmbedding_chartMap',
    'Poincare4D.FiniteKinkPlumbing.instT2Space',
]
audit = audit[:i] + '''  let required : Array Name := #[''' + ',\n    '.join('`' + r for r in REQUIRED) + ''']
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import SmoothPieceLocalization
import SmoothPieceLocalizationRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-SMOOTH-PIECE-LOCALIZATION.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`SmoothPieceLocalizationTarget` and `SmoothPieceLocalizationRaw`, the proof `SmoothPieceLocalization` (with its named
`exact_consumer`), and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - my cf1c23d39 `transition_contDiff` and `isCompact_chartImage`;
  - the canonical `chartMap_overlap_transition`, `transition` and `chartMap`;
  - the T2 instance of the original quotient.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

Per the contract's efficiency clause there is NO import whitelist and no transitive supplier census. NOT claimed:
target-core clearing and finite composition (root), changed `C_j` arcs, framing, DET. -/

#print axioms Poincare4D.ActualSmoothPieceLocalizationProof.smoothPieceLocalizationTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSmoothPieceLocalizationGate
open Poincare4D.ActualSmoothPieceLocalizationNext
open Poincare4D.ActualSmoothPieceLocalizationProof (smoothPieceLocalizationTarget_holds)

example : smoothPieceLocalizationTarget := smoothPieceLocalizationTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_smoothPieceLocalization : smoothPieceLocalizationTarget := smoothPieceLocalizationTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw smoothPieceLocalizationTarget_holds

end Poincare4D.ActualSmoothPieceLocalizationGate

''' + audit
if __name__ == '__main__':
    open(os.path.join(src, 'GateSmoothPieceLocalization.lean'), 'w').write(gate)
    print('ok', len(gate.splitlines()))
