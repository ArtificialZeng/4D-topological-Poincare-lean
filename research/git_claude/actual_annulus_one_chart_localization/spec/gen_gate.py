"""Generate source/GateAnnulusOneChartLocalization.lean from my accepted chart-pieces gate (92f1f4d70, Gate-001).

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
g = subprocess.check_output(['git', '-C', REPO, 'show', '92f1f4d70:research/git_claude/actual_terminal_shadow_chart_pieces/'
                             'source/GateTerminalShadowChartPieces.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`TerminalShadowChartPiecesTarget, `TerminalShadowChartPiecesRaw,
    `TerminalShadowChartPieces, `GateTerminalShadowChartPieces]''', '''#[`AnnulusOneChartLocalizationTarget, `AnnulusOneChartLocalizationRaw,
    `AnnulusOneChartLocalization, `GateAnnulusOneChartLocalization]''')
audit = audit.replace('`GateTerminalShadowChartPieces\n', '`GateAnnulusOneChartLocalization\n')
assert 'GateTerminalShadowChartPieces' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualTerminalShadowChartPiecesProof.terminalShadowChartPiecesTarget_holds\n',
            '  let root := `Poincare4D.ActualAnnulusOneChartLocalizationProof.annulusOneChartLocalizationTarget_holds\n')
audit = one(audit, '`Poincare4D.ActualTerminalShadowChartPiecesNext.terminalShadowChartPiecesTarget',
            '`Poincare4D.ActualAnnulusOneChartLocalizationNext.annulusOneChartLocalizationTarget')
i = audit.index('  let required : Array Name := #[')
j = audit.index('  -- collaring-type names: allowed ONLY')
REQUIRED = [
    'Poincare4D.ActualTerminalShadowChartPiecesProof.terminalShadowChartPiecesTarget_holds',
    'Poincare4D.FiniteOrientationTransitions.chartMap_overlap_transition',
    'Poincare4D.FiniteOrientationTransitions.transition',
    'Poincare4D.FiniteOrientationTransitions.transitionLinear',
    'Poincare4D.FiniteOrientationTransitions.isOpenEmbedding_chartMap',
    'Poincare4D.FiniteOrientationTransitions.chartMap',
    'Poincare4D.ActualTerminalCompactChartCover.nativeBand',
    'Poincare4D.ActualTerminalCompactChartCover.nativeBand_continuous',
    'Poincare4D.ActualTerminalShadowSmoothPieces.original_stage_ray',
    'Poincare4D.ActualStageBoundaryLayers.shadow',
    'Subtype.isCompact_iff',
]
audit = audit[:i] + '''  let required : Array Name := #[''' + ',\n    '.join('`' + r for r in REQUIRED) + ''']
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import AnnulusOneChartLocalization
import AnnulusOneChartLocalizationRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-ANNULUS-ONE-CHART-LOCALIZATION.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`AnnulusOneChartLocalizationTarget` and `AnnulusOneChartLocalizationRaw`, the proof `AnnulusOneChartLocalization`,
and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - my 92f1f4d70 pieces;
  - the canonical `chartMap_overlap_transition`, `transition` and `transitionLinear`;
  - root's `nativeBand` and `original_stage_ray`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

Per the contract's efficiency clause there is NO import whitelist and no transitive supplier census. NOT claimed:
changed `C_j` arcs, multi-chart iteration, old-pair protection, framing, Whitney, DET. -/

#print axioms Poincare4D.ActualAnnulusOneChartLocalizationProof.annulusOneChartLocalizationTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAnnulusOneChartLocalizationGate
open Poincare4D.ActualAnnulusOneChartLocalizationNext
open Poincare4D.ActualAnnulusOneChartLocalizationProof (annulusOneChartLocalizationTarget_holds)

example : annulusOneChartLocalizationTarget := annulusOneChartLocalizationTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_annulusOneChartLocalization : annulusOneChartLocalizationTarget :=
  annulusOneChartLocalizationTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw annulusOneChartLocalizationTarget_holds

end Poincare4D.ActualAnnulusOneChartLocalizationGate

''' + audit
if __name__ == '__main__':
    open(os.path.join(src, 'GateAnnulusOneChartLocalization.lean'), 'w').write(gate)
    print('ok', len(gate.splitlines()))
