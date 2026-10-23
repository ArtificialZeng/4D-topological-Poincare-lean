"""Generate source/GatePairBoxChart.lean from the accepted LB-2 gate (a7f85f435) by asserted single-occurrence edits:
the owned modules, the producer root, the REQUIRED uses (the LB-2 theorem as a black box, the adjunction fibres, the
proved closed gluing), the ABSENT replayed theorems, and the regular-neighbourhood name guard."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', 'a7f85f435:research/git_claude/actual_pair_lower_block/'
                             'source/GatePairLowerBlock.lean']).decode()

def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)

hdr = g[g.index('noncomputable section'):g.index('namespace Poincare4D.ActualPairLowerBlockGate')]
audit = g[g.index('/-! ## The audit, run LAST'):]
audit = one(audit, '''  let owned : Array Name := #[`PairLowerBlockTarget, `PairLowerBlockRaw, `Whole3RetainedTarget, `Whole3Retained,
    `PairLowerBlockTools, `PairLowerBlock, `PairLowerBlockRetains, `GatePairLowerBlock]''',
'''  let owned : Array Name := #[`PairBoxChartTarget, `PairBoxChartRaw, `PairBoxChartInputs, `PairBoxChartTools,
    `PairBoxChart, `PairBoxChartRetains, `PairBoxChartConsumer, `GatePairBoxChart]''')
audit = one(audit, '      | none => `GatePairLowerBlock\n', '      | none => `GatePairBoxChart\n')
audit = one(audit, '  let root := `Poincare4D.ActualPairLowerBlockProof.pairLowerBlockTarget_holds\n',
            '  let root := `Poincare4D.ActualPairBoxChartProof.pairBoxChartTarget_holds\n')
i = audit.index('  let required : Array Name := #[')
j = audit.index('  for r in required do')
audit = audit[:i] + '''  let required : Array Name := #[`Poincare4D.ActualPairLowerBlockProof.pairLowerBlockTarget_holds,
    `Poincare4D.ActualPairBoxChartTools.exists_box_union_chart,
    `Poincare4D.ActualPairBoxChartTools.isCompact_box,
    `Poincare4D.ActualPairBoxChartTools.isCompact_H2_union_H3,
    `Poincare4D.ActualReferenceFaceUnionProof.exists_union_homeomorph,
    `DifferentialGeometry.Topology.Manifold.Attachment.adjunctionCell_eq_lower_iff,
    `DifferentialGeometry.Topology.Manifold.Attachment.adjunctionLower_injective,
    `DifferentialGeometry.Topology.adjunction_coherence,
    `DifferentialGeometry.Topology.continuous_adjunctionLower,
    `Poincare4D.ActualPairLowerBlockReplay.whole3RetainedTarget_holds,
    `Poincare4D.ActualStrongComposition.strongCompositionTarget_holds]
''' + audit[j:]
gate = '''import PairBoxChartRetains
import PairBoxChartConsumer
import PairBoxChartInputs
import PairBoxChartRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-PAIR-BOX-CHART.

It audits ALL declarations of the owned modules:
- the frozen `PairBoxChartTarget`, `PairBoxChartRaw` and the freeze-time input inhabitance `PairBoxChartInputs`;
- the tools `PairBoxChartTools`, the proof `PairBoxChart`;
- the expanded consumers `PairBoxChartRetains` and `PairBoxChartConsumer`;
- this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN raw consumer (`@exactRaw`).
- `retains_pair_lower_block`: the target projects back onto LB-2's FROZEN `pairLowerBlockTarget`, dropping ONLY the
  new conjunct.
- `boxChartSameWitness_holds`: under isolation, the window premise and the GIVEN `Ψ`, the lower block PRODUCED by the
  sibling LB-1/LB-2 conjunct gets the chart for the SAME `Φψ`/`G`.
- `boxChartInputs_holds`: the new conjunct's hypotheses are inhabited by LB-2's outputs, proved at freeze time.
- The producer's closure USES the LB-2 theorem as ONE black box, the original adjunction fibres and the proved
  closed gluing. It AVOIDS every N5-discharging producer; the T1, whole3 and LB-1 theorems stay ABSENT.
- No regular-neighbourhood, collaring or transversality theorem name occurs in the closure.

NOT claimed: the restriction of `cp3`, its conjugation, the identity extension, cancellation, the product. -/

#print axioms Poincare4D.ActualPairBoxChartProof.pairBoxChartTarget_holds
#print axioms Poincare4D.ActualPairBoxChartRetains.retains_pair_lower_block
#print axioms Poincare4D.ActualPairBoxChartConsumer.boxChartSameWitness_holds

''' + hdr + '''namespace Poincare4D.ActualPairBoxChartGate
open Poincare4D.ActualPairBoxChartNext
open Poincare4D.ActualPairBoxChartProof (pairBoxChartTarget_holds)

example : pairBoxChartTarget := pairBoxChartTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_pairBoxChart : pairBoxChartTarget := pairBoxChartTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw pairBoxChartTarget_holds

end Poincare4D.ActualPairBoxChartGate

''' + audit
open(os.path.join(src, 'GatePairBoxChart.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
