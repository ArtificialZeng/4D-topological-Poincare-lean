"""Generate source/GatePairExteriorOpen.lean from my accepted BOX-CHART gate (c6e27d7c6) by asserted single-occurrence
edits: the owned modules, the producer root, the REQUIRED uses (my box-chart theorem, root's generic placed CP3, the
quotient criterion, the cover and the fibre lemmas), the ABSENT theorems (including root's ORIGINAL cp3 theorem: it is
NOT re-run), and the regular-neighbourhood name guard."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', 'c6e27d7c6:research/git_claude/actual_pair_box_chart/'
                             'source/GatePairBoxChart.lean']).decode()

def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)

hdr = g[g.index('noncomputable section'):g.index('namespace Poincare4D.ActualPairBoxChartGate')]
audit = g[g.index('/-! ## The audit, run LAST'):]
audit = one(audit, '''  let owned : Array Name := #[`PairBoxChartTarget, `PairBoxChartRaw, `PairBoxChartInputs, `PairBoxChartTools,
    `PairBoxChart, `PairBoxChartRetains, `PairBoxChartConsumer, `GatePairBoxChart]''',
'''  let owned : Array Name := #[`PairExteriorOpenTarget, `PairExteriorOpenRaw, `PairExteriorOpen,
    `PairExteriorOpenRetains, `GatePairExteriorOpen]''')
audit = one(audit, '      | none => `GatePairBoxChart\n', '      | none => `GatePairExteriorOpen\n')
audit = one(audit, '  let root := `Poincare4D.ActualPairBoxChartProof.pairBoxChartTarget_holds\n',
            '  let root := `Poincare4D.ActualPairExteriorOpenProof.pairExteriorOpenTarget_holds\n')
audit = one(audit, '''    `Poincare4D.ActualLowerAttachingConfigurationProof.lowerAttachingConfigurationTarget_holds]''',
'''    `Poincare4D.ActualLowerAttachingConfigurationProof.lowerAttachingConfigurationTarget_holds,
    `Poincare4D.ActualBoxCP3OriginalConsumer.originalBoxCP3Target_holds]''')
i = audit.index('  let required : Array Name := #[')
j = audit.index('  for r in required do')
audit = audit[:i] + '''  let required : Array Name := #[`Poincare4D.ActualPairBoxChartProof.pairBoxChartTarget_holds,
    `Poincare4D.ActualBoxCP3Transfer.exists_placedCP3,
    `Poincare4D.ActualBoxCP3Transfer.boxCP3Target_holds,
    `Poincare4D.Geometric23Cancellation.ReferencePair.cp3Target_holds,
    `DifferentialGeometry.Topology.isQuotientMap_adjunctionMk,
    `DifferentialGeometry.Topology.Manifold.Attachment.adjunction_inclusions_cover,
    `DifferentialGeometry.Topology.Manifold.Attachment.adjunctionCell_eq_lower_iff,
    `DifferentialGeometry.Topology.Manifold.Attachment.adjunctionLower_injective,
    `isOpen_sum_iff, `isOpen_sigma_iff,
    `Poincare4D.ActualPairLowerBlockProof.pairLowerBlockTarget_holds]
''' + audit[j:]
gate = '''import PairExteriorOpenRetains
import PairExteriorOpenRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-PAIR-EXTERIOR-OPEN.

It audits ALL declarations of the owned modules:
- the frozen `PairExteriorOpenTarget` and `PairExteriorOpenRaw`;
- the proof `PairExteriorOpen`;
- the projections `PairExteriorOpenRetains`;
- this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN raw consumer (`@exactRaw`).
- `retains_original_box_cp3`: the projection onto root's FROZEN `originalBoxCP3Target`, so all of its premises and
  conclusions are kept. `retains_pair_lower_block`: the projection onto frozen LB-2.
- The producer's closure USES my box-chart theorem as ONE black box, root's generic `exists_placedCP3` (with the SAME
  reference `cp3Target_holds`), and DG's adjunction quotient criterion. Root's ORIGINAL `originalBoxCP3Target_holds`
  is ABSENT: it is not re-run, and neither are the T1, whole3 and LB-1 theorems.
- No regular-neighbourhood, collaring or transversality theorem name occurs in the closure.

NOT claimed: X2 (root), X3, X4, cancellation, Whitney/DET, the product. -/

#print axioms Poincare4D.ActualPairExteriorOpenProof.pairExteriorOpenTarget_holds
#print axioms Poincare4D.ActualPairExteriorOpenRetains.retains_original_box_cp3
#print axioms Poincare4D.ActualPairExteriorOpenRetains.retains_pair_lower_block

''' + hdr + '''namespace Poincare4D.ActualPairExteriorOpenGate
open Poincare4D.ActualPairExteriorOpenNext
open Poincare4D.ActualPairExteriorOpenProof (pairExteriorOpenTarget_holds)

example : pairExteriorOpenTarget := pairExteriorOpenTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_pairExteriorOpen : pairExteriorOpenTarget := pairExteriorOpenTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw pairExteriorOpenTarget_holds

end Poincare4D.ActualPairExteriorOpenGate

''' + audit
open(os.path.join(src, 'GatePairExteriorOpen.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
