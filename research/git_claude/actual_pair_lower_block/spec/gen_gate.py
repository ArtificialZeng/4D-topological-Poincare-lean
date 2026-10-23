"""Generate source/GatePairLowerBlock.lean from the accepted LB-1 gate (ac875fc56) by asserted single-occurrence
edits: the owned modules, the producer root, the ABSENT replayed theorems, the REQUIRED new tools, and a name guard
against regular-neighbourhood / collaring / transversality theorems in the producer closure."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', 'ac875fc56:research/git_claude/actual_lower_attaching_configuration/'
                             'source/GateLowerAttachingConfiguration.lean']).decode()

def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)

hdr = g[g.index('noncomputable section'):g.index('namespace Poincare4D.ActualLowerAttachingConfigurationGate')]
audit = g[g.index('/-! ## The audit, run LAST'):]
audit = one(audit, '''  let owned : Array Name := #[`LowerAttachingConfigurationTarget, `LowerAttachingConfigurationRaw,
    `LowerAttachingConfiguration, `LowerAttachingConfigurationRetains, `GateLowerAttachingConfiguration]''',
'''  let owned : Array Name := #[`PairLowerBlockTarget, `PairLowerBlockRaw, `Whole3RetainedTarget, `Whole3Retained,
    `PairLowerBlockTools, `PairLowerBlock, `PairLowerBlockRetains, `GatePairLowerBlock]''')
audit = one(audit, '      | none => `GateLowerAttachingConfiguration\n', '      | none => `GatePairLowerBlock\n')
audit = one(audit, '  let root := `Poincare4D.ActualLowerAttachingConfigurationProof.lowerAttachingConfigurationTarget_holds\n',
            '  let root := `Poincare4D.ActualPairLowerBlockProof.pairLowerBlockTarget_holds\n')
audit = one(audit, '''  -- the L0 calibration and the T1 theorem are not even in the import closure: T1 is REPLAYED
  let absent : Array Name := #[`Poincare4D.ActualTopologicalPairRebaseProof.rebaseAtRefl_holds,
    `Poincare4D.ActualTopologicalPairRebaseProof.topologicalPairRebaseTarget_holds]''',
'''  -- the L0 calibration and the T1, whole3 and LB-1 theorems are not even in the import closure: all are REPLAYED
  let absent : Array Name := #[`Poincare4D.ActualTopologicalPairRebaseProof.rebaseAtRefl_holds,
    `Poincare4D.ActualTopologicalPairRebaseProof.topologicalPairRebaseTarget_holds,
    `Poincare4D.ActualMovedWholeThreeHandleProof.movedWholeThreeHandleTarget_holds,
    `Poincare4D.ActualLowerAttachingConfigurationProof.lowerAttachingConfigurationTarget_holds]''')
audit = one(audit, '''  let required : Array Name := #[`Poincare4D.ActualMovedWholeThreeHandleProof.movedWholeThreeHandleTarget_holds,
''', '''  let required : Array Name := #[`Poincare4D.ActualPairLowerBlockReplay.whole3RetainedTarget_holds,
    `Poincare4D.ActualPairLowerBlockTools.level_eq_of_boundary_pullback,
    `Poincare4D.ActualPairLowerBlockTools.cut_face_level,
    `Poincare4D.ActualPairLowerBlockTools.exists_lower_collar,
    `Poincare4D.ActualPairLowerBlockTools.isOpen_range_of_pt,
    `Poincare4D.ActualPairLowerBlockTools.hasInvarianceOfDomain_nativeModelSpace,
    `DifferentialGeometry.Topology.isOpen_range_of_isOpen_of_continuous_injective,
    `DifferentialGeometry.Topology.invariance_of_domain_isOpen_image_of_finrank_eq,
    `Poincare4D.RegularLevelSmoothTransport.exists_original_morse_smooth_level_transport,
    `Poincare4D.AllStrataCommonCut.CutFamily.interior_cell_avoids_ends,
    `Poincare4D.CappedBoundary.boundary_eq_ends,
''')
CL = '  liftIO <| IO.println s!"CLOSURE\\t{seen.size}\\tcore-implemented_by\\t{implBy}"'
audit = one(audit, CL, '''  -- no regular-neighbourhood / collaring / transversality THEOREM name anywhere in the producer closure
  for n in seen.toList do
    let str := n.toString
    for bad in ["egularNeighbo", "ollaring", "BrownCollar", "Transversality.exists"] do
      if (str.splitOn bad).length > 1 then throwError "Suspicious name in the producer closure: {n}"
  liftIO <| IO.println s!"NO-RNBHD\\tregularNeighbo/collaring/BrownCollar/Transversality.exists"
''' + CL)
gate = '''import PairLowerBlockRetains
import PairLowerBlockRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-PAIR-LOWER-BLOCK (LB-2).

It audits ALL declarations of the owned modules:
- the frozen `PairLowerBlockTarget` and `PairLowerBlockRaw`;
- the whole3⁺ replay `Whole3RetainedTarget` / `Whole3Retained`, and the tools `PairLowerBlockTools`;
- the proof `PairLowerBlock` and the expanded consumer `PairLowerBlockRetains`;
- this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN raw consumer (`@exactRaw`).
- `retains_lower_attaching_configuration`: the LB-2 target projects back onto LB-1's frozen target by dropping ONLY
  the two retained `H₂` laws and the new conjunct, so LB-1 is extended, not weakened.
- The producer's closure USES the whole3⁺ replay, strong N3, DG invariance of domain and ONE original band transport.
  It AVOIDS every N5-discharging producer. The T1, whole3 and LB-1 theorems are ABSENT: all three are replayed.
- No regular-neighbourhood, collaring or transversality theorem name occurs in the closure.

NOT claimed: `cp3`, cancellation, the product. -/

#print axioms Poincare4D.ActualPairLowerBlockProof.pairLowerBlockTarget_holds

''' + hdr + '''namespace Poincare4D.ActualPairLowerBlockGate
open Poincare4D.ActualPairLowerBlockNext
open Poincare4D.ActualPairLowerBlockProof (pairLowerBlockTarget_holds)

example : pairLowerBlockTarget := pairLowerBlockTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_pairLowerBlock : pairLowerBlockTarget := pairLowerBlockTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw pairLowerBlockTarget_holds

end Poincare4D.ActualPairLowerBlockGate

''' + audit
open(os.path.join(src, 'GatePairLowerBlock.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
