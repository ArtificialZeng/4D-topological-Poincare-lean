import Poincare4DModern.Outer.BKKPR20_Step1_A2_Refutation5D

/-!
# W2-A2 Acceptance File — Unconditional Refutation of `W2OneFourPlanHyp5D`

Exports the unconditional compiled refutation
`Poincare4DModern.Accept.a2_refuted : ¬ Poincare4DModern.Outer.W2OneFourPlanHyp5D`,
backed by the concrete smooth bounded-spread 5D Morse countermodel `(a2RefS, a2RefC)` on
`CappedCylinder (Set.univ : Set Euc4)` (`R_spread = 10`, `W2No05`, `HasControlledEndPaths5D 1`,
`W2CollarVertical5D`) carrying an explicit infinite index-1 zig-zag tail
(`HasIndex1ZigZagTail5D_A2`) obstructing every finite-layer `W2SurgeryPlan5D`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Accept

/-- Unconditional refutation of the original Step 1B helper target
`Poincare4DModern.Outer.W2OneFourPlanHyp5D` (`Outer/BKKPR20_Step1_W2Reduction5D.lean:184`). -/
theorem a2_refuted : ¬ Poincare4DModern.Outer.W2OneFourPlanHyp5D :=
  Poincare4DModern.Outer.a2_not_w2OneFourPlanHyp5D

#print axioms a2_refuted

end Poincare4DModern.Accept
