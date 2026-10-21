import GroupRingSignPairing

namespace Poincare4D.GroupRingSignPairingConsumers

/-- The exact frozen raw contract is consumed without extra input. -/
theorem exact_raw_consumer :
    Poincare4D.GroupRingSignPairingTargets.existsLabelPreservingOppositePairingTarget :=
  @Poincare4D.GroupRingSignPairing.exists_label_preserving_opposite_pairing

/-- Direct elaboration of the raw public signature, independent of its target alias. -/
theorem exact_expanded_consumer
    {I G : Type*} [Fintype I] [Group G]
    (label : I → G) (sign : I → ℤ)
    (hsign : ∀ i, sign i = 1 ∨ sign i = -1)
    (hzero : ∑ i, Finsupp.single (label i) (sign i) = (0 : G →₀ ℤ)) :
    ∃ σ : I ≃ I, Function.Involutive σ ∧
      (∀ i, σ i ≠ i) ∧ (∀ i, label (σ i) = label i) ∧
      ∀ i, sign (σ i) = -sign i :=
  Poincare4D.GroupRingSignPairing.exists_label_preserving_opposite_pairing
    label sign hsign hzero

#print axioms exact_raw_consumer
#print axioms exact_expanded_consumer
#print axioms Poincare4D.GroupRingSignPairing.exists_label_preserving_opposite_pairing
#print Poincare4D.GroupRingSignPairing.exists_label_preserving_opposite_pairing

end Poincare4D.GroupRingSignPairingConsumers
