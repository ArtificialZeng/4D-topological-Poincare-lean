import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_SeamLocality5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Opaque witnesses of the two preparatory regular upper-half operations.
The constituent geometric operations are already proved. The existential
statements export exactly the equations needed by the neck construction,
without forcing its elaborator to normalize nested cobordism constructors. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop

section
variable {W_hi M_mid M₁ κ : Type}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

set_option maxHeartbeats 1800000 in
theorem exists_step2_opaque_reparamUpperHalf_5d
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (φ : κ → (unitSphere 3 ≃ₜ unitSphere 3)) :
    ∃ A : RegularUpper3Half5D W_hi M_mid M₁ κ,
      A.hi.botEmb = H.hi.botEmb ∧
      A.hi_r₀ = H.hi_r₀ ∧
      (∀ j, A.hi.H3 j = H.hi.H3 j) ∧
      (∀ j (p : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
        A.hiTube j p = H.hiTube j (φ j p.1, p.2)) ∧
      (∀ j, Set.range (A.hiTube j) ⊆ Set.range (H.hiTube j)) ∧
      (∀ m₁ (s : unitInterval),
        (A.hi.collarHiHomeo.symm (m₁,s)).1 = (H.hi.collarHiHomeo.symm (m₁,s)).1) ∧
      (∀ k, φ k = Homeomorph.refl _ →
        ∀ q : ModelH3, ((A.hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1) := by
  refine ⟨reparamUpperHalf_5d H φ, rfl, rfl, fun _ => rfl, ?_, ?_, fun _ _ => rfl, ?_⟩
  · exact reparamUpperHalf_5d_hiTube H φ
  · exact step2_reparamUpperHalf_range_hiTube_subset H φ
  · intro k hk
    exact (reparamUpperHalf_5d_H3_eq_local H φ k hk).2

set_option maxHeartbeats 1800000 in
theorem exists_step2_opaque_shrinkUpperHalf_5d
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_idx : Set κ) (ρ : κ → ℝ) (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j ≤ 1 / 2) :
    ∃ A : RegularUpper3Half5D W_hi M_mid M₁ κ,
      A.hi.botEmb = H.hi.botEmb ∧
      A.hi_r₀ = H.hi_r₀ ∧
      A.hiBelt3 = H.hiBelt3 ∧
      (∀ j (hj : j ∈ S_idx) (p : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
        A.hiTube j p = H.hiTube j (p.1, ⟨ρ j • p.2.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ0 j)]
          have h : ρ j * ‖p.2.1‖ ≤ ρ j * 2 :=
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) (hρ0 j).le
          linarith [hρ1 j]⟩)) ∧
      (∀ j, j ∉ S_idx → A.hiTube j = H.hiTube j) ∧
      (∀ j, Set.range (A.hiTube j) ⊆ Set.range (H.hiTube j)) ∧
      (∀ m₁ (s : unitInterval),
        (m₁ ∉ (⋃ j ∈ S_idx, U_top H j) ∨ (1 / 2 : ℝ) ≤ s.1) →
        (A.hi.collarHiHomeo.symm (m₁,s)).1 = (H.hi.collarHiHomeo.symm (m₁,s)).1) ∧
      (∀ k, k ∉ S_idx → A.hi.H3 k = H.hi.H3 k ∧
        ∀ q : ModelH3, ((A.hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1) := by
  refine ⟨shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj p
    exact shrinkUpperHalf_5d_hiTube_mem H S_idx ρ hρ0 hρ1 hj p
  · intro j hj
    funext p
    exact shrinkUpperHalf_5d_hiTube_not_mem H S_idx ρ hρ0 hρ1 hj p
  · exact step2_shrinkUpperHalf_range_hiTube_subset H S_idx ρ hρ0 hρ1
  · exact shrinkUpperHalf_5d_collarHi_outside_local H S_idx ρ hρ0 hρ1
  · intro k hk
    exact shrinkUpperHalf_5d_H3_not_mem_local H S_idx ρ hρ0 hρ1 hk

end

#print axioms exists_step2_opaque_reparamUpperHalf_5d
#print axioms exists_step2_opaque_shrinkUpperHalf_5d

end Poincare4DModern.Outer
