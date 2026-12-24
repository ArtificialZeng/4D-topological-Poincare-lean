import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckLocality5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The seam of an actual regular upper handle in its top collar is
characterized by its belt marking. This separates seam locality and
tube-range containment from the large single-slide construction. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop

section Seam
variable {W_hi M_mid M₁ κ : Type}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

lemma step2_upperSeam_mem_iff_beltRange (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (k : κ) (m₁ : M₁) :
    (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.H3 k ↔ m₁ ∈ Set.range (H.hiBelt3 k) := by
  constructor
  · intro hmem
    let w := (H.hi.collarHiHomeo.symm (m₁, 0)).1
    let q := H.hi.h3Chart k ⟨w,hmem⟩
    have heq : w = ((H.hi.h3Chart k).symm q).1 :=
      (congrArg Subtype.val ((H.hi.h3Chart k).symm_apply_apply ⟨w,hmem⟩)).symm
    obtain ⟨hB,_,hm⟩ := H.hi_inter_collar_H3 k m₁ 0 q heq
    exact ⟨⟨q.1,hB⟩,hm.symm⟩
  · rintro ⟨q,rfl⟩
    rw [H.hiBelt3_collar k q]
    exact ((H.hi.h3Chart k).symm ⟨q.1,q.2.1⟩).2

lemma step2_upperSeam_nonmem_of_belt_eq
    (A B : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (k : κ) (m₁ : M₁) (hBelt : B.hiBelt3 k = A.hiBelt3 k)
    (hA : (A.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ A.hi.H3 k) :
    (B.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ B.hi.H3 k := by
  rw [step2_upperSeam_mem_iff_beltRange B k m₁,hBelt]
  rwa [step2_upperSeam_mem_iff_beltRange A k m₁] at hA

lemma step2_reparamUpperHalf_range_hiTube_subset
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (φ : κ → (unitSphere 3 ≃ₜ unitSphere 3)) (j : κ) :
    Set.range ((reparamUpperHalf_5d H φ).hiTube j) ⊆ Set.range (H.hiTube j) := by
  rintro _ ⟨p,rfl⟩
  exact ⟨(φ j p.1,p.2),rfl⟩

lemma step2_shrinkUpperHalf_range_hiTube_subset
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_idx : Set κ) (ρ : κ → ℝ) (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j ≤ 1 / 2)
    (j : κ) :
    Set.range ((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hiTube j) ⊆ Set.range (H.hiTube j) := by
  rintro _ ⟨p,rfl⟩
  by_cases hj : j ∈ S_idx
  · rw [shrinkUpperHalf_5d_hiTube_mem H S_idx ρ hρ0 hρ1 hj]
    exact mem_range_self _
  · rw [shrinkUpperHalf_5d_hiTube_not_mem H S_idx ρ hρ0 hρ1 hj]
    exact mem_range_self _

set_option maxHeartbeats 1600000 in
lemma slideUpperHalf_5d_hiBelt3_active_local
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ j, Continuous (T_new j)) (hT_inj : ∀ j, Function.Injective (T_new j))
    (hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)))
    (hT_lf : LocallyFinite (fun j => Set.range (T_new j)))
    (hT_inact : ∀ b, b ∉ S_active → T_new b = H.hiTube b)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      ∃ hmem : H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active,
        (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hmem⟩).1 = H.hi.botEmb (H.hiTube j q))
    {k : κ} (hk : k ∈ S_active) :
    (slideUpperHalf_5d H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes).hiBelt3 k =
      H.hiBelt3 k := by
  classical
  funext q
  unfold slideUpperHalf_5d
  dsimp only
  rw [dif_pos hk]

end Seam

#print axioms step2_upperSeam_mem_iff_beltRange
#print axioms step2_upperSeam_nonmem_of_belt_eq
#print axioms step2_reparamUpperHalf_range_hiTube_subset
#print axioms step2_shrinkUpperHalf_range_hiTube_subset
#print axioms slideUpperHalf_5d_hiBelt3_active_local

end Poincare4DModern.Outer
