import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_FramedNeckSlidePart2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact locality of the already defined upper-half reparametrization, shrink
and slide operations. This isolates the locality proofs from the Euclidean
neck-geometry construction. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold InnerProductSpace

set_option maxHeartbeats 1200000 in
lemma reparamUpperHalf_5d_H3_eq_local {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (φ : κ → (unitSphere 3 ≃ₜ unitSphere 3)) (k : κ) (hk : φ k = Homeomorph.refl _) :
    (reparamUpperHalf_5d H φ).hi.H3 k = H.hi.H3 k ∧
    ∀ q : ModelH3, (((reparamUpperHalf_5d H φ).hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1 := by
  refine ⟨rfl, fun q => ?_⟩
  change ((H.hi.h3Chart k).symm (reparamModelH3 (H.hi_r₀_pos k) (φ k) q)).1 = ((H.hi.h3Chart k).symm q).1
  have hq : reparamModelH3 (H.hi_r₀_pos k) (φ k) q = q := by
    rw [hk]
    apply (modelH3ToDiskCap (H.hi_r₀_pos k)).injective
    simp only [reparamModelH3, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    apply Prod.ext
    · change coneDisk3Fun (Homeomorph.refl _) (modelH3ToDiskCap (H.hi_r₀_pos k) q).1 = _
      apply Subtype.ext
      unfold coneDisk3Fun
      split_ifs with h
      · exact h.symm
      · change ‖(modelH3ToDiskCap (H.hi_r₀_pos k) q).1.1‖ •
          (‖(modelH3ToDiskCap (H.hi_r₀_pos k) q).1.1‖⁻¹ •
            (modelH3ToDiskCap (H.hi_r₀_pos k) q).1.1) = _
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]
    · rfl
  rw [hq]

set_option maxHeartbeats 1200000 in
lemma shrinkUpperHalf_5d_H3_not_mem_local {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_idx : Set κ) (ρ : κ → ℝ) (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j ≤ 1 / 2)
    {k : κ} (hk : k ∉ S_idx) :
    (shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.H3 k = H.hi.H3 k ∧
    ∀ q : ModelH3, (((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1 := by
  have hΨ_fix : ∀ w ∈ H.hi.H3 k,
      w ∈ (⋃ j : S_idx, embL5UpperHalfOpen H j.1 (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num))ᶜ :=
    fun w hw hmem => by
      rcases mem_iUnion.mp hmem with ⟨j, p, _, hpEq⟩
      exact Set.disjoint_left.mp (embL5UpperHalf_disjoint_H3_ne H (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
        (show j.1 ≠ k from fun h => hk (h ▸ j.2))) ⟨p, hpEq⟩ hw
  have hchart : ∀ q : ModelH3,
      (((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1 := fun q => by
    unfold shrinkUpperHalf_5d pullbackUpperHalf_5d
    dsimp only [Homeomorph.symm_trans_apply, Homeomorph.symm_symm]
    exact blockPasteHomeo_symm_apply_out (hΨ_fix _ ((H.hi.h3Chart k).symm q).2)
  refine ⟨?_, hchart⟩
  ext w; constructor
  · intro hw
    let q := (shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.h3Chart k ⟨w, hw⟩
    have h1 : (((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.h3Chart k).symm q).1 = w :=
      congrArg Subtype.val (((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.h3Chart k).symm_apply_apply ⟨w, hw⟩)
    have h2 : ((H.hi.h3Chart k).symm q).1 = w := (hchart q).symm.trans h1
    simpa only [h2] using ((H.hi.h3Chart k).symm q).2
  · intro hw
    let q := H.hi.h3Chart k ⟨w, hw⟩
    have h1 : ((H.hi.h3Chart k).symm q).1 = w :=
      congrArg Subtype.val ((H.hi.h3Chart k).symm_apply_apply ⟨w, hw⟩)
    have h2 : (((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.h3Chart k).symm q).1 = w :=
      (hchart q).trans h1
    simpa only [h2] using (((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.h3Chart k).symm q).2

set_option maxHeartbeats 2400000 in
lemma shrinkUpperHalf_5d_collarHi_outside_local {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_idx : Set κ) (ρ : κ → ℝ) (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j ≤ 1 / 2)
    (m₁ : M₁) (s : unitInterval)
    (hout : m₁ ∉ (⋃ j ∈ S_idx, U_top H j) ∨ (1 / 2 : ℝ) ≤ s.1) :
    ((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.collarHiHomeo.symm (m₁, s)).1 =
      (H.hi.collarHiHomeo.symm (m₁, s)).1 := by
  have hnotU : (H.hi.collarHiHomeo.symm (m₁, s)).1 ∈
      (⋃ j : S_idx, embL5UpperHalfOpen H j.1 (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num))ᶜ := fun hmem => by
    rcases mem_iUnion.mp hmem with ⟨j, p, ⟨hp1, hp2⟩, hpEq⟩
    by_cases hp : ‖p.1.1‖ ≤ 1 ∧ ‖p.1.2‖ ≤ 1
    · rw [embL5UpperHalf_on_H3 H j.1 (by norm_num) (by norm_num) p hp] at hpEq
      obtain ⟨hB, hs0, hm₁_belt⟩ := H.hi_inter_collar_H3 j.1 m₁ s _ hpEq.symm
      rcases hout with hm_out | hs_ge
      · have htop : m₁ ∈ U_top H j.1 :=
          range_hiBelt3_subset_U_top H j.1 ⟨_, hm₁_belt.symm⟩
        exact hm_out (mem_iUnion₂.mpr ⟨j.1, j.2, htop⟩)
      · have : s.1 = 0 := congrArg Subtype.val hs0
        linarith
    · have hy1 : 1 ≤ ‖p.1.2‖ := by
        rcases p.2.2.2 with hx1 | hy1
        · by_contra hlt
          push Not at hlt
          exact hp ⟨hx1, hlt.le⟩
        · exact hy1
      rw [embL5UpperHalf_on_collar H j.1 (by norm_num) (by norm_num) p hy1] at hpEq
      have hpair := H.hi.collarHiHomeo.symm.injective (Subtype.ext hpEq)
      let q : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2 :=
        (⟨p.1.1, mem_closedBall_zero_iff.mpr p.2.1⟩,
         ⟨‖p.1.2‖⁻¹ • p.1.2, by
           have hn : 0 < ‖p.1.2‖ := by linarith
           change _ ∈ Metric.sphere (0 : Euc 2) 1
           rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
             abs_of_pos hn, inv_mul_cancel₀ hn.ne']⟩)
      have hm_eq : topSliceUpperHalf H j.1 q = m₁ := congrArg Prod.fst hpair
      have hs_eq : (1 / 2 : ℝ) * (‖p.1.2‖ - 1) = s.1 := congrArg (fun q : M₁ × unitInterval => q.2.1) hpair
      rcases hout with hm_out | hs_ge
      · have hqmem : q ∈ {x : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2 | ‖x.1.1‖ < 2} := hp1
        have htop : m₁ ∈ U_top H j.1 := ⟨q, hqmem, hm_eq⟩
        exact hm_out (mem_iUnion₂.mpr ⟨j.1, j.2, htop⟩)
      · linarith
  unfold shrinkUpperHalf_5d pullbackUpperHalf_5d
  dsimp only [Homeomorph.symm_trans_apply, Homeomorph.symm_symm]
  exact blockPasteHomeo_symm_apply_out hnotU

set_option maxHeartbeats 1200000 in
lemma slideUpperHalf_5d_H3_not_mem_local {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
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
    {k : κ} (hk : k ∉ S_active) :
    (slideUpperHalf_5d H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes).hi.H3 k =
      H.hi.H3 k ∧
    ∀ q : ModelH3,
      (((slideUpperHalf_5d H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes).hi.h3Chart k).symm q).1 =
        ((H.hi.h3Chart k).symm q).1 := by
  refine ⟨slideUpperHalf_5d_H3_inactive H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes hk,
    fun q => slideUpperHalf_5d_h3Chart_inactive H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes hk q⟩

set_option maxHeartbeats 1200000 in
lemma slideUpperHalf_5d_collarHi_outside_local {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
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
    {m₁ : M₁} (hm₁ : m₁ ∈ (⋃ j ∈ S_active, U_top H j)ᶜ)
    (hΦ_fix : ∀ t : unitInterval,
      Φ.homeo t ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁⟩ =
        ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁⟩)
    (s : unitInterval) :
    ((slideUpperHalf_5d H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes).hi.collarHiHomeo.symm
      (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1 := by
  have hout : (m₁, s) ∈ slideCollarOutDom H S_active hs₀0 hs₀1 := fun hmem => by
    rcases mem_iUnion₂.mp hmem with ⟨j, hj, hU, _⟩
    exact hm₁ (mem_iUnion₂.mpr ⟨j, hj, hU⟩)
  change (slideCollarHomeo H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj
    (fun j hj q => (hΦ_tubes j hj q).1) Φ (fun j hj q => (hΦ_tubes j hj q).2) (m₁, s)).1 = _
  rw [slideCollarHomeo_apply_out H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj
    (fun j hj q => (hΦ_tubes j hj q).1) Φ (fun j hj q => (hΦ_tubes j hj q).2) hout]
  by_cases hle : s.1 ≤ s₀ / 4
  · rw [slideCollarOutHomeo_apply_le H S_active hs₀0 hs₀1 Φ ⟨(m₁, s), hout⟩ hle hm₁]
    set x₀ : UpperHalfPeeledSlice H S_active :=
      ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁⟩
    have hsym : (Φ.homeo 1).symm x₀ = x₀ := (Φ.homeo 1).injective (by rw [(Φ.homeo 1).apply_symm_apply, hΦ_fix 1])
    rw [hsym]
    change (peelCollarHomeo_upperHalf H S_active hs₀0 hs₀1 (Φ.homeo _ x₀, _)).1 = _
    rw [hΦ_fix _, peelCollarHomeo_upperHalf_apply_collar H S_active hs₀0 hs₀1 hm₁]
    have hsEq : s₀ * (s.1 / s₀) = s.1 := by
      rw [mul_comm, div_mul_cancel₀ _ hs₀0.ne']
    have hpar : (⟨s₀ * (s.1 / s₀), by rw [hsEq]; exact s.2.1, by rw [hsEq]; exact s.2.2⟩ : unitInterval) = s :=
      Subtype.ext hsEq
    rw [hpar]
  · exact slideCollarOutHomeo_apply_gt H S_active hs₀0 hs₀1 Φ ⟨(m₁, s), hout⟩ hle



#print axioms reparamUpperHalf_5d_H3_eq_local
#print axioms shrinkUpperHalf_5d_H3_not_mem_local
#print axioms shrinkUpperHalf_5d_collarHi_outside_local
#print axioms slideUpperHalf_5d_H3_not_mem_local
#print axioms slideUpperHalf_5d_collarHi_outside_local

end Poincare4DModern.Outer
