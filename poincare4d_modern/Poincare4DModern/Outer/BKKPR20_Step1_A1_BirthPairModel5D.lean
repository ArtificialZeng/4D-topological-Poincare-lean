import Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingBirthLift5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2FlowBoxCutoffs5D
import Poincare4DModern.DiffTop.MorseRearrangement5D
import Poincare4DModern.DiffTop.RiemannianGradientFlow

/-!
# W2-A1 — Single `(2, 3)` Birth-and-Shift Local Model in `ℝ⁵`

Constructs `exists_single_23_pair_box_A1`: for every `ε ∈ (0, 1/100]`, a smooth Morse function
`F : Euc 5 → ℝ` and smooth gradient-like vector field `X : Euc 5 → Euc 5` on `ℝ⁵` such that:
- `X(y) = e₂ = (0, 0, 1, 0, 0)` whenever `birthRPerpSq y ≥ (1/32)² ∨ |y₂| ≥ ε`.
- `F(y) = y₂` whenever `birthRPerpSq y ≥ (1/32)² ∨ y₂ ≤ -ε ∨ 7/5 ≤ y₂ ∨ (ε ≤ y₂ ∧ y₃² + y₄² ≤ r_sep²)`
  (the fourth clause gives a horizontal clearance slab above `p₂` where connecting tubes exit freely
  in `(y₀, y₁)` without touching the `p₃`-shift cylinder).
- `F` has EXACTLY TWO critical points `p₂` (Morse index `2`, height `0`) and `p₃` (Morse index `3`,
  height `11/10`), with `fderiv ℝ F y (X y) > 0` everywhere else.
- `p₂` has explicit bottom stable rays entering at `(±r_bot, 0, -ε, 0, 0)` and explicit top
  unstable rays exiting at `(0, 0, +ε, ±r_out, 0)` with `0 < r_out < r_sep < 1/32`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

section BirthPairModelA1

private lemma const_on_Icc_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f 0 t)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : f x = f y := by
  have h0 : ‖f x - f y‖ ≤ 0 * ‖x - y‖ :=
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hf t ht).hasDerivWithinAt) (fun _ _ => by simp) hy hx
  rw [zero_mul] at h0
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

private lemma exists_smoothTransition_deriv_bound_A1 :
    ∃ M : ℝ, 0 < M ∧ ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ M := by
  have hcont : Continuous (fun u : ℝ => |deriv Real.smoothTransition u|) :=
    ((Real.smoothTransition.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl).abs
  obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn (⟨0, by norm_num, by norm_num⟩ :
    (Set.Icc (0 : ℝ) 1).Nonempty) hcont.continuousOn
  refine ⟨|deriv Real.smoothTransition u₀| + 1, by positivity, fun u => ?_⟩
  by_cases hmem : u ∈ Set.Icc (0 : ℝ) 1
  · have hle : |deriv Real.smoothTransition u| ≤ |deriv Real.smoothTransition u₀| := hu₀ hmem
    linarith
  · have hzero : deriv Real.smoothTransition u = 0 := by
      rcases lt_or_ge u 0 with hlt | hge
      · have hev : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds hlt] with v hv
          exact Real.smoothTransition.zero_of_nonpos hv.le
        rw [hev.deriv_eq, deriv_const]
      · have hgt : 1 < u := lt_of_not_ge fun hle => hmem ⟨hge, hle⟩
        have hev : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt] with v hv
          exact Real.smoothTransition.one_of_one_le hv.le
        rw [hev.deriv_eq, deriv_const]
    rw [hzero, abs_zero]
    positivity

private lemma one_add_birthDerivShift_pos_of_lt {s : ℝ} (h : s < -(3 / 4 : ℝ)) :
    0 < 1 + birthDerivShift s := by
  by_contra hle; push Not at hle
  have hne : ∀ u : ℝ, u < -(3 / 4 : ℝ) → 1 + birthDerivShift u ≠ 0 := fun u hu h0 => by
    rcases (one_add_birthDerivShift_eq_zero_iff u).mp h0 with rfl | rfl <;> linarith
  have hcont : Continuous (fun u : ℝ => 1 + birthDerivShift u) :=
    continuous_const.add contDiff_birthDerivShift.continuous
  have hm1 : 1 + birthDerivShift (-1) = 1 := by
    rw [birthDerivShift_zero_of_le_neg_one le_rfl]; norm_num
  rcases le_or_gt (-1 : ℝ) s with hs | hs
  · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hs hcont.continuousOn ⟨hle, by linarith⟩
    exact hne u (lt_of_le_of_lt hu.2 h) hu0
  · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hs.le hcont.continuousOn ⟨hle, by linarith⟩
    exact hne u (by linarith [hu.2]) hu0

private lemma one_add_birthDerivShift_pos_of_gt_A1 {s : ℝ} (h : (3 / 4 : ℝ) < s) :
    0 < 1 + birthDerivShift s := by
  by_contra hle; push Not at hle
  have hne : ∀ u : ℝ, (3 / 4 : ℝ) < u → 1 + birthDerivShift u ≠ 0 := fun u hu h0 => by
    rcases (one_add_birthDerivShift_eq_zero_iff u).mp h0 with rfl | rfl <;> linarith
  have hcont : Continuous (fun u : ℝ => 1 + birthDerivShift u) :=
    continuous_const.add contDiff_birthDerivShift.continuous
  have h2 : 1 + birthDerivShift 2 = 1 := by
    rw [birthDerivShift_zero_of_two_le le_rfl]; norm_num
  rcases le_or_gt s 2 with hs | hs
  · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hs hcont.continuousOn ⟨hle, by linarith⟩
    exact hne u (lt_of_lt_of_le h hu.1) hu0
  · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hs.le hcont.continuousOn ⟨hle, by linarith⟩
    exact hne u (by linarith [hu.1]) hu0

private lemma one_add_birthDerivShift_neg_of_Ioo_A1 {s : ℝ}
    (h1 : -(3 / 4 : ℝ) < s) (h2 : s < 3 / 4) :
    1 + birthDerivShift s < 0 := by
  by_contra hge; push Not at hge
  have hne : ∀ u : ℝ, -(3 / 4 : ℝ) < u → u < 3 / 4 → 1 + birthDerivShift u ≠ 0 := fun u hu1 hu2 h0 => by
    rcases (one_add_birthDerivShift_eq_zero_iff u).mp h0 with rfl | rfl <;> linarith
  have hcont : Continuous (fun u : ℝ => 1 + birthDerivShift u) :=
    continuous_const.add contDiff_birthDerivShift.continuous
  have h0_val : 1 + birthDerivShift 0 = -1 := by
    rw [birthDerivShift, birthBumpIn_one_of_mem_Icc (by norm_num),
      birthBumpOut_zero_of_le_one (by norm_num)]; norm_num
  rcases le_or_gt 0 s with hs | hs
  · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hs hcont.continuousOn ⟨by linarith, hge⟩
    exact hne u (by linarith [hu.1]) (lt_of_le_of_lt hu.2 h2) hu0
  · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hs.le hcont.continuousOn ⟨by linarith, hge⟩
    exact hne u (lt_of_lt_of_le h1 hu.1) (by linarith [hu.2]) hu0

/-! ### Compactified `birthGradVF` and its exact symmetries -/

private def radCutA1 (R : ℝ) (y : Euc5) : ℝ :=
  Real.smoothTransition (((R + 1) ^ 2 - ‖y‖ ^ 2) / ((R + 1) ^ 2 - R ^ 2))

private lemma contDiff_radCutA1 (R : ℝ) : ContDiff ℝ ∞ (radCutA1 R) := by
  have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun y : Euc5 => y i) := fun i =>
    (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff
  have hnsq : ContDiff ℝ ∞ (fun y : Euc5 => ‖y‖ ^ 2) := by
    have heq : (fun y : Euc5 => ‖y‖ ^ 2) = fun y => y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 :=
      funext norm_sq_euc5
    rw [heq]
    exact (((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hnsq).div_const _)

private lemma radCutA1_one {R : ℝ} (hR : 0 < R) {y : Euc5} (hy : ‖y‖ ≤ R) :
    radCutA1 R y = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by nlinarith)]; nlinarith [norm_nonneg y]

private lemma radCutA1_zero {R : ℝ} (hR : 0 < R) {y : Euc5} (hy : R + 1 ≤ ‖y‖) :
    radCutA1 R y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg y]) (by nlinarith)

private def birthCompactVFA1 (ρ δ R : ℝ) (hR : 0 < R) : SmoothCompactVF 5 where
  V := fun y => radCutA1 R y • birthGradVF ρ δ y
  supp := Metric.closedBall (0 : Euc5) (R + 1)
  isCompact_supp := isCompact_closedBall 0 (R + 1)
  contDiff_V := (contDiff_radCutA1 R).smul (contDiff_birthGradVF ρ δ)
  vanish_outside := fun y hy => by
    have hge : R + 1 ≤ ‖y‖ := by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hy; exact hy.le
    rw [radCutA1_zero hR hge, zero_smul]

private def rot34A1 (θ : ℝ) (y : Euc5) : Euc5 :=
  mkEuc5 (y 0) (y 1) (y 2)
    (Real.cos θ * y 3 - Real.sin θ * y 4) (Real.sin θ * y 3 + Real.cos θ * y 4)

private def refl01A1 (y : Euc5) : Euc5 :=
  mkEuc5 (-y 0) (-y 1) (y 2) (y 3) (y 4)

private def refl4A1 (y : Euc5) : Euc5 :=
  mkEuc5 (y 0) (y 1) (y 2) (y 3) (-y 4)

private lemma norm_rot34A1 (θ : ℝ) (y : Euc5) : ‖rot34A1 θ y‖ = ‖y‖ := by
  have hsq : ‖rot34A1 θ y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_euc5, norm_sq_euc5]
    simp only [rot34A1, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
    have hcs := Real.sin_sq_add_cos_sq θ
    nlinarith
  nlinarith [norm_nonneg (rot34A1 θ y), norm_nonneg y]

private lemma norm_refl01A1 (y : Euc5) : ‖refl01A1 y‖ = ‖y‖ := by
  have hsq : ‖refl01A1 y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_euc5, norm_sq_euc5]
    simp only [refl01A1, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]; ring
  nlinarith [norm_nonneg (refl01A1 y), norm_nonneg y]

private lemma norm_refl4A1 (y : Euc5) : ‖refl4A1 y‖ = ‖y‖ := by
  have hsq : ‖refl4A1 y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_euc5, norm_sq_euc5]
    simp only [refl4A1, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]; ring
  nlinarith [norm_nonneg (refl4A1 y), norm_nonneg y]

private lemma birthRPerpSq_rot34A1 (θ : ℝ) (y : Euc5) : birthRPerpSq (rot34A1 θ y) = birthRPerpSq y := by
  simp only [birthRPerpSq, rot34A1, mkEuc5_zero, mkEuc5_one, mkEuc5_three, mkEuc5_four]
  have hcs := Real.sin_sq_add_cos_sq θ; nlinarith

private lemma birthXShift_rot34A1 (θ : ℝ) (y : Euc5) : birthXShift (rot34A1 θ y) = birthXShift y := by
  simp only [birthXShift, rot34A1, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
  have hcs := Real.sin_sq_add_cos_sq θ; nlinarith

private lemma birthGradVF_rot34A1 (ρ δ θ : ℝ) (y : Euc5) :
    birthGradVF ρ δ (rot34A1 θ y) = rot34A1 θ (birthGradVF ρ δ y) := by
  have hcut : birthInnerCut ρ δ (rot34A1 θ y) = birthInnerCut ρ δ y := by
    unfold birthInnerCut; rw [birthRPerpSq_rot34A1]; rfl
  have hinner : birthInnerVF δ (rot34A1 θ y) = rot34A1 θ (birthInnerVF δ y) := by
    unfold birthInnerVF; rw [birthXShift_rot34A1, birthRPerpSq_rot34A1]
    apply euc5_ext <;> simp [rot34A1] <;> ring
  have hgrad : gradLocalBirth23Fun ρ δ (rot34A1 θ y) = rot34A1 θ (gradLocalBirth23Fun ρ δ y) := by
    unfold gradLocalBirth23Fun; rw [birthRPerpSq_rot34A1, birthXShift_rot34A1]
    apply euc5_ext <;> simp [rot34A1] <;> ring
  unfold birthGradVF
  rw [hcut, hinner, hgrad]
  apply euc5_ext <;> simp [rot34A1] <;> ring

private lemma birthGradVF_refl01A1 (ρ δ : ℝ) (y : Euc5) :
    birthGradVF ρ δ (refl01A1 y) = refl01A1 (birthGradVF ρ δ y) := by
  have hrp : birthRPerpSq (refl01A1 y) = birthRPerpSq y := by simp [birthRPerpSq, refl01A1]
  have hxs : birthXShift (refl01A1 y) = birthXShift y := by simp [birthXShift, refl01A1]
  have hcut : birthInnerCut ρ δ (refl01A1 y) = birthInnerCut ρ δ y := by
    unfold birthInnerCut; rw [hrp]; rfl
  have hinner : birthInnerVF δ (refl01A1 y) = refl01A1 (birthInnerVF δ y) := by
    unfold birthInnerVF; rw [hxs, hrp]; apply euc5_ext <;> simp [refl01A1]
  have hgrad : gradLocalBirth23Fun ρ δ (refl01A1 y) = refl01A1 (gradLocalBirth23Fun ρ δ y) := by
    unfold gradLocalBirth23Fun; rw [hrp, hxs]; apply euc5_ext <;> simp [refl01A1]
  unfold birthGradVF; rw [hcut, hinner, hgrad]
  apply euc5_ext <;> simp [refl01A1] <;> ring

private lemma birthGradVF_refl4A1 (ρ δ : ℝ) (y : Euc5) :
    birthGradVF ρ δ (refl4A1 y) = refl4A1 (birthGradVF ρ δ y) := by
  have hrp : birthRPerpSq (refl4A1 y) = birthRPerpSq y := by simp [birthRPerpSq, refl4A1]
  have hxs : birthXShift (refl4A1 y) = birthXShift y := by simp [birthXShift, refl4A1]
  have hcut : birthInnerCut ρ δ (refl4A1 y) = birthInnerCut ρ δ y := by
    unfold birthInnerCut; rw [hrp]; rfl
  have hinner : birthInnerVF δ (refl4A1 y) = refl4A1 (birthInnerVF δ y) := by
    unfold birthInnerVF; rw [hxs, hrp]; apply euc5_ext <;> simp [refl4A1]
  have hgrad : gradLocalBirth23Fun ρ δ (refl4A1 y) = refl4A1 (gradLocalBirth23Fun ρ δ y) := by
    unfold gradLocalBirth23Fun; rw [hrp, hxs]; apply euc5_ext <;> simp [refl4A1]
  unfold birthGradVF; rw [hcut, hinner, hgrad]
  apply euc5_ext <;> (simp [refl4A1]; try ring)

private lemma flow_comm_linear_isometry {V : SmoothCompactVF 5} (L : Euc5 →L[ℝ] Euc5)
    (hV : ∀ z, V.V (L z) = L (V.V z)) (t : ℝ) (y : Euc5) :
    V.flow t (L y) = L (V.flow t y) := by
  have hfun : (fun τ => L (V.flow τ y)) = fun τ => V.flow τ (L y) :=
    V.flow_unique (by simp [V.flow_zero]) fun s => by
      have h1 := L.hasFDerivAt.comp_hasDerivAt s (V.flow_hasDerivAt s y)
      rwa [← hV] at h1
  exact (congrFun hfun t).symm

private lemma birthCompactVFA1_flow_rot34 (ρ δ R : ℝ) (hR : 0 < R) (t θ : ℝ) (y : Euc5) :
    (birthCompactVFA1 ρ δ R hR).flow t (rot34A1 θ y) =
      rot34A1 θ ((birthCompactVFA1 ρ δ R hR).flow t y) := by
  let L : Euc5 →L[ℝ] Euc5 :=
    LinearMap.toContinuousLinearMap
      ({ toFun := rot34A1 θ
         map_add' := fun u v => by apply euc5_ext <;> simp [rot34A1] <;> ring
         map_smul' := fun r v => by apply euc5_ext <;> simp [rot34A1] <;> ring } : Euc5 →ₗ[ℝ] Euc5)
  exact flow_comm_linear_isometry L (fun z => by
    change radCutA1 R (rot34A1 θ z) • birthGradVF ρ δ (rot34A1 θ z) =
      rot34A1 θ (radCutA1 R z • birthGradVF ρ δ z)
    rw [show radCutA1 R (rot34A1 θ z) = radCutA1 R z by simp [radCutA1, norm_rot34A1],
      birthGradVF_rot34A1]
    apply euc5_ext <;> simp [rot34A1] <;> ring) t y

private lemma birthCompactVFA1_flow_refl01 (ρ δ R : ℝ) (hR : 0 < R) (t : ℝ) (y : Euc5) :
    (birthCompactVFA1 ρ δ R hR).flow t (refl01A1 y) =
      refl01A1 ((birthCompactVFA1 ρ δ R hR).flow t y) := by
  let L : Euc5 →L[ℝ] Euc5 :=
    LinearMap.toContinuousLinearMap
      ({ toFun := refl01A1
         map_add' := fun u v => by apply euc5_ext <;> simp [refl01A1] <;> ring
         map_smul' := fun r v => by apply euc5_ext <;> simp [refl01A1] } : Euc5 →ₗ[ℝ] Euc5)
  exact flow_comm_linear_isometry L (fun z => by
    change radCutA1 R (refl01A1 z) • birthGradVF ρ δ (refl01A1 z) =
      refl01A1 (radCutA1 R z • birthGradVF ρ δ z)
    rw [show radCutA1 R (refl01A1 z) = radCutA1 R z by simp [radCutA1, norm_refl01A1],
      birthGradVF_refl01A1]
    apply euc5_ext <;> simp [refl01A1]) t y

private lemma birthCompactVFA1_flow_refl4 (ρ δ R : ℝ) (hR : 0 < R) (t : ℝ) (y : Euc5) :
    (birthCompactVFA1 ρ δ R hR).flow t (refl4A1 y) =
      refl4A1 ((birthCompactVFA1 ρ δ R hR).flow t y) := by
  let L : Euc5 →L[ℝ] Euc5 :=
    LinearMap.toContinuousLinearMap
      ({ toFun := refl4A1
         map_add' := fun u v => by apply euc5_ext <;> (simp [refl4A1]; try ring)
         map_smul' := fun r v => by apply euc5_ext <;> simp [refl4A1] } : Euc5 →ₗ[ℝ] Euc5)
  exact flow_comm_linear_isometry L (fun z => by
    change radCutA1 R (refl4A1 z) • birthGradVF ρ δ (refl4A1 z) =
      refl4A1 (radCutA1 R z • birthGradVF ρ δ z)
    rw [show radCutA1 R (refl4A1 z) = radCutA1 R z by simp [radCutA1, norm_refl4A1],
      birthGradVF_refl4A1]
    apply euc5_ext <;> simp [refl4A1]) t y

private lemma birthCompactVFA1_flow_refl34 (ρ δ R : ℝ) (hR : 0 < R) (t : ℝ) (y : Euc5) :
    (birthCompactVFA1 ρ δ R hR).flow t (refl34 y) =
      refl34 ((birthCompactVFA1 ρ δ R hR).flow t y) := by
  let L : Euc5 →L[ℝ] Euc5 :=
    LinearMap.toContinuousLinearMap
      ({ toFun := refl34
         map_add' := fun u v => by apply euc5_ext <;> simp [refl34] <;> ring
         map_smul' := fun r v => by apply euc5_ext <;> simp [refl34] } : Euc5 →ₗ[ℝ] Euc5)
  exact flow_comm_linear_isometry L (fun z => by
    change radCutA1 R (refl34 z) • birthGradVF ρ δ (refl34 z) =
      refl34 (radCutA1 R z • birthGradVF ρ δ z)
    rw [show radCutA1 R (refl34 z) = radCutA1 R z by simp [radCutA1, norm_refl34],
      birthGradVF_refl34]
    apply euc5_ext <;> simp [refl34]) t y

/-- Uniqueness of solutions of `V.V` on a closed interval `[a, b]` containing `0` via `V.flow`. -/
private lemma smoothCompactVF_flow_eq_on_Icc (V : SmoothCompactVF 5) {z : Euc5} {γ : ℝ → Euc5}
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (h0 : γ 0 = z)
    (hγ : ∀ t ∈ Set.Icc a b, HasDerivAt γ (V.V (γ t)) t) :
    ∀ t ∈ Set.Icc a b, V.flow t z = γ t := by
  -- `g(t) := V.flow (-t) (γ t)` has derivative `0` on `[a, b]`!
  have hdiff : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => V.flow (-s) (γ s)) 0 t := by
    intro t ht
    -- Use `h(s) := V.flow (-t) (γ s)` vs joint derivative, or easier: global Lipschitz Gronwall!
    -- Wait: `g(s) = V.flow (-s) (γ s)`: compute derivative via `contDiff_flow_joint`!
    -- Even simpler: `V.flow` is globally Lipschitz, and `g'(t) = 0` directly from `flow_add`:
    -- Fix `t ∈ Icc a b`; near `s = t`, `V.flow (-s) (γ s) = V.flow (-t) (V.flow (t - s) (γ s))`!
    -- Derivative of `s ↦ V.flow (t - s) (γ s)` at `s = t`:
    -- By chain rule for `Φ : ℝ × Euc5 → Euc5` at `(0, γ t)`:
    -- `D₁Φ(0, x) = V.V x` and `D₂Φ(0, x) = id` (since `Φ(0, x) = x`)!
    -- So `d/ds|_{s=t} Φ(t - s, γ s) = (-1) • V.V (γ t) + id (γ' t) = -V.V (γ t) + V.V (γ t) = 0`!
    let Φ : ℝ × Euc5 → Euc5 := fun p => V.flow p.1 p.2
    have hΦ_diff : DifferentiableAt ℝ Φ (0, γ t) :=
      (V.contDiff_flow_joint.differentiable (by simp)) (0, γ t)
    have hfst : HasDerivAt (fun u : ℝ => Φ (u, γ t)) (V.V (γ t)) 0 := by
      simpa [Φ, V.flow_zero] using V.flow_hasDerivAt 0 (γ t)
    have hsnd : HasFDerivAt (fun x : Euc5 => Φ (0, x)) (ContinuousLinearMap.id ℝ Euc5) (γ t) := by
      have heq : (fun x : Euc5 => Φ (0, x)) = id := funext V.flow_zero
      rw [heq]; exact hasFDerivAt_id (γ t)
    have hL1 : fderiv ℝ Φ (0, γ t) (1, 0) = V.V (γ t) := by
      have h1 := hΦ_diff.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (γ t)))
      have h2 := hfst.unique h1
      simpa using h2.symm
    have hL2 : ∀ v : Euc5, fderiv ℝ Φ (0, γ t) (0, v) = v := fun v => by
      have h1 := hΦ_diff.hasFDerivAt.comp (γ t)
        ((hasFDerivAt_const (0 : ℝ) (γ t)).prodMk (hasFDerivAt_id (γ t)))
      have h2 := hsnd.unique h1
      have h3 := congrArg (fun L => L v) h2
      simpa using h3.symm
    have hpair : HasDerivAt (fun s : ℝ => (t - s, γ s)) (-1, V.V (γ t)) t :=
      ((hasDerivAt_id t).const_sub t).prodMk (hγ t ht)
    have hmid : HasDerivAt (fun s : ℝ => Φ (t - s, γ s)) 0 t := by
      have hΦ_t : HasFDerivAt Φ (fderiv ℝ Φ (0, γ t)) (t - t, γ t) := by
        rw [sub_self]; exact hΦ_diff.hasFDerivAt
      have hcomp := hΦ_t.comp_hasDerivAt t hpair
      have hval : fderiv ℝ Φ (0, γ t) (-1, V.V (γ t)) = 0 := by
        have hsplit : (-1, V.V (γ t)) = (-1 : ℝ) • ((1 : ℝ), (0 : Euc5)) + ((0 : ℝ), V.V (γ t)) := by
          ext <;> simp
        rw [hsplit, map_add, map_smul, hL1, hL2]
        simp
      rw [hval] at hcomp
      exact hcomp
    have houter : HasFDerivAt (V.flow (-t)) (fderiv ℝ (V.flow (-t)) (γ t)) (γ t) :=
      ((V.contDiff_flow (-t)).differentiable (by simp) (γ t)).hasFDerivAt
    have houter' : HasFDerivAt (V.flow (-t)) (fderiv ℝ (V.flow (-t)) (γ t)) (Φ (t - t, γ t)) := by
      simpa [Φ, sub_self, V.flow_zero] using houter
    have hcomp2 : HasDerivAt (fun s => V.flow (-t) (Φ (t - s, γ s)))
        (fderiv ℝ (V.flow (-t)) (γ t) 0) t := houter'.comp_hasDerivAt t hmid
    have heq_fn : (fun s => V.flow (-t) (Φ (t - s, γ s))) = fun s => V.flow (-s) (γ s) := by
      funext s; dsimp [Φ]; rw [V.flow_add]; congr 1; ring
    rw [heq_fn, map_zero] at hcomp2
    exact hcomp2
  have hconst : ∀ t ∈ Set.Icc a b, V.flow (-t) (γ t) = z := by
    intro t ht
    have hEq := const_on_Icc_of_hasDerivAt_zero hdiff ht ⟨ha, hb⟩
    simpa [V.flow_zero, h0] using hEq
  intro t ht
  have h1 := congrArg (V.flow t) (hconst t ht)
  simpa [V.flow_add] using h1.symm

/-- If `z + t • e₂` stays in the unmodified vertical region and inside `‖·‖ ≤ R` on `[a, b]`,
then `birthCompactVFA1.flow t z = z + t • e₂` on `[a, b]`. -/
private lemma birthCompactVFA1_flow_vertical {ρ δ R : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hR : 0 < R)
    {z : Euc5} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hout : ∀ t ∈ Set.Icc a b,
      (ρ ^ 2 ≤ birthRPerpSq (z + t • mkEuc5 0 0 1 0 0) ∨
        ρ ^ 2 + 2 * δ ≤ |(z + t • mkEuc5 0 0 1 0 0) 2|) ∧
      ‖z + t • mkEuc5 0 0 1 0 0‖ ≤ R) :
    ∀ t ∈ Set.Icc a b, (birthCompactVFA1 ρ δ R hR).flow t z = z + t • mkEuc5 0 0 1 0 0 := by
  let W := birthCompactVFA1 ρ δ R hR
  refine smoothCompactVF_flow_eq_on_Icc W ha hb (by simp) fun t ht => ?_
  have h1 : HasDerivAt (fun s : ℝ => z + s • mkEuc5 0 0 1 0 0) (mkEuc5 0 0 1 0 0) t := by
    simpa using ((hasDerivAt_id t).smul_const (mkEuc5 0 0 1 0 0)).const_add z
  have hW : W.V (z + t • mkEuc5 0 0 1 0 0) = mkEuc5 0 0 1 0 0 := by
    change radCutA1 R _ • birthGradVF ρ δ _ = mkEuc5 0 0 1 0 0
    rw [radCutA1_one hR (hout t ht).2, one_smul, birthGradVF_eq_e2_of_out hρ hδ (hout t ht).1]
  rwa [hW]

private lemma norm_le_of_rp_and_y2 {y : Euc5} {r h : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h)
    (hrp : birthRPerpSq y ≤ r ^ 2) (hy2 : |y 2| ≤ h) :
    ‖y‖ ≤ r + h := by
  have hsq : ‖y‖ ^ 2 = birthRPerpSq y + y 2 ^ 2 := by
    rw [norm_sq_euc5]; unfold birthRPerpSq; ring
  have hy2sq : y 2 ^ 2 ≤ h ^ 2 := by have := abs_le.mp hy2; nlinarith
  have hle : ‖y‖ ^ 2 ≤ (r + h) ^ 2 := by nlinarith
  nlinarith [norm_nonneg y]

private lemma birthRPerpSq_lt_of_flow {ρ δ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1 / 4) (hδ : 0 < δ)
    {y : Euc5} (hy_rp : birthRPerpSq y < ρ ^ 2) {T : ℝ} (_hT : 0 ≤ T)
    (hy2_bd : ∀ s ∈ Set.Icc 0 T, |((birthCompactVFA1 ρ δ 4 (by norm_num)).flow s y) 2| ≤ 2) :
    ∀ s ∈ Set.Icc 0 T, birthRPerpSq ((birthCompactVFA1 ρ δ 4 (by norm_num)).flow s y) < ρ ^ 2 := by
  let W := birthCompactVFA1 ρ δ 4 (by norm_num)
  intro s hs
  by_contra hge
  push Not at hge
  have hcont_rp : Continuous (fun τ : ℝ => birthRPerpSq (W.flow τ y)) := by
    have hfl : Continuous (fun τ : ℝ => W.flow τ y) :=
      W.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const)
    have hc : ∀ i : Fin 5, Continuous (fun τ : ℝ => W.flow τ y i) := fun i =>
      (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous.comp hfl
    exact ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)
  let Hit : Set ℝ := {τ : ℝ | τ ∈ Set.Icc 0 s ∧ ρ ^ 2 ≤ birthRPerpSq (W.flow τ y)}
  have hHit_ne : Hit.Nonempty := ⟨s, ⟨hs.1, le_rfl⟩, hge⟩
  have hHit_cl : IsClosed Hit := isClosed_Icc.inter (isClosed_Ici.preimage hcont_rp)
  let s_first : ℝ := sInf Hit
  have hs_first_mem : s_first ∈ Hit := hHit_cl.csInf_mem hHit_ne ⟨0, fun _ h => h.1.1⟩
  have hs_first_pos : 0 < s_first := lt_of_le_of_ne hs_first_mem.1.1 (by
    intro h0; have := hs_first_mem.2; rw [← h0, W.flow_zero] at this; linarith)
  have hlt_before : ∀ τ, 0 ≤ τ → τ < s_first → birthRPerpSq (W.flow τ y) < ρ ^ 2 := fun τ hτ0 hτlt => by
    by_contra hnot; push Not at hnot
    exact not_le_of_gt hτlt (csInf_le ⟨0, fun _ h => h.1.1⟩ ⟨⟨hτ0, hτlt.le.trans hs_first_mem.1.2⟩, hnot⟩)
  have hsf_eq : birthRPerpSq (W.flow s_first y) = ρ ^ 2 := by
    apply le_antisymm _ hs_first_mem.2
    have hseq : Tendsto (fun n : ℕ => s_first - s_first / ((n : ℝ) + 2)) atTop (𝓝 s_first) := by
      have h1 : Tendsto (fun n : ℕ => s_first / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h1
    have hlim := hcont_rp.continuousAt.tendsto.comp hseq
    refine le_of_tendsto hlim (Filter.Eventually.of_forall fun n => ?_)
    have hpos : (0 : ℝ) < s_first / ((n : ℝ) + 2) := by positivity
    have hlt1 : s_first / ((n : ℝ) + 2) < s_first := by
      rw [div_lt_iff₀ (by positivity)]
      have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    exact (hlt_before _ (by linarith) (by linarith)).le
  let ε : ℝ := min (s_first / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hs_first_pos) (by norm_num)
  have hε_le_sf : ε ≤ s_first / 2 := min_le_left _ _
  have hε_le_half : ε ≤ 1 / 2 := min_le_right _ _
  let zf := W.flow s_first y
  have hzf_y2 : |zf 2| ≤ 2 := hy2_bd s_first ⟨hs_first_mem.1.1, hs_first_mem.1.2.trans hs.2⟩
  have hvert := birthCompactVFA1_flow_vertical hρ hδ (by norm_num : (0 : ℝ) < 4)
    (z := zf) (a := -ε) (b := 0) (by linarith) le_rfl (fun τ hτ => by
      have hrp_eq : birthRPerpSq (zf + τ • mkEuc5 0 0 1 0 0) = ρ ^ 2 := by
        have hEq : birthRPerpSq (zf + τ • mkEuc5 0 0 1 0 0) = birthRPerpSq zf := by
          simp [birthRPerpSq]
        rw [hEq, hsf_eq]
      have hy2_le : |(zf + τ • mkEuc5 0 0 1 0 0) 2| ≤ 3 := by
        have : (zf + τ • mkEuc5 0 0 1 0 0) 2 = zf 2 + τ := by simp
        rw [this]; rw [abs_le] at hzf_y2 ⊢
        constructor <;> linarith [hτ.1, hτ.2]
      refine ⟨Or.inl hrp_eq.ge, ?_⟩
      exact (norm_le_of_rp_and_y2 hρ.le (by norm_num) hrp_eq.le hy2_le).trans (by linarith))
    (-ε) ⟨le_rfl, by linarith⟩
  have hback : W.flow (s_first - ε) y = zf + (-ε) • mkEuc5 0 0 1 0 0 := by
    have h1 : W.flow (-ε) zf = W.flow (s_first - ε) y := by
      dsimp only [zf]; rw [W.flow_add]; congr 1; ring
    rw [← h1, hvert]
  have hrp_back : birthRPerpSq (W.flow (s_first - ε) y) = ρ ^ 2 := by
    rw [hback]; have hEq : birthRPerpSq (zf + (-ε) • mkEuc5 0 0 1 0 0) = birthRPerpSq zf := by
      simp [birthRPerpSq]
    rw [hEq, hsf_eq]
  have hlt := hlt_before (s_first - ε) (by linarith) (by linarith)
  linarith

private lemma abs_localBirth23Fun_sub_proj2_le_A1 {ρ δ : ℝ} (hδ : 0 < δ) (y : Euc5) :
    |localBirth23Fun ρ δ y - y 2| ≤ 4 * δ := by
  unfold localBirth23Fun
  rw [show y 2 + birthRadBump ρ (birthRPerpSq y) * (δ * birthDelta (birthXShift y / δ)) - y 2 =
    birthRadBump ρ (birthRPerpSq y) * (δ * birthDelta (birthXShift y / δ)) by ring,
    abs_mul, abs_mul, abs_of_pos hδ]
  have hb_nn : 0 ≤ birthRadBump ρ (birthRPerpSq y) := Real.smoothTransition.nonneg _
  have hb_le : birthRadBump ρ (birthRPerpSq y) ≤ 1 := Real.smoothTransition.le_one _
  rw [abs_of_nonneg hb_nn]
  calc birthRadBump ρ (birthRPerpSq y) * (δ * |birthDelta (birthXShift y / δ)|)
      ≤ 1 * (δ * 4) := mul_le_mul hb_le (mul_le_mul_of_nonneg_left (abs_birthDelta_le_four _) hδ.le)
        (by positivity) zero_le_one
    _ = 4 * δ := by ring

private lemma hasDerivAt_localBirth23Fun_flow {ρ δ : ℝ} (y : Euc5) (t : ℝ) :
    HasDerivAt (fun s => localBirth23Fun ρ δ ((birthCompactVFA1 ρ δ 4 (by norm_num)).flow s y))
      (fderiv ℝ (localBirth23Fun ρ δ) ((birthCompactVFA1 ρ δ 4 (by norm_num)).flow t y)
        ((birthCompactVFA1 ρ δ 4 (by norm_num)).V ((birthCompactVFA1 ρ δ 4 (by norm_num)).flow t y))) t := by
  let γ : ℝ → Euc5 := fun s => (birthCompactVFA1 ρ δ 4 (by norm_num)).flow s y
  have hf : HasFDerivAt (localBirth23Fun ρ δ) (fderiv ℝ (localBirth23Fun ρ δ) (γ t)) (γ t) :=
    ((contDiff_localBirth23Fun ρ δ).differentiable (by simp) (γ t)).hasFDerivAt
  have hγ : HasDerivAt γ ((birthCompactVFA1 ρ δ 4 (by norm_num)).V (γ t)) t :=
    (birthCompactVFA1 ρ δ 4 (by norm_num)).flow_hasDerivAt t y
  exact hf.comp_hasDerivAt t hγ

private lemma fderiv_localBirth23Fun_W_nonneg {ρ δ M : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hM : ∀ u, |deriv Real.smoothTransition u| ≤ M) (hsmall : 8 * M * δ < ρ ^ 2) (z : Euc5) :
    0 ≤ fderiv ℝ (localBirth23Fun ρ δ) z ((birthCompactVFA1 ρ δ 4 (by norm_num)).V z) := by
  change 0 ≤ fderiv ℝ (localBirth23Fun ρ δ) z (radCutA1 4 z • birthGradVF ρ δ z)
  rw [map_smul, smul_eq_mul]
  exact mul_nonneg (Real.smoothTransition.nonneg _)
    (fderiv_localBirth23Fun_birthGradVF_nonneg_and_pos_iff hρ hδ hM hsmall z).1

private lemma monotone_localBirth23Fun_flow {ρ δ M : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hM : ∀ u, |deriv Real.smoothTransition u| ≤ M) (hsmall : 8 * M * δ < ρ ^ 2) (y : Euc5) :
    Monotone (fun t => localBirth23Fun ρ δ ((birthCompactVFA1 ρ δ 4 (by norm_num)).flow t y)) := by
  refine monotone_of_deriv_nonneg ?_ ?_
  · intro t; exact (hasDerivAt_localBirth23Fun_flow y t).differentiableAt
  · intro t
    rw [(hasDerivAt_localBirth23Fun_flow y t).deriv]
    exact fderiv_localBirth23Fun_W_nonneg hρ hδ hM hsmall _

private lemma birthInnerVF_coord_derivs {ρ δ : ℝ} (hρ : 0 < ρ) (_hδ : 0 < δ)
    {y : Euc5} {t : ℝ}
    (hrp : birthRPerpSq ((birthCompactVFA1 ρ δ 4 (by norm_num)).flow t y) ≤ ρ ^ 2 / 4)
    (hy2 : |((birthCompactVFA1 ρ δ 4 (by norm_num)).flow t y) 2| ≤ ρ ^ 2 / 2 + 2 * δ)
    (hnorm : ‖(birthCompactVFA1 ρ δ 4 (by norm_num)).flow t y‖ ≤ 4) :
    let W := birthCompactVFA1 ρ δ 4 (by norm_num)
    let γ := fun s => W.flow s y
    HasDerivAt (fun s => γ s 0) (-2 * γ t 0) t ∧
    HasDerivAt (fun s => γ s 1) (-2 * γ t 1) t ∧
    HasDerivAt (fun s => γ s 3) (2 * γ t 3) t ∧
    HasDerivAt (fun s => γ s 4) (2 * γ t 4) t ∧
    HasDerivAt (fun s => birthXShift (γ s)) (1 + birthDerivShift (birthXShift (γ t) / δ)) t := by
  intro W γ
  have hW_eq : W.V (γ t) = birthInnerVF δ (γ t) := by
    change radCutA1 4 (γ t) • birthGradVF ρ δ (γ t) = birthInnerVF δ (γ t)
    rw [radCutA1_one (by norm_num) hnorm, one_smul, birthGradVF,
      birthInnerCut_one_of_mem hρ hrp hy2, one_smul, sub_self, zero_smul, add_zero]
  have hd := W.flow_hasDerivAt t y
  rw [hW_eq] at hd
  have hcoord : ∀ i : Fin 5, HasDerivAt (fun s => γ s i) (birthInnerVF δ (γ t) i) t := fun i =>
    (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have hd0 : HasDerivAt (fun s => γ s 0) (-2 * γ t 0) t := by simpa [birthInnerVF] using hcoord 0
  have hd1 : HasDerivAt (fun s => γ s 1) (-2 * γ t 1) t := by simpa [birthInnerVF] using hcoord 1
  have hd2 : HasDerivAt (fun s => γ s 2)
      (1 + birthDerivShift (birthXShift (γ t) / δ) + 4 * birthRPerpSq (γ t)) t := by
    simpa [birthInnerVF] using hcoord 2
  have hd3 : HasDerivAt (fun s => γ s 3) (2 * γ t 3) t := by simpa [birthInnerVF] using hcoord 3
  have hd4 : HasDerivAt (fun s => γ s 4) (2 * γ t 4) t := by simpa [birthInnerVF] using hcoord 4
  have hdw : HasDerivAt (fun s => birthXShift (γ s))
      (1 + birthDerivShift (birthXShift (γ t) / δ)) t := by
    have hsq0 := hd0.pow 2
    have hsq1 := hd1.pow 2
    have hsq3 := hd3.pow 2
    have hsq4 := hd4.pow 2
    have hsum := (hd2.add (hsq0.add hsq1)).sub (hsq3.add hsq4)
    have hval :
        1 + birthDerivShift (birthXShift (γ t) / δ) + 4 * birthRPerpSq (γ t) +
          ((2 : ℕ) * γ t 0 ^ (2 - 1) * (-2 * γ t 0) + (2 : ℕ) * γ t 1 ^ (2 - 1) * (-2 * γ t 1)) -
          ((2 : ℕ) * γ t 3 ^ (2 - 1) * (2 * γ t 3) + (2 : ℕ) * γ t 4 ^ (2 - 1) * (2 * γ t 4)) =
        1 + birthDerivShift (birthXShift (γ t) / δ) := by
      unfold birthRPerpSq; norm_num; ring
    rw [hval] at hsum
    exact hsum
  exact ⟨hd0, hd1, hd3, hd4, hdw⟩

/-- On any interval `[a, b]` containing `0` where `γ = W.flow · y` satisfies `birthInnerCut = 1`
and `‖·‖ ≤ 4`, the four transverse coordinates are exact exponentials `y 0 * e^{-2t}, ...`. -/
private lemma birthInnerVF_exp_coords_on_Icc {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {y : Euc5} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hin : ∀ t ∈ Set.Icc a b,
      birthRPerpSq ((birthCompactVFA1 ρ δ 4 (by norm_num)).flow t y) ≤ ρ ^ 2 / 4 ∧
      |((birthCompactVFA1 ρ δ 4 (by norm_num)).flow t y) 2| ≤ ρ ^ 2 / 2 + 2 * δ ∧
      ‖(birthCompactVFA1 ρ δ 4 (by norm_num)).flow t y‖ ≤ 4) :
    let W := birthCompactVFA1 ρ δ 4 (by norm_num)
    ∀ t ∈ Set.Icc a b,
      W.flow t y 0 = y 0 * Real.exp (-2 * t) ∧
      W.flow t y 1 = y 1 * Real.exp (-2 * t) ∧
      W.flow t y 3 = y 3 * Real.exp (2 * t) ∧
      W.flow t y 4 = y 4 * Real.exp (2 * t) := by
  intro W
  have hconst_exp : ∀ (f : ℝ → ℝ) (c : ℝ),
      (∀ t ∈ Set.Icc a b, HasDerivAt f (c * f t) t) →
      ∀ t ∈ Set.Icc a b, f t = f 0 * Real.exp (c * t) := by
    intro f c hf t ht
    have hd : ∀ s ∈ Set.Icc a b, HasDerivAt (fun u => f u * Real.exp (-c * u)) 0 s := fun s hs => by
      have hexp : HasDerivAt (fun u => Real.exp (-c * u)) (Real.exp (-c * s) * (-c)) s := by
        have h1 := (Real.hasDerivAt_exp (-c * s)).comp s ((hasDerivAt_id' s).const_mul (-c))
        simpa [Function.comp_def] using h1
      have hmul := (hf s hs).mul hexp
      have hval : c * f s * Real.exp (-c * s) + f s * (Real.exp (-c * s) * -c) = 0 := by ring
      rwa [hval] at hmul
    have hEq := const_on_Icc_of_hasDerivAt_zero hd ht ⟨ha, hb⟩
    have hmul := congrArg (· * Real.exp (c * t)) hEq
    simp only [mul_zero, Real.exp_zero, mul_one] at hmul
    rw [mul_assoc, ← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero, mul_one] at hmul
    exact hmul
  intro t ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [W.flow_zero] using hconst_exp (fun s => W.flow s y 0) (-2)
      (fun s hs => (birthInnerVF_coord_derivs hρ hδ (hin s hs).1 (hin s hs).2.1 (hin s hs).2.2).1) t ht
  · simpa [W.flow_zero] using hconst_exp (fun s => W.flow s y 1) (-2)
      (fun s hs => (birthInnerVF_coord_derivs hρ hδ (hin s hs).1 (hin s hs).2.1 (hin s hs).2.2).2.1) t ht
  · simpa [W.flow_zero] using hconst_exp (fun s => W.flow s y 3) 2
      (fun s hs => (birthInnerVF_coord_derivs hρ hδ (hin s hs).1 (hin s hs).2.1 (hin s hs).2.2).2.2.1) t ht
  · simpa [W.flow_zero] using hconst_exp (fun s => W.flow s y 4) 2
      (fun s hs => (birthInnerVF_coord_derivs hρ hδ (hin s hs).1 (hin s hs).2.1 (hin s hs).2.2).2.2.2.1) t ht

/-- Exact reparametrization identity: if `V_norm` is positive-collinear with `W` on open `V_reg`
and normalizes `F1` to unit derivative `1` on `V_reg`, then along any `W.flow`-segment staying
in `V_reg` on `[a, b]` (`0 ∈ [a, b]`), `W.flow t y = V_norm.flow (F1 (W.flow t y) - F1 y) y`. -/
private lemma flow_eq_vnorm_on_Vreg {W V_norm : SmoothCompactVF 5} {F1 : Euc5 → ℝ}
    (hF1 : ContDiff ℝ ∞ F1) {V_reg : Set Euc5} (hV_open : IsOpen V_reg)
    (hcol : ∀ z ∈ V_reg, ∃ c : ℝ, 0 < c ∧ V_norm.V z = c • W.V z)
    (hunit : ∀ z ∈ V_reg, fderiv ℝ F1 z (V_norm.V z) = 1)
    {y : Euc5} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hin : ∀ t ∈ Set.Icc a b, W.flow t y ∈ V_reg) :
    ∀ t ∈ Set.Icc a b, W.flow t y = V_norm.flow (F1 (W.flow t y) - F1 y) y := by
  let ψ : Euc5 → Euc5 := fun z => V_norm.flow (F1 y - F1 z) z
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    V_norm.contDiff_flow_joint.comp ((contDiff_const.sub hF1).prodMk contDiff_id)
  have hψ_inv : ∀ z ∈ V_reg, fderiv ℝ ψ z (W.V z) = 0 := by
    intro z hz
    have hcont : Continuous (fun s : ℝ => V_norm.flow s z) :=
      V_norm.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hV_open.preimage hcont) 0 (by simpa [V_norm.flow_zero] using hz)
    have hF_lin : Set.EqOn (fun s => F1 (V_norm.flow s z)) (fun s => F1 z + s) (Metric.ball 0 ε) := by
      refine Metric.isOpen_ball.eqOn_of_deriv_eq isPreconnected_ball ?_ ?_ ?_ (Metric.mem_ball_self hε)
        (by simp [V_norm.flow_zero])
      · intro s _
        exact ((hF1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
          (V_norm.flow_hasDerivAt s z)).differentiableAt.differentiableWithinAt
      · exact ((differentiable_const _).add differentiable_id).differentiableOn
      · intro s hs
        have hd : HasDerivAt (fun τ => F1 (V_norm.flow τ z))
            (fderiv ℝ F1 (V_norm.flow s z) (V_norm.V (V_norm.flow s z))) s :=
          (hF1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (V_norm.flow_hasDerivAt s z)
        have hlin : HasDerivAt (fun τ => F1 z + τ) 1 s := by simpa using (hasDerivAt_id' s).const_add (F1 z)
        rw [hd.deriv, hunit _ (hball hs), hlin.deriv]
    have hψ_ev : (fun s : ℝ => ψ (V_norm.flow s z)) =ᶠ[𝓝 (0 : ℝ)] fun _ => ψ z := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs
      dsimp only [ψ]
      have hFs : F1 (V_norm.flow s z) = F1 z + s := hF_lin hs
      rw [hFs, V_norm.flow_add]
      congr 1; ring
    let γ_v : ℝ → Euc5 := fun τ => V_norm.flow τ z
    have hv0 : HasDerivAt γ_v (V_norm.V z) (0 : ℝ) := by
      simpa [γ_v, V_norm.flow_zero] using V_norm.flow_hasDerivAt 0 z
    have hd_ψ : HasDerivAt (fun τ : ℝ => ψ (V_norm.flow τ z)) (fderiv ℝ ψ z (V_norm.V z)) (0 : ℝ) := by
      have h1 := (hψ_cd.differentiable (by simp) z).hasFDerivAt
      have h1' : HasFDerivAt ψ (fderiv ℝ ψ z) (γ_v 0) := by simpa [γ_v, V_norm.flow_zero] using h1
      exact h1'.comp_hasDerivAt (0 : ℝ) hv0
    have hzero_Vnorm : fderiv ℝ ψ z (V_norm.V z) = 0 := by
      rw [← hd_ψ.deriv, hψ_ev.deriv_eq, deriv_const]
    obtain ⟨c, hc, hVc⟩ := hcol z hz
    rw [hVc, map_smul] at hzero_Vnorm
    exact (smul_eq_zero.mp hzero_Vnorm).resolve_left hc.ne'
  have hd_h : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => ψ (W.flow s y)) 0 t := fun t ht => by
    have h1 := (hψ_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (W.flow_hasDerivAt t y)
    rwa [hψ_inv _ (hin t ht)] at h1
  intro t ht
  have hEq := const_on_Icc_of_hasDerivAt_zero hd_h ht ⟨ha, hb⟩
  have h0 : ψ (W.flow 0 y) = y := by simp [ψ, W.flow_zero, V_norm.flow_zero]
  rw [h0] at hEq
  have h2 := congrArg (V_norm.flow (F1 (W.flow t y) - F1 y)) hEq
  dsimp only [ψ] at h2
  rw [V_norm.flow_add, show F1 (W.flow t y) - F1 y + (F1 y - F1 (W.flow t y)) = 0 by ring,
    V_norm.flow_zero] at h2
  exact h2

/-- If a `SmoothCompactVF 5` has zero transverse components `(0, 1, 3, 4)` whenever
`birthRPerpSq z ≥ ρ²`, then any flow starting at `birthRPerpSq y > 2 ρ²` keeps `birthRPerpSq`
constant for ALL time `t : ℝ`. -/
private lemma rp_const_of_ge_rho_sq (V : SmoothCompactVF 5) {ρ : ℝ} (hρ : 0 < ρ)
    (hV : ∀ z : Euc5, ρ ^ 2 ≤ birthRPerpSq z →
      V.V z 0 = 0 ∧ V.V z 1 = 0 ∧ V.V z 3 = 0 ∧ V.V z 4 = 0)
    {y : Euc5} (hy : 2 * ρ ^ 2 < birthRPerpSq y) (t : ℝ) :
    birthRPerpSq (V.flow t y) = birthRPerpSq y := by
  have hcont_rp : Continuous (fun τ : ℝ => birthRPerpSq (V.flow τ y)) := by
    have hfl : Continuous (fun τ : ℝ => V.flow τ y) :=
      V.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const)
    have hc : ∀ i : Fin 5, Continuous (fun τ : ℝ => V.flow τ y i) := fun i =>
      (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous.comp hfl
    exact ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)
  have hderiv_zero_at : ∀ τ : ℝ, ρ ^ 2 ≤ birthRPerpSq (V.flow τ y) →
      HasDerivAt (fun v => birthRPerpSq (V.flow v y)) 0 τ := fun τ hτ => by
    have hv := hV (V.flow τ y) hτ
    have hd := V.flow_hasDerivAt τ y
    have hc : ∀ i : Fin 5, HasDerivAt (fun v => V.flow v y i) (V.V (V.flow τ y) i) τ := fun i =>
      (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt τ hd
    have h0 := (hc 0).pow 2; have h1 := (hc 1).pow 2; have h3 := (hc 3).pow 2; have h4 := (hc 4).pow 2
    rw [hv.1] at h0; rw [hv.2.1] at h1; rw [hv.2.2.1] at h3; rw [hv.2.2.2] at h4
    have hsum := ((h0.add h1).add h3).add h4
    have hzero : ((2 : ℕ) * V.flow τ y 0 ^ (2 - 1) * 0 + (2 : ℕ) * V.flow τ y 1 ^ (2 - 1) * 0) +
        (2 : ℕ) * V.flow τ y 3 ^ (2 - 1) * 0 + (2 : ℕ) * V.flow τ y 4 ^ (2 - 1) * 0 = 0 := by ring
    rw [hzero] at hsum
    exact hsum
  -- Show `∀ τ ∈ uIcc 0 t, 3 / 2 * ρ ^ 2 < birthRPerpSq (V.flow τ y)`!
  have hgt_all : ∀ τ ∈ Set.uIcc 0 t, ρ ^ 2 ≤ birthRPerpSq (V.flow τ y) := by
    rcases le_total 0 t with ht | ht
    · rw [Set.uIcc_of_le ht]
      let Bad : Set ℝ := {τ ∈ Set.Icc 0 t | birthRPerpSq (V.flow τ y) ≤ 3 / 2 * ρ ^ 2}
      have hBad_empty : Bad = ∅ := by
        by_contra hne
        have hne' : Bad.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
        have hcl : IsClosed Bad := isClosed_Icc.inter (isClosed_Iic.preimage hcont_rp)
        let s₁ := sInf Bad
        have hs1_mem : s₁ ∈ Bad := hcl.csInf_mem hne' ⟨0, fun _ h => h.1.1⟩
        have hge_s1 : ∀ τ ∈ Set.Icc 0 s₁, ρ ^ 2 ≤ birthRPerpSq (V.flow τ y) := fun τ hτ => by
          rcases lt_or_eq_of_le hτ.2 with hlt | rfl
          · by_contra hlt2; push Not at hlt2
            exact not_le_of_gt hlt (csInf_le ⟨0, fun _ h => h.1.1⟩
              ⟨⟨hτ.1, hlt.le.trans hs1_mem.1.2⟩, by linarith [sq_pos_of_pos hρ]⟩)
          · rcases eq_or_lt_of_le hs1_mem.1.1 with hs1_0 | hs1_pos
            · rw [← hs1_0, V.flow_zero]; linarith [sq_pos_of_pos hρ]
            · have hseq : Tendsto (fun n : ℕ => s₁ - s₁ / ((n : ℝ) + 2)) atTop (𝓝 s₁) := by
                have h1 : Tendsto (fun n : ℕ => s₁ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
                  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
                simpa using tendsto_const_nhds.sub h1
              refine ge_of_tendsto (hcont_rp.continuousAt.tendsto.comp hseq) (Eventually.of_forall fun n => ?_)
              have hpos : (0 : ℝ) < s₁ / ((n : ℝ) + 2) := by positivity
              have hlt1 : s₁ / ((n : ℝ) + 2) < s₁ := by
                rw [div_lt_iff₀ (by positivity)]
                have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
                nlinarith
              by_contra hlt2; push Not at hlt2
              dsimp only [Function.comp_apply] at hlt2
              exact not_le_of_gt (by linarith : s₁ - s₁ / ((n : ℝ) + 2) < s₁)
                (csInf_le ⟨0, fun _ h => h.1.1⟩ ⟨⟨by linarith, (by linarith : s₁ - s₁ / ((n : ℝ) + 2) ≤ s₁).trans hs1_mem.1.2⟩,
                  by linarith [sq_pos_of_pos hρ]⟩)
        have hEq := const_on_Icc_of_hasDerivAt_zero (fun τ hτ => hderiv_zero_at τ (hge_s1 τ hτ))
          ⟨hs1_mem.1.1, le_rfl⟩ ⟨le_rfl, hs1_mem.1.1⟩
        rw [V.flow_zero] at hEq; linarith [hs1_mem.2, sq_pos_of_pos hρ]
      intro τ hτ
      have hnot : τ ∉ Bad := by rw [hBad_empty]; exact id
      have hgt : 3 / 2 * ρ ^ 2 < birthRPerpSq (V.flow τ y) := lt_of_not_ge fun h => hnot ⟨hτ, h⟩
      linarith [sq_pos_of_pos hρ]
    · rw [Set.uIcc_of_ge ht]
      let Bad : Set ℝ := {τ ∈ Set.Icc t 0 | birthRPerpSq (V.flow τ y) ≤ 3 / 2 * ρ ^ 2}
      have hBad_empty : Bad = ∅ := by
        by_contra hne
        have hne' : Bad.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
        have hcl : IsClosed Bad := isClosed_Icc.inter (isClosed_Iic.preimage hcont_rp)
        let s₁ := sSup Bad
        have hs1_mem : s₁ ∈ Bad := hcl.csSup_mem hne' ⟨0, fun _ h => h.1.2⟩
        have hge_s1 : ∀ τ ∈ Set.Icc s₁ 0, ρ ^ 2 ≤ birthRPerpSq (V.flow τ y) := fun τ hτ => by
          rcases eq_or_lt_of_le hτ.1 with rfl | hgt
          · rcases eq_or_lt_of_le hs1_mem.1.2 with hs1_0 | hs1_neg
            · rw [hs1_0, V.flow_zero]; linarith [sq_pos_of_pos hρ]
            · have hseq : Tendsto (fun n : ℕ => s₁ + (-s₁) / ((n : ℝ) + 2)) atTop (𝓝 s₁) := by
                have h1 : Tendsto (fun n : ℕ => (-s₁) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
                  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
                simpa using tendsto_const_nhds.add h1
              refine ge_of_tendsto (hcont_rp.continuousAt.tendsto.comp hseq) (Eventually.of_forall fun n => ?_)
              have hpos : (0 : ℝ) < (-s₁) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
              have hlt1 : (-s₁) / ((n : ℝ) + 2) < -s₁ := by
                rw [div_lt_iff₀ (by positivity)]
                have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
                nlinarith
              by_contra hlt2; push Not at hlt2
              dsimp only [Function.comp_apply] at hlt2
              exact not_le_of_gt (by linarith : s₁ < s₁ + (-s₁) / ((n : ℝ) + 2))
                (le_csSup ⟨0, fun _ h => h.1.2⟩ ⟨⟨hs1_mem.1.1.trans (by linarith), by linarith⟩,
                  by linarith [sq_pos_of_pos hρ]⟩)
          · by_contra hlt2; push Not at hlt2
            exact not_le_of_gt hgt (le_csSup ⟨0, fun _ h => h.1.2⟩
              ⟨⟨hs1_mem.1.1.trans hgt.le, hτ.2⟩, by linarith [sq_pos_of_pos hρ]⟩)
        have hEq := const_on_Icc_of_hasDerivAt_zero (fun τ hτ => hderiv_zero_at τ (hge_s1 τ hτ))
          ⟨le_rfl, hs1_mem.1.2⟩ ⟨hs1_mem.1.2, le_rfl⟩
        rw [V.flow_zero] at hEq; linarith [hs1_mem.2, sq_pos_of_pos hρ]
      intro τ hτ
      have hnot : τ ∉ Bad := by rw [hBad_empty]; exact id
      have hgt : 3 / 2 * ρ ^ 2 < birthRPerpSq (V.flow τ y) := lt_of_not_ge fun h => hnot ⟨hτ, h⟩
      linarith [sq_pos_of_pos hρ]
  rcases le_total 0 t with ht | ht
  · have hEq := const_on_Icc_of_hasDerivAt_zero
      (fun τ hτ => hderiv_zero_at τ (hgt_all τ (by rw [Set.uIcc_of_le ht]; exact hτ)))
      ⟨ht, le_rfl⟩ ⟨le_rfl, ht⟩
    simpa [V.flow_zero] using hEq
  · have hEq := const_on_Icc_of_hasDerivAt_zero
      (fun τ hτ => hderiv_zero_at τ (hgt_all τ (by rw [Set.uIcc_of_ge ht]; exact hτ)))
      ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
    simpa [V.flow_zero] using hEq

/-- Helper 1: any `z` with `F1 p3 < F1 z ≤ ρ² + 7δ` and `birthRPerpSq z < ρ²` hits `{y 2 = ρ² + 7δ}`. -/
private lemma exists_birth_hit_ctop_above_p3 {ρ δ M : ℝ}
    (hρ : 0 < ρ) (hρ_small : ρ < 1 / 64) (hδ : 0 < δ)
    (hM : ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ M)
    (hsmall : 8 * M * δ < ρ ^ 2) (hδρ : 40 * δ < ρ ^ 2)
    {z : Euc5}
    (hz_gt : localBirth23Fun ρ δ (localBirth23_p3 δ) < localBirth23Fun ρ δ z)
    (hz_le : localBirth23Fun ρ δ z ≤ ρ ^ 2 + 7 * δ)
    (hz_rp : birthRPerpSq z < ρ ^ 2) :
    let W := birthCompactVFA1 ρ δ 4 (by norm_num)
    ∃ T : ℝ, 0 ≤ T ∧ (W.flow T z) 2 = ρ ^ 2 + 7 * δ ∧ localBirth23Fun ρ δ (W.flow T z) = ρ ^ 2 + 7 * δ ∧
      (∀ s ∈ Set.Icc 0 T, birthRPerpSq (W.flow s z) < ρ ^ 2 ∧ |(W.flow s z) 2| ≤ 1) := by
  intro W
  let F1 : Euc5 → ℝ := localBirth23Fun ρ δ
  let X1 : Euc5 → Euc5 := birthGradVF ρ δ
  let c_top : ℝ := ρ ^ 2 + 7 * δ
  have hF1_cd : ContDiff ℝ ∞ F1 := contDiff_localBirth23Fun ρ δ
  have hcb := localBirth23Fun_crit_bounds hρ hδ
  have hρ_sq_small : ρ ^ 2 < 1 / 4000 := by nlinarith
  have hδ_small : δ < 1 / 100000 := by nlinarith
  have hsp2_lt_p3 : F1 (localBirth23_p2 δ) < F1 (localBirth23_p3 δ) := hcb.2.1
  have hF1_eq_y2_of_ge : ∀ x : Euc5, ρ ^ 2 + 2 * δ ≤ x 2 → F1 x = x 2 := fun x hx =>
    localBirth23Fun_eq_proj2_of_out hρ hδ (Or.inr (by rw [abs_of_nonneg (by linarith [sq_nonneg ρ, hδ])]; exact hx))
  have hF1_eq_y2_of_F1_ge : ∀ x : Euc5, ρ ^ 2 + 6 * δ ≤ F1 x → F1 x = x 2 ∧ ρ ^ 2 + 2 * δ ≤ x 2 := fun x hx => by
    have hd := (abs_le.mp (abs_localBirth23Fun_sub_proj2_le_A1 (ρ := ρ) hδ x)).2
    have hy2 : ρ ^ 2 + 2 * δ ≤ x 2 := by linarith
    exact ⟨hF1_eq_y2_of_ge x hy2, hy2⟩
  have hF1_mon : ∀ y, Monotone (fun t => F1 (W.flow t y)) :=
    monotone_localBirth23Fun_flow hρ hδ hM hsmall
  have hcont_rp : Continuous birthRPerpSq := by
    have hc : ∀ i : Fin 5, Continuous (fun x : Euc5 => x i) := fun i =>
      (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
    exact ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)
  let K_box : Set Euc5 := {x : Euc5 | birthRPerpSq x ≤ ρ ^ 2 ∧ F1 z ≤ F1 x ∧ F1 x ≤ c_top + δ}
  have hK_cpt : IsCompact K_box := by
    have hcl : IsClosed K_box :=
      (isClosed_Iic.preimage hcont_rp).inter
        ((isClosed_Ici.preimage hF1_cd.continuous).inter (isClosed_Iic.preimage hF1_cd.continuous))
    refine (isCompact_closedBall (0 : Euc5) 2).of_isClosed_subset hcl fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hy2 : |x 2| ≤ 1 := by
      have hd := abs_le.mp (abs_localBirth23Fun_sub_proj2_le_A1 (ρ := ρ) hδ x)
      rw [abs_le]; constructor <;> linarith [hx.2.1, hx.2.2, hcb.1, hcb.2.1, hρ_sq_small, hδ_small]
    exact (norm_le_of_rp_and_y2 hρ.le zero_le_one hx.1 hy2).trans (by linarith)
  have hK_pos : ∀ x ∈ K_box, 0 < fderiv ℝ F1 x (W.V x) := fun x hx => by
    have hy2 : |x 2| ≤ 1 := by
      have hd := abs_le.mp (abs_localBirth23Fun_sub_proj2_le_A1 (ρ := ρ) hδ x)
      rw [abs_le]; constructor <;> linarith [hx.2.1, hx.2.2, hcb.1, hcb.2.1, hρ_sq_small, hδ_small]
    have hnorm4 : ‖x‖ ≤ 4 := (norm_le_of_rp_and_y2 hρ.le zero_le_one hx.1 hy2).trans (by linarith)
    change 0 < fderiv ℝ F1 x (radCutA1 4 x • X1 x)
    rw [radCutA1_one (by norm_num) hnorm4, one_smul]
    refine (fderiv_localBirth23Fun_birthGradVF_nonneg_and_pos_iff hρ hδ hM hsmall x).2.mpr ?_
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h] at hx; linarith [hx.2.1, hsp2_lt_p3]
    · rw [h] at hx; linarith [hx.2.1]
  have hcont_d : Continuous (fun x : Euc5 => fderiv ℝ F1 x (W.V x)) :=
    ((hF1_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_fderiv (by simp)).clm_apply W.contDiff_V.continuous
  obtain ⟨x_min, hx_min, hmin⟩ := hK_cpt.exists_isMinOn ⟨z, hz_rp.le, le_rfl, by linarith⟩ hcont_d.continuousOn
  let m : ℝ := fderiv ℝ F1 x_min (W.V x_min)
  have hm_pos : 0 < m := hK_pos x_min hx_min
  let T_max : ℝ := (c_top - F1 z) / m + 1
  have hTmax_pos : 0 < T_max := by
    dsimp [T_max]; have : 0 ≤ (c_top - F1 z) / m := div_nonneg (by linarith) hm_pos.le; linarith
  have hreach : c_top ≤ F1 (W.flow T_max z) := by
    by_contra hlt; push Not at hlt
    have hF_in : ∀ s ∈ Set.Icc 0 T_max, F1 z ≤ F1 (W.flow s z) ∧ F1 (W.flow s z) ≤ c_top + δ := fun s hs =>
      ⟨by simpa [W.flow_zero] using hF1_mon z hs.1, (hF1_mon z hs.2).trans (by linarith)⟩
    have hy2_in : ∀ s ∈ Set.Icc 0 T_max, |(W.flow s z) 2| ≤ 2 := fun s hs => by
      have hd := abs_le.mp (abs_localBirth23Fun_sub_proj2_le_A1 (ρ := ρ) hδ (W.flow s z))
      rw [abs_le]; constructor <;> linarith [(hF_in s hs).1, (hF_in s hs).2, hcb.1, hcb.2.1, hρ_sq_small, hδ_small]
    have hrp_in := birthRPerpSq_lt_of_flow hρ (by linarith) hδ hz_rp hTmax_pos.le hy2_in
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ => F1 (W.flow τ z))
      (fun τ => fderiv ℝ F1 (W.flow τ z) (W.V (W.flow τ z))) hTmax_pos
      (hF1_cd.continuous.comp
        (W.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
      (fun τ _ => hasDerivAt_localBirth23Fun_flow z τ)
    rw [W.flow_zero, sub_zero] at hslope
    have hge : m ≤ fderiv ℝ F1 (W.flow c z) (W.V (W.flow c z)) :=
      hmin ⟨(hrp_in c ⟨hc.1.le, hc.2.le⟩).le, (hF_in c ⟨hc.1.le, hc.2.le⟩).1, (hF_in c ⟨hc.1.le, hc.2.le⟩).2⟩
    have h1 : m * T_max ≤ F1 (W.flow T_max z) - F1 z := by
      rw [hslope] at hge; exact (le_div_iff₀ hTmax_pos).mp hge
    have h2 : m * T_max = c_top - F1 z + m := by dsimp [T_max]; field_simp [hm_pos.ne']
    linarith
  have hcont_F : Continuous (fun τ => F1 (W.flow τ z)) :=
    hF1_cd.continuous.comp (W.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨T, hT_mem, hT_eq⟩ := intermediate_value_Icc hTmax_pos.le hcont_F.continuousOn
    ⟨by simpa [W.flow_zero] using hz_le, hreach⟩
  have hy2_bd : ∀ s ∈ Set.Icc 0 T, |(W.flow s z) 2| ≤ 1 := fun s hs => by
    have hlo : F1 z ≤ F1 (W.flow s z) := by simpa [W.flow_zero] using hF1_mon z hs.1
    have hhi : F1 (W.flow s z) ≤ c_top := hT_eq ▸ hF1_mon z hs.2
    have hd := abs_le.mp (abs_localBirth23Fun_sub_proj2_le_A1 (ρ := ρ) hδ (W.flow s z))
    rw [abs_le]; constructor <;> linarith [hcb.1, hcb.2.1, hρ_sq_small, hδ_small]
  have hrp_bd := birthRPerpSq_lt_of_flow hρ (by linarith) hδ hz_rp hT_mem.1
    (fun s hs => (hy2_bd s hs).trans (by norm_num))
  have hT_y2 : (W.flow T z) 2 = c_top := by
    have h1 := (hF1_eq_y2_of_F1_ge (W.flow T z) (by dsimp [c_top] at hT_eq ⊢; linarith)).1
    linarith
  exact ⟨T, hT_mem.1, hT_y2, hT_eq, fun s hs => ⟨hrp_bd s hs, hy2_bd s hs⟩⟩

/-- Helper 2a: any point in the `O3`-neighborhood of `p₃` whose forward flow reaches `c_top`
must have strictly positive `(y 3)^2 + (y 4)^2`. -/
private lemma birth_p3_exit_pos_34_A1 {ρ δ M : ℝ}
    (hρ : 0 < ρ) (hρ_small : ρ < 1 / 64) (hδ : 0 < δ)
    (_hM : ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ M)
    (_hsmall : 8 * M * δ < ρ ^ 2) (hδρ : 40 * δ < ρ ^ 2)
    {y : Euc5} (hy01 : y 0 ^ 2 + y 1 ^ 2 < ρ ^ 2 / 16)
    (hyxs : |birthXShift y + 3 * δ / 4| < δ / 8)
    {T : ℝ} (hT : 0 ≤ T)
    (hFT : localBirth23Fun ρ δ ((birthCompactVFA1 ρ δ 4 (by norm_num)).flow T y) = ρ ^ 2 + 7 * δ) :
    0 < y 3 ^ 2 + y 4 ^ 2 := by
  let W := birthCompactVFA1 ρ δ 4 (by norm_num)
  let c_top : ℝ := ρ ^ 2 + 7 * δ
  let F1 : Euc5 → ℝ := localBirth23Fun ρ δ
  have hρ_sq_small : ρ ^ 2 < 1 / 4000 := by nlinarith only [hρ, hρ_small]
  have hδ_small : δ < 1 / 100000 := by nlinarith only [hδ, hδρ, hρ_sq_small]
  have hF1_eq_y2_of_ge : ∀ z : Euc5, ρ ^ 2 + 2 * δ ≤ z 2 → F1 z = z 2 := fun z hz =>
    localBirth23Fun_eq_proj2_of_out hρ hδ (Or.inr (by rw [abs_of_nonneg (by linarith only [hz, sq_nonneg ρ, hδ])]; exact hz))
  have hF1_eq_y2_of_F1_ge : ∀ z : Euc5, ρ ^ 2 + 6 * δ ≤ F1 z → F1 z = z 2 ∧ ρ ^ 2 + 2 * δ ≤ z 2 := fun z hz => by
    have hd := (abs_le.mp (abs_localBirth23Fun_sub_proj2_le_A1 (ρ := ρ) hδ z)).2
    have hy2 : ρ ^ 2 + 2 * δ ≤ z 2 := by linarith only [hd, hz]
    exact ⟨hF1_eq_y2_of_ge z hy2, hy2⟩
  have hcont_rp : Continuous birthRPerpSq := by
    have hc : ∀ i : Fin 5, Continuous (fun x : Euc5 => x i) := fun i =>
      (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
    exact ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)
  have hcont_xs : Continuous birthXShift := by
    have hc : ∀ i : Fin 5, Continuous (fun x : Euc5 => x i) := fun i =>
      (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
    exact ((hc 2).add (((hc 0).pow 2).add ((hc 1).pow 2))).sub (((hc 3).pow 2).add ((hc 4).pow 2))
  by_contra hle; push Not at hle
  have h30 : y 3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith only [hle, sq_nonneg (y 4)]) (sq_nonneg (y 3)))
  have h40 : y 4 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith only [hle, sq_nonneg (y 3)]) (sq_nonneg (y 4)))
  let Bad : Set ℝ := {s ∈ Set.Icc 0 T |
    ρ ^ 2 / 4 ≤ birthRPerpSq (W.flow s y) ∨
    ρ ^ 2 / 2 + 2 * δ ≤ |(W.flow s y) 2| ∨
    δ / 4 ≤ |birthXShift (W.flow s y) + 3 * δ / 4| ∨
    4 ≤ ‖W.flow s y‖}
  have hBad_empty : Bad = ∅ := by
    by_contra hne
    have hne' : Bad.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    have hfl_c : Continuous (fun s => W.flow s y) :=
      W.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const)
    have hBad_cl : IsClosed Bad := isClosed_Icc.inter
      ((isClosed_Ici.preimage (hcont_rp.comp hfl_c)).union
        ((isClosed_Ici.preimage (((EuclideanSpace.proj (2 : Fin 5) : Euc5 →L[ℝ] ℝ).continuous.comp hfl_c).abs)).union
          ((isClosed_Ici.preimage (((hcont_xs.comp hfl_c).add continuous_const).abs)).union
            (isClosed_Ici.preimage hfl_c.norm))))
    let s₁ := sInf Bad
    have hs₁_mem : s₁ ∈ Bad := hBad_cl.csInf_mem hne' ⟨0, fun _ h => h.1.1⟩
    have hin_s1 : ∀ s ∈ Set.Icc 0 s₁,
        birthRPerpSq (W.flow s y) ≤ ρ ^ 2 / 4 ∧ |(W.flow s y) 2| ≤ ρ ^ 2 / 2 + 2 * δ ∧
        |birthXShift (W.flow s y) + 3 * δ / 4| ≤ δ / 4 ∧ ‖W.flow s y‖ ≤ 4 := by
      have hlt_s1 : ∀ s, 0 ≤ s → s < s₁ →
          birthRPerpSq (W.flow s y) < ρ ^ 2 / 4 ∧ |(W.flow s y) 2| < ρ ^ 2 / 2 + 2 * δ ∧
          |birthXShift (W.flow s y) + 3 * δ / 4| < δ / 4 ∧ ‖W.flow s y‖ < 4 := by
        intro s hs0 hslt
        by_contra hnot; push Not at hnot
        have hmem : s ∈ Bad := by
          refine ⟨⟨hs0, hslt.le.trans hs₁_mem.1.2⟩, ?_⟩
          by_cases h1 : ρ ^ 2 / 4 ≤ birthRPerpSq (W.flow s y)
          · exact Or.inl h1
          · by_cases h2 : ρ ^ 2 / 2 + 2 * δ ≤ |(W.flow s y) 2|
            · exact Or.inr (Or.inl h2)
            · by_cases h3 : δ / 4 ≤ |birthXShift (W.flow s y) + 3 * δ / 4|
              · exact Or.inr (Or.inr (Or.inl h3))
              · exact Or.inr (Or.inr (Or.inr (hnot (lt_of_not_ge h1) (lt_of_not_ge h2) (lt_of_not_ge h3))))
        exact not_le_of_gt hslt (csInf_le ⟨0, fun _ h => h.1.1⟩ hmem)
      intro s hs
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · have h := hlt_s1 s hs.1 hlt; exact ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
      · rcases eq_or_lt_of_le hs₁_mem.1.1 with hs1_0 | hs1_pos
        · rw [← hs1_0, W.flow_zero]
          have hrp0 : birthRPerpSq y < ρ ^ 2 / 16 := by
            unfold birthRPerpSq; rw [h30, h40]; linarith only [hy01]
          have hy20 : |y 2| < ρ ^ 2 / 2 + 2 * δ := by
            have hxs_def : y 2 = birthXShift y - (y 0 ^ 2 + y 1 ^ 2) := by
              unfold birthXShift; rw [h30, h40]; ring
            rw [hxs_def, abs_lt]; have hwl := abs_lt.mp hyxs
            constructor <;> linarith only [hwl.1, hwl.2, hy01, sq_nonneg (y 0), sq_nonneg (y 1), sq_pos_of_pos hρ, hδ]
          have hnorm0 : ‖y‖ < 4 := (norm_le_of_rp_and_y2 (by positivity) (by positivity)
            (show birthRPerpSq y ≤ (ρ / 2) ^ 2 by nlinarith only [hrp0, sq_nonneg ρ]) hy20.le).trans_lt
            (by linarith only [hρ_small, hρ_sq_small, hδ_small])
          exact ⟨by linarith only [hrp0, sq_nonneg ρ], hy20.le, by linarith only [hyxs, hδ], hnorm0.le⟩
        · have hseq : Tendsto (fun n : ℕ => s₁ - s₁ / ((n : ℝ) + 2)) atTop (𝓝 s₁) := by
            have h1 : Tendsto (fun n : ℕ => s₁ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using tendsto_const_nhds.sub h1
          have hlt_n : ∀ n : ℕ, 0 ≤ s₁ - s₁ / ((n : ℝ) + 2) ∧ s₁ - s₁ / ((n : ℝ) + 2) < s₁ := fun n => by
            have hpos : (0 : ℝ) < s₁ / ((n : ℝ) + 2) := by positivity
            have hlt1 : s₁ / ((n : ℝ) + 2) < s₁ := by
              rw [div_lt_iff₀ (by positivity)]
              have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
              nlinarith only [hgt1, hs1_pos]
            exact ⟨by linarith only [hlt1], by linarith only [hpos]⟩
          refine ⟨le_of_tendsto ((hcont_rp.comp hfl_c).continuousAt.tendsto.comp hseq)
              (Eventually.of_forall fun n => (hlt_s1 _ (hlt_n n).1 (hlt_n n).2).1.le),
            le_of_tendsto ((((EuclideanSpace.proj (2 : Fin 5) : Euc5 →L[ℝ] ℝ).continuous.comp hfl_c).abs).continuousAt.tendsto.comp hseq)
              (Eventually.of_forall fun n => (hlt_s1 _ (hlt_n n).1 (hlt_n n).2).2.1.le),
            le_of_tendsto ((((hcont_xs.comp hfl_c).add continuous_const).abs).continuousAt.tendsto.comp hseq)
              (Eventually.of_forall fun n => (hlt_s1 _ (hlt_n n).1 (hlt_n n).2).2.2.1.le),
            le_of_tendsto (hfl_c.norm.continuousAt.tendsto.comp hseq)
              (Eventually.of_forall fun n => (hlt_s1 _ (hlt_n n).1 (hlt_n n).2).2.2.2.le)⟩
    have hexp := birthInnerVF_exp_coords_on_Icc hρ hδ le_rfl hs₁_mem.1.1
      (fun s hs => ⟨(hin_s1 s hs).1, (hin_s1 s hs).2.1, (hin_s1 s hs).2.2.2⟩) s₁ ⟨hs₁_mem.1.1, le_rfl⟩
    have hw_anti : AntitoneOn (fun s => (birthXShift (W.flow s y) + 3 * δ / 4) ^ 2) (Set.Icc 0 s₁) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s₁) ?_ ?_ ?_
      · exact (((hcont_xs.comp (W.contDiff_flow_joint.continuous.comp
          (continuous_id.prodMk continuous_const))).add continuous_const).pow 2).continuousOn
      · intro s hs
        have hdw := (birthInnerVF_coord_derivs hρ hδ (hin_s1 s (interior_subset hs)).1
          (hin_s1 s (interior_subset hs)).2.1 (hin_s1 s (interior_subset hs)).2.2.2).2.2.2.2
        exact ((hdw.add_const (3 * δ / 4)).pow 2).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' := interior_subset hs
        have hdw := (birthInnerVF_coord_derivs hρ hδ (hin_s1 s hs').1 (hin_s1 s hs').2.1
          (hin_s1 s hs').2.2.2).2.2.2.2
        have hd2 : HasDerivAt (fun τ => (birthXShift (W.flow τ y) + 3 * δ / 4) ^ 2)
            ((2 : ℕ) * (birthXShift (W.flow s y) + 3 * δ / 4) ^ (2 - 1) *
              (1 + birthDerivShift (birthXShift (W.flow s y) / δ))) s :=
          (hdw.add_const (3 * δ / 4)).pow 2
        rw [hd2.deriv]
        have hbd := abs_le.mp (hin_s1 s hs').2.2.1
        set u := birthXShift (W.flow s y) + 3 * δ / 4
        have hval : (2 : ℕ) * u ^ (2 - 1) * (1 + birthDerivShift (birthXShift (W.flow s y) / δ)) =
            2 * u * (1 + birthDerivShift (birthXShift (W.flow s y) / δ)) := by norm_num
        rw [hval]
        rcases lt_trichotomy u 0 with hu | hu | hu
        · have hpos := one_add_birthDerivShift_pos_of_lt (s := birthXShift (W.flow s y) / δ)
            (by rw [div_lt_iff₀ hδ]; dsimp [u] at hu; linarith only [hu])
          nlinarith only [hu, hpos]
        · rw [hu]; norm_num
        · have hneg := one_add_birthDerivShift_neg_of_Ioo_A1 (s := birthXShift (W.flow s y) / δ)
            (by rw [lt_div_iff₀ hδ]; dsimp [u] at hu; linarith only [hu])
            (by rw [div_lt_iff₀ hδ]; dsimp [u] at hbd; linarith only [hbd.2, hδ])
          nlinarith only [hu, hneg]
    have hw_le : |birthXShift (W.flow s₁ y) + 3 * δ / 4| ≤ |birthXShift y + 3 * δ / 4| := by
      have hsq := hw_anti ⟨le_rfl, hs₁_mem.1.1⟩ ⟨hs₁_mem.1.1, le_rfl⟩ hs₁_mem.1.1
      dsimp only at hsq; rw [W.flow_zero] at hsq
      nlinarith only [hsq, sq_abs (birthXShift (W.flow s₁ y) + 3 * δ / 4), sq_abs (birthXShift y + 3 * δ / 4),
        abs_nonneg (birthXShift (W.flow s₁ y) + 3 * δ / 4), abs_nonneg (birthXShift y + 3 * δ / 4)]
    have hw_lt : |birthXShift (W.flow s₁ y) + 3 * δ / 4| < δ / 8 := lt_of_le_of_lt hw_le hyxs
    have hexp_le1 : Real.exp (-2 * s₁) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs₁_mem.1.1])
    have hrp_s1 : birthRPerpSq (W.flow s₁ y) < ρ ^ 2 / 16 := by
      unfold birthRPerpSq; rw [hexp.1, hexp.2.1, hexp.2.2.1, hexp.2.2.2, h30, h40]
      have he4 : Real.exp (-2 * s₁) ^ 2 ≤ 1 := by nlinarith only [hexp_le1, Real.exp_pos (-2 * s₁)]
      nlinarith only [hy01, he4, sq_nonneg (y 0), sq_nonneg (y 1)]
    have hy2_s1 : |(W.flow s₁ y) 2| < ρ ^ 2 / 2 + 2 * δ := by
      have hxs_def : (W.flow s₁ y) 2 = birthXShift (W.flow s₁ y) - ((W.flow s₁ y) 0 ^ 2 + (W.flow s₁ y) 1 ^ 2) := by
        unfold birthXShift; rw [hexp.2.2.1, hexp.2.2.2, h30, h40]; ring
      have h01_nn : 0 ≤ (W.flow s₁ y) 0 ^ 2 + (W.flow s₁ y) 1 ^ 2 := by positivity
      have h01_lt : (W.flow s₁ y) 0 ^ 2 + (W.flow s₁ y) 1 ^ 2 < ρ ^ 2 / 16 := by
        have : birthRPerpSq (W.flow s₁ y) = (W.flow s₁ y) 0 ^ 2 + (W.flow s₁ y) 1 ^ 2 := by
          unfold birthRPerpSq; rw [hexp.2.2.1, hexp.2.2.2, h30, h40]; ring
        linarith only [this, hrp_s1]
      rw [hxs_def, abs_lt]; have hwl := abs_lt.mp hw_lt
      constructor <;> linarith only [hwl.1, hwl.2, h01_nn, h01_lt, hδ, sq_nonneg ρ]
    have hnorm_s1 : ‖W.flow s₁ y‖ < 4 := (norm_le_of_rp_and_y2 (by positivity) (by positivity)
      (show birthRPerpSq (W.flow s₁ y) ≤ (ρ / 2) ^ 2 by nlinarith only [hrp_s1, sq_nonneg ρ]) hy2_s1.le).trans_lt
      (by linarith only [hρ_small, hρ_sq_small, hδ_small])
    rcases hs₁_mem.2 with h1 | h2 | h3 | h4
    · linarith only [h1, hrp_s1, sq_nonneg ρ]
    · linarith only [h2, hy2_s1]
    · linarith only [h3, hw_lt, hδ]
    · linarith only [h4, hnorm_s1]
  have hT_not : T ∉ Bad := by rw [hBad_empty]; exact id
  have hT_y2_lt : |(W.flow T y) 2| < ρ ^ 2 / 2 + 2 * δ := by
    by_contra hge; push Not at hge
    exact hT_not ⟨⟨hT, le_rfl⟩, Or.inr (Or.inl hge)⟩
  have hT_y2_eq : (W.flow T y) 2 = c_top := (hF1_eq_y2_of_F1_ge (W.flow T y) (by linarith only [hFT, hδ])).1 ▸ hFT
  rw [hT_y2_eq, abs_of_pos (by dsimp [c_top]; positivity)] at hT_y2_lt
  dsimp [c_top] at hT_y2_lt; linarith only [hT_y2_lt, sq_pos_of_pos hρ, hδ]

/-- Helper 2b: inner-box invariance on `[0, t₁]` landing `z₁ = W.flow t₁ y` on `{z₃² + z₄² = (ρ/3)²}`. -/
private lemma birth_p3_exit_inner_t1_A1 {ρ δ η₁ : ℝ}
    (hρ : 0 < ρ) (hρ_small : ρ < 1 / 64) (hδ : 0 < δ) (hδρ : 40 * δ < ρ ^ 2)
    {y : Euc5}
    (hy01 : y 0 ^ 2 + y 1 ^ 2 < min (η₁ ^ 2 / 16) (ρ ^ 2 / 16))
    (hy34_pos : 0 < y 3 ^ 2 + y 4 ^ 2) (hy34_lt : y 3 ^ 2 + y 4 ^ 2 < ρ ^ 2 / 9)
    (hyxs : |birthXShift y + 3 * δ / 4| < min (η₁ / 4) (δ / 8)) :
    let W := birthCompactVFA1 ρ δ 4 (by norm_num)
    let t₁ : ℝ := (1 / 4 : ℝ) * Real.log ((ρ ^ 2 / 9) / (y 3 ^ 2 + y 4 ^ 2))
    let z₁ : Euc5 := W.flow t₁ y
    0 < t₁ ∧
    |birthXShift z₁ + 3 * δ / 4| < η₁ / 4 ∧
    z₁ 3 ^ 2 + z₁ 4 ^ 2 = (ρ / 3) ^ 2 ∧
    z₁ 0 ^ 2 + z₁ 1 ^ 2 < η₁ ^ 2 / 16 := by
  intro W t₁ z₁
  have hρ_sq_small : ρ ^ 2 < 1 / 4000 := by nlinarith only [hρ, hρ_small]
  have hδ_small : δ < 1 / 100000 := by nlinarith only [hδ, hδρ, hρ_sq_small]
  have hcont_rp : Continuous birthRPerpSq := by
    have hc : ∀ i : Fin 5, Continuous (fun x : Euc5 => x i) := fun i =>
      (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
    exact ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)
  have hcont_xs : Continuous birthXShift := by
    have hc : ∀ i : Fin 5, Continuous (fun x : Euc5 => x i) := fun i =>
      (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
    exact ((hc 2).add (((hc 0).pow 2).add ((hc 1).pow 2))).sub (((hc 3).pow 2).add ((hc 4).pow 2))
  have ht1_pos : 0 < t₁ := by
    dsimp [t₁]
    have hgt1 : 1 < (ρ ^ 2 / 9) / (y 3 ^ 2 + y 4 ^ 2) := (one_lt_div hy34_pos).mpr hy34_lt
    exact mul_pos (by norm_num) (Real.log_pos hgt1)
  have hexp_t1 : Real.exp (4 * t₁) = (ρ ^ 2 / 9) / (y 3 ^ 2 + y 4 ^ 2) := by
    have h4 : 4 * t₁ = Real.log ((ρ ^ 2 / 9) / (y 3 ^ 2 + y 4 ^ 2)) := by dsimp [t₁]; ring
    rw [h4, Real.exp_log (div_pos (by positivity) hy34_pos)]
  let Bad1 : Set ℝ := {s ∈ Set.Icc 0 t₁ |
    ρ ^ 2 / 4 ≤ birthRPerpSq (W.flow s y) ∨
    ρ ^ 2 / 2 + 2 * δ ≤ |(W.flow s y) 2| ∨
    δ / 4 ≤ |birthXShift (W.flow s y) + 3 * δ / 4| ∨
    4 ≤ ‖W.flow s y‖}
  have hBad1_empty : Bad1 = ∅ := by
    by_contra hne
    have hne' : Bad1.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    have hfl_c : Continuous (fun s => W.flow s y) :=
      W.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const)
    have hBad_cl : IsClosed Bad1 := isClosed_Icc.inter
      ((isClosed_Ici.preimage (hcont_rp.comp hfl_c)).union
        ((isClosed_Ici.preimage (((EuclideanSpace.proj (2 : Fin 5) : Euc5 →L[ℝ] ℝ).continuous.comp hfl_c).abs)).union
          ((isClosed_Ici.preimage (((hcont_xs.comp hfl_c).add continuous_const).abs)).union
            (isClosed_Ici.preimage hfl_c.norm))))
    let s₁ := sInf Bad1
    have hs₁_mem : s₁ ∈ Bad1 := hBad_cl.csInf_mem hne' ⟨0, fun _ h => h.1.1⟩
    have hin_s1 : ∀ s ∈ Set.Icc 0 s₁,
        birthRPerpSq (W.flow s y) ≤ ρ ^ 2 / 4 ∧ |(W.flow s y) 2| ≤ ρ ^ 2 / 2 + 2 * δ ∧
        |birthXShift (W.flow s y) + 3 * δ / 4| ≤ δ / 4 ∧ ‖W.flow s y‖ ≤ 4 := by
      have hlt_s1 : ∀ s, 0 ≤ s → s < s₁ →
          birthRPerpSq (W.flow s y) < ρ ^ 2 / 4 ∧ |(W.flow s y) 2| < ρ ^ 2 / 2 + 2 * δ ∧
          |birthXShift (W.flow s y) + 3 * δ / 4| < δ / 4 ∧ ‖W.flow s y‖ < 4 := by
        intro s hs0 hslt
        by_contra hnot; push Not at hnot
        have hmem : s ∈ Bad1 := by
          refine ⟨⟨hs0, hslt.le.trans hs₁_mem.1.2⟩, ?_⟩
          by_cases h1 : ρ ^ 2 / 4 ≤ birthRPerpSq (W.flow s y)
          · exact Or.inl h1
          · by_cases h2 : ρ ^ 2 / 2 + 2 * δ ≤ |(W.flow s y) 2|
            · exact Or.inr (Or.inl h2)
            · by_cases h3 : δ / 4 ≤ |birthXShift (W.flow s y) + 3 * δ / 4|
              · exact Or.inr (Or.inr (Or.inl h3))
              · exact Or.inr (Or.inr (Or.inr (hnot (lt_of_not_ge h1) (lt_of_not_ge h2) (lt_of_not_ge h3))))
        exact not_le_of_gt hslt (csInf_le ⟨0, fun _ h => h.1.1⟩ hmem)
      intro s hs
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · have h := hlt_s1 s hs.1 hlt; exact ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
      · rcases eq_or_lt_of_le hs₁_mem.1.1 with hs1_0 | hs1_pos
        · rw [← hs1_0, W.flow_zero]
          have h01_lt : y 0 ^ 2 + y 1 ^ 2 < ρ ^ 2 / 16 := lt_of_lt_of_le hy01 (min_le_right _ _)
          have hrp0 : birthRPerpSq y < ρ ^ 2 / 4 := by unfold birthRPerpSq; linarith only [h01_lt, hy34_lt, sq_pos_of_pos hρ]
          have hw0 : |birthXShift y + 3 * δ / 4| < δ / 8 := lt_of_lt_of_le hyxs (min_le_right _ _)
          have hy20 : |y 2| < ρ ^ 2 / 2 + 2 * δ := by
            have hxs_def : y 2 = birthXShift y - (y 0 ^ 2 + y 1 ^ 2) + (y 3 ^ 2 + y 4 ^ 2) := by
              unfold birthXShift; ring
            rw [hxs_def, abs_lt]; have hwl := abs_lt.mp hw0
            constructor <;> linarith only [hwl.1, hwl.2, h01_lt, hy34_lt, sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 3), sq_nonneg (y 4), sq_pos_of_pos hρ, hδ]
          have hnorm0 : ‖y‖ < 4 := (norm_le_of_rp_and_y2 (by positivity) (by positivity)
            (show birthRPerpSq y ≤ (ρ / 2) ^ 2 by nlinarith only [hrp0, sq_nonneg ρ]) hy20.le).trans_lt
            (by linarith only [hρ_small, hρ_sq_small, hδ_small])
          exact ⟨hrp0.le, hy20.le, by linarith only [hw0, hδ], hnorm0.le⟩
        · have hseq : Tendsto (fun n : ℕ => s₁ - s₁ / ((n : ℝ) + 2)) atTop (𝓝 s₁) := by
            have h1 : Tendsto (fun n : ℕ => s₁ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using tendsto_const_nhds.sub h1
          have hlt_n : ∀ n : ℕ, 0 ≤ s₁ - s₁ / ((n : ℝ) + 2) ∧ s₁ - s₁ / ((n : ℝ) + 2) < s₁ := fun n => by
            have hpos : (0 : ℝ) < s₁ / ((n : ℝ) + 2) := by positivity
            have hlt1 : s₁ / ((n : ℝ) + 2) < s₁ := by
              rw [div_lt_iff₀ (by positivity)]
              have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
              nlinarith only [hgt1, hs1_pos]
            exact ⟨by linarith only [hlt1], by linarith only [hpos]⟩
          refine ⟨le_of_tendsto ((hcont_rp.comp hfl_c).continuousAt.tendsto.comp hseq)
              (Eventually.of_forall fun n => (hlt_s1 _ (hlt_n n).1 (hlt_n n).2).1.le),
            le_of_tendsto ((((EuclideanSpace.proj (2 : Fin 5) : Euc5 →L[ℝ] ℝ).continuous.comp hfl_c).abs).continuousAt.tendsto.comp hseq)
              (Eventually.of_forall fun n => (hlt_s1 _ (hlt_n n).1 (hlt_n n).2).2.1.le),
            le_of_tendsto ((((hcont_xs.comp hfl_c).add continuous_const).abs).continuousAt.tendsto.comp hseq)
              (Eventually.of_forall fun n => (hlt_s1 _ (hlt_n n).1 (hlt_n n).2).2.2.1.le),
            le_of_tendsto (hfl_c.norm.continuousAt.tendsto.comp hseq)
              (Eventually.of_forall fun n => (hlt_s1 _ (hlt_n n).1 (hlt_n n).2).2.2.2.le)⟩
    have hexp := birthInnerVF_exp_coords_on_Icc hρ hδ le_rfl hs₁_mem.1.1
      (fun s hs => ⟨(hin_s1 s hs).1, (hin_s1 s hs).2.1, (hin_s1 s hs).2.2.2⟩) s₁ ⟨hs₁_mem.1.1, le_rfl⟩
    have hw_anti : AntitoneOn (fun s => (birthXShift (W.flow s y) + 3 * δ / 4) ^ 2) (Set.Icc 0 s₁) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s₁) ?_ ?_ ?_
      · exact (((hcont_xs.comp (W.contDiff_flow_joint.continuous.comp
          (continuous_id.prodMk continuous_const))).add continuous_const).pow 2).continuousOn
      · intro s hs
        have hdw := (birthInnerVF_coord_derivs hρ hδ (hin_s1 s (interior_subset hs)).1
          (hin_s1 s (interior_subset hs)).2.1 (hin_s1 s (interior_subset hs)).2.2.2).2.2.2.2
        exact ((hdw.add_const (3 * δ / 4)).pow 2).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' := interior_subset hs
        have hdw := (birthInnerVF_coord_derivs hρ hδ (hin_s1 s hs').1 (hin_s1 s hs').2.1
          (hin_s1 s hs').2.2.2).2.2.2.2
        have hd2 : HasDerivAt (fun τ => (birthXShift (W.flow τ y) + 3 * δ / 4) ^ 2)
            ((2 : ℕ) * (birthXShift (W.flow s y) + 3 * δ / 4) ^ (2 - 1) *
              (1 + birthDerivShift (birthXShift (W.flow s y) / δ))) s :=
          (hdw.add_const (3 * δ / 4)).pow 2
        rw [hd2.deriv]
        have hbd := abs_le.mp (hin_s1 s hs').2.2.1
        set u := birthXShift (W.flow s y) + 3 * δ / 4
        have hval : (2 : ℕ) * u ^ (2 - 1) * (1 + birthDerivShift (birthXShift (W.flow s y) / δ)) =
            2 * u * (1 + birthDerivShift (birthXShift (W.flow s y) / δ)) := by norm_num
        rw [hval]
        rcases lt_trichotomy u 0 with hu | hu | hu
        · have hpos := one_add_birthDerivShift_pos_of_lt (s := birthXShift (W.flow s y) / δ)
            (by rw [div_lt_iff₀ hδ]; dsimp [u] at hu; linarith only [hu])
          nlinarith only [hu, hpos]
        · rw [hu]; norm_num
        · have hneg := one_add_birthDerivShift_neg_of_Ioo_A1 (s := birthXShift (W.flow s y) / δ)
            (by rw [lt_div_iff₀ hδ]; dsimp [u] at hu; linarith only [hu])
            (by rw [div_lt_iff₀ hδ]; dsimp [u] at hbd; linarith only [hbd.2, hδ])
          nlinarith only [hu, hneg]
    have hw_le : |birthXShift (W.flow s₁ y) + 3 * δ / 4| ≤ |birthXShift y + 3 * δ / 4| := by
      have hsq := hw_anti ⟨le_rfl, hs₁_mem.1.1⟩ ⟨hs₁_mem.1.1, le_rfl⟩ hs₁_mem.1.1
      dsimp only at hsq; rw [W.flow_zero] at hsq
      nlinarith only [hsq, sq_abs (birthXShift (W.flow s₁ y) + 3 * δ / 4), sq_abs (birthXShift y + 3 * δ / 4),
        abs_nonneg (birthXShift (W.flow s₁ y) + 3 * δ / 4), abs_nonneg (birthXShift y + 3 * δ / 4)]
    have hw_lt : |birthXShift (W.flow s₁ y) + 3 * δ / 4| < δ / 8 :=
      lt_of_le_of_lt hw_le (lt_of_lt_of_le hyxs (min_le_right _ _))
    have h01_lt : (W.flow s₁ y) 0 ^ 2 + (W.flow s₁ y) 1 ^ 2 < ρ ^ 2 / 16 := by
      rw [hexp.1, hexp.2.1]
      have h1 : y 0 ^ 2 + y 1 ^ 2 < ρ ^ 2 / 16 := lt_of_lt_of_le hy01 (min_le_right _ _)
      have he4 : Real.exp (-2 * s₁) ^ 2 ≤ 1 := by
        have hle0 := Real.exp_le_one_iff.mpr (by linarith only [hs₁_mem.1.1] : -2 * s₁ ≤ 0)
        nlinarith only [hle0, Real.exp_pos (-2 * s₁)]
      nlinarith only [h1, he4, sq_nonneg (y 0), sq_nonneg (y 1)]
    have h34_le : (W.flow s₁ y) 3 ^ 2 + (W.flow s₁ y) 4 ^ 2 ≤ ρ ^ 2 / 9 := by
      rw [hexp.2.2.1, hexp.2.2.2]
      have he4 : Real.exp (2 * s₁) ^ 2 = Real.exp (4 * s₁) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hle4 : Real.exp (4 * s₁) ≤ Real.exp (4 * t₁) :=
        Real.exp_le_exp.mpr (by linarith only [hs₁_mem.1.2])
      calc (y 3 * Real.exp (2 * s₁)) ^ 2 + (y 4 * Real.exp (2 * s₁)) ^ 2
          = (y 3 ^ 2 + y 4 ^ 2) * Real.exp (4 * s₁) := by rw [← he4]; ring
        _ ≤ (y 3 ^ 2 + y 4 ^ 2) * Real.exp (4 * t₁) := mul_le_mul_of_nonneg_left hle4 hy34_pos.le
        _ = ρ ^ 2 / 9 := by rw [hexp_t1]; field_simp [hy34_pos.ne']
    have hrp_s1 : birthRPerpSq (W.flow s₁ y) < ρ ^ 2 / 4 := by
      unfold birthRPerpSq; linarith only [h01_lt, h34_le, sq_pos_of_pos hρ]
    have hy2_s1 : |(W.flow s₁ y) 2| < ρ ^ 2 / 2 + 2 * δ := by
      have hxs_def : (W.flow s₁ y) 2 = birthXShift (W.flow s₁ y) -
          ((W.flow s₁ y) 0 ^ 2 + (W.flow s₁ y) 1 ^ 2) + ((W.flow s₁ y) 3 ^ 2 + (W.flow s₁ y) 4 ^ 2) := by
        unfold birthXShift; ring
      rw [hxs_def, abs_lt]; have hwl := abs_lt.mp hw_lt
      constructor <;> linarith only [hwl.1, hwl.2, h01_lt, h34_le, sq_nonneg ((W.flow s₁ y) 0), sq_nonneg ((W.flow s₁ y) 1),
        sq_nonneg ((W.flow s₁ y) 3), sq_nonneg ((W.flow s₁ y) 4), sq_pos_of_pos hρ, hδ]
    have hnorm_s1 : ‖W.flow s₁ y‖ < 4 := (norm_le_of_rp_and_y2 (by positivity) (by positivity)
      (show birthRPerpSq (W.flow s₁ y) ≤ (ρ / 2) ^ 2 by nlinarith only [hrp_s1, sq_nonneg ρ]) hy2_s1.le).trans_lt
      (by linarith only [hρ_small, hρ_sq_small, hδ_small])
    rcases hs₁_mem.2 with h1 | h2 | h3 | h4
    · linarith only [h1, hrp_s1]
    · linarith only [h2, hy2_s1]
    · linarith only [h3, hw_lt, hδ]
    · linarith only [h4, hnorm_s1]
  have hin_t1 : ∀ s ∈ Set.Icc 0 t₁,
      birthRPerpSq (W.flow s y) < ρ ^ 2 / 4 ∧ |(W.flow s y) 2| < ρ ^ 2 / 2 + 2 * δ ∧
      |birthXShift (W.flow s y) + 3 * δ / 4| < δ / 4 ∧ ‖W.flow s y‖ < 4 := fun s hs => by
    have hnot : s ∉ Bad1 := by rw [hBad1_empty]; exact id
    refine ⟨lt_of_not_ge fun h => hnot ⟨hs, Or.inl h⟩,
      lt_of_not_ge fun h => hnot ⟨hs, Or.inr (Or.inl h)⟩,
      lt_of_not_ge fun h => hnot ⟨hs, Or.inr (Or.inr (Or.inl h))⟩,
      lt_of_not_ge fun h => hnot ⟨hs, Or.inr (Or.inr (Or.inr h))⟩⟩
  have hexp_t1_coords := birthInnerVF_exp_coords_on_Icc hρ hδ le_rfl ht1_pos.le
    (fun s hs => ⟨(hin_t1 s hs).1.le, (hin_t1 s hs).2.1.le, (hin_t1 s hs).2.2.2.le⟩) t₁ ⟨ht1_pos.le, le_rfl⟩
  have hw_t1 : |birthXShift z₁ + 3 * δ / 4| < η₁ / 4 := by
    have hw_anti : AntitoneOn (fun s => (birthXShift (W.flow s y) + 3 * δ / 4) ^ 2) (Set.Icc 0 t₁) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁) ?_ ?_ ?_
      · exact (((hcont_xs.comp (W.contDiff_flow_joint.continuous.comp
          (continuous_id.prodMk continuous_const))).add continuous_const).pow 2).continuousOn
      · intro s hs
        have hdw := (birthInnerVF_coord_derivs hρ hδ (hin_t1 s (interior_subset hs)).1.le
          (hin_t1 s (interior_subset hs)).2.1.le (hin_t1 s (interior_subset hs)).2.2.2.le).2.2.2.2
        exact ((hdw.add_const (3 * δ / 4)).pow 2).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' := interior_subset hs
        have hdw := (birthInnerVF_coord_derivs hρ hδ (hin_t1 s hs').1.le (hin_t1 s hs').2.1.le
          (hin_t1 s hs').2.2.2.le).2.2.2.2
        have hd2 : HasDerivAt (fun τ => (birthXShift (W.flow τ y) + 3 * δ / 4) ^ 2)
            ((2 : ℕ) * (birthXShift (W.flow s y) + 3 * δ / 4) ^ (2 - 1) *
              (1 + birthDerivShift (birthXShift (W.flow s y) / δ))) s :=
          (hdw.add_const (3 * δ / 4)).pow 2
        rw [hd2.deriv]
        have hbd := abs_lt.mp (hin_t1 s hs').2.2.1
        set u := birthXShift (W.flow s y) + 3 * δ / 4
        have hval : (2 : ℕ) * u ^ (2 - 1) * (1 + birthDerivShift (birthXShift (W.flow s y) / δ)) =
            2 * u * (1 + birthDerivShift (birthXShift (W.flow s y) / δ)) := by norm_num
        rw [hval]
        rcases lt_trichotomy u 0 with hu | hu | hu
        · have hpos := one_add_birthDerivShift_pos_of_lt (s := birthXShift (W.flow s y) / δ)
            (by rw [div_lt_iff₀ hδ]; dsimp [u] at hu; linarith only [hu])
          nlinarith only [hu, hpos]
        · rw [hu]; norm_num
        · have hneg := one_add_birthDerivShift_neg_of_Ioo_A1 (s := birthXShift (W.flow s y) / δ)
            (by rw [lt_div_iff₀ hδ]; dsimp [u] at hu; linarith only [hu])
            (by rw [div_lt_iff₀ hδ]; dsimp [u] at hbd; linarith only [hbd.2, hδ])
          nlinarith only [hu, hneg]
    have hsq := hw_anti ⟨le_rfl, ht1_pos.le⟩ ⟨ht1_pos.le, le_rfl⟩ ht1_pos.le
    dsimp only at hsq; rw [W.flow_zero] at hsq
    have hle : |birthXShift z₁ + 3 * δ / 4| ≤ |birthXShift y + 3 * δ / 4| := by
      nlinarith only [hsq, sq_abs (birthXShift z₁ + 3 * δ / 4), sq_abs (birthXShift y + 3 * δ / 4),
        abs_nonneg (birthXShift z₁ + 3 * δ / 4), abs_nonneg (birthXShift y + 3 * δ / 4)]
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hyxs (min_le_left _ _))
  have hz1_34 : z₁ 3 ^ 2 + z₁ 4 ^ 2 = (ρ / 3) ^ 2 := by
    change (W.flow t₁ y) 3 ^ 2 + (W.flow t₁ y) 4 ^ 2 = (ρ / 3) ^ 2
    rw [hexp_t1_coords.2.2.1, hexp_t1_coords.2.2.2]
    have he4 : Real.exp (2 * t₁) ^ 2 = Real.exp (4 * t₁) := by rw [← Real.exp_nat_mul]; congr 1; ring
    calc (y 3 * Real.exp (2 * t₁)) ^ 2 + (y 4 * Real.exp (2 * t₁)) ^ 2
        = (y 3 ^ 2 + y 4 ^ 2) * Real.exp (4 * t₁) := by rw [← he4]; ring
      _ = ρ ^ 2 / 9 := by rw [hexp_t1]; field_simp [hy34_pos.ne']
      _ = (ρ / 3) ^ 2 := by ring
  have hz1_01 : z₁ 0 ^ 2 + z₁ 1 ^ 2 < η₁ ^ 2 / 16 := by
    change (W.flow t₁ y) 0 ^ 2 + (W.flow t₁ y) 1 ^ 2 < η₁ ^ 2 / 16
    rw [hexp_t1_coords.1, hexp_t1_coords.2.1]
    have h1 : y 0 ^ 2 + y 1 ^ 2 < η₁ ^ 2 / 16 := lt_of_lt_of_le hy01 (min_le_left _ _)
    have he4 : Real.exp (-2 * t₁) ^ 2 ≤ 1 := by
      have hexp_le := Real.exp_le_one_iff.mpr (by linarith only [ht1_pos] : -2 * t₁ ≤ 0)
      nlinarith only [hexp_le, Real.exp_pos (-2 * t₁)]
    nlinarith only [h1, he4, sq_nonneg (y 0), sq_nonneg (y 1)]
  exact ⟨ht1_pos, hw_t1, hz1_34, hz1_01⟩

/-- Helper 2: unstable exit circle of `p₃` at `y 2 = ρ² + 7δ` and exit neighborhood `ball p₃ (2 r₀)`. -/
private lemma exists_birth_p3_exit_circle {ρ δ M : ℝ}
    (hρ : 0 < ρ) (hρ_small : ρ < 1 / 64) (hδ : 0 < δ)
    (hM : ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ M)
    (hsmall : 8 * M * δ < ρ ^ 2) (hδρ : 40 * δ < ρ ^ 2) :
    let W := birthCompactVFA1 ρ δ 4 (by norm_num)
    let c_top : ℝ := ρ ^ 2 + 7 * δ
    ∃ r_top r_0 : ℝ,
      0 < r_top ∧ r_top < ρ ∧ 0 < r_0 ∧
      (∀ y ∈ Metric.ball (localBirth23_p3 δ) (2 * r_0),
        localBirth23Fun ρ δ y < c_top - δ ∧ birthRPerpSq y < ρ ^ 2) ∧
      (∀ y ∈ Metric.ball (localBirth23_p3 δ) (2 * r_0), ∀ T : ℝ, 0 ≤ T →
        localBirth23Fun ρ δ (W.flow T y) = c_top →
        (W.flow T y) 0 ^ 2 + (W.flow T y) 1 ^ 2 < r_top ^ 2 / 100 ∧
        r_top ^ 2 / 2 < (W.flow T y) 3 ^ 2 + (W.flow T y) 4 ^ 2 ∧
        (W.flow T y) 3 ^ 2 + (W.flow T y) 4 ^ 2 < 3 * ρ ^ 2 / 2) := by
  intro W c_top
  let F1 : Euc5 → ℝ := localBirth23Fun ρ δ
  let X1 : Euc5 → Euc5 := birthGradVF ρ δ
  let p3 : Euc5 := localBirth23_p3 δ
  have hF1_cd : ContDiff ℝ ∞ F1 := contDiff_localBirth23Fun ρ δ
  have hcb := localBirth23Fun_crit_bounds hρ hδ
  have hρ_sq_small : ρ ^ 2 < 1 / 4000 := by nlinarith
  have hδ_small : δ < 1 / 100000 := by nlinarith
  have hsp2_lt_p3 : F1 (localBirth23_p2 δ) < F1 p3 := hcb.2.1
  have hp3_hi : F1 p3 ≤ 3 * δ / 4 := hcb.2.2
  have hc_top_gt_p3 : F1 p3 + 2 * δ < c_top := by dsimp [c_top]; linarith
  have hF1_eq_y2_of_ge : ∀ z : Euc5, ρ ^ 2 + 2 * δ ≤ z 2 → F1 z = z 2 := fun z hz =>
    localBirth23Fun_eq_proj2_of_out hρ hδ (Or.inr (by rw [abs_of_nonneg (by linarith [sq_nonneg ρ, hδ])]; exact hz))
  have hF1_eq_y2_of_F1_ge : ∀ z : Euc5, ρ ^ 2 + 6 * δ ≤ F1 z → F1 z = z 2 ∧ ρ ^ 2 + 2 * δ ≤ z 2 := fun z hz => by
    have hd := (abs_le.mp (abs_localBirth23Fun_sub_proj2_le_A1 (ρ := ρ) hδ z)).2
    have hy2 : ρ ^ 2 + 2 * δ ≤ z 2 := by linarith
    exact ⟨hF1_eq_y2_of_ge z hy2, hy2⟩
  have hF1_mon : ∀ y, Monotone (fun t => F1 (W.flow t y)) :=
    monotone_localBirth23Fun_flow hρ hδ hM hsmall
  have hcont_rp : Continuous birthRPerpSq := by
    have hc : ∀ i : Fin 5, Continuous (fun x : Euc5 => x i) := fun i =>
      (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
    exact ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)
  have hcont_xs : Continuous birthXShift := by
    have hc : ∀ i : Fin 5, Continuous (fun x : Euc5 => x i) := fun i =>
      (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
    exact ((hc 2).add (((hc 0).pow 2).add ((hc 1).pow 2))).sub (((hc 3).pow 2).add ((hc 4).pow 2))
  let q_u : Euc5 := mkEuc5 0 0 (-(3 * δ / 4) + ρ ^ 2 / 9) (ρ / 3) 0
  have hqu_val : F1 q_u = F1 p3 + ρ ^ 2 / 9 := by
    have hrp : birthRPerpSq q_u = ρ ^ 2 / 9 := by simp [birthRPerpSq, q_u]; ring
    have hxs : birthXShift q_u = -(3 * δ / 4) := by simp [birthXShift, q_u]; ring
    have hrp3 : birthRPerpSq p3 = 0 := by simp [birthRPerpSq, p3, localBirth23_p3]
    have hxs3 : birthXShift p3 = -(3 * δ / 4) := by simp [birthXShift, p3, localBirth23_p3]
    change localBirth23Fun ρ δ q_u = localBirth23Fun ρ δ p3 + ρ ^ 2 / 9
    unfold localBirth23Fun
    rw [hrp, hrp3, hxs, hxs3, birthRadBump_one_of_le hρ (by nlinarith),
      birthRadBump_one_of_le hρ (by positivity)]
    simp only [q_u, p3, localBirth23_p3, mkEuc5_two, one_mul]; ring
  obtain ⟨T_u, hTu_nn, hTu_y2, _, hTu_bd⟩ := exists_birth_hit_ctop_above_p3 hρ hρ_small hδ hM hsmall hδρ
    (z := q_u) (by linarith [sq_pos_of_pos hρ]) (by linarith)
    (by have : birthRPerpSq q_u = ρ ^ 2 / 9 := by simp [birthRPerpSq, q_u]; ring
        nlinarith [sq_pos_of_pos hρ])
  have hqu_symm : ∀ s : ℝ, W.flow s q_u 0 = 0 ∧ W.flow s q_u 1 = 0 ∧ W.flow s q_u 4 = 0 := fun s => by
    have h01 : W.flow s q_u = refl01A1 (W.flow s q_u) := by
      rw [← birthCompactVFA1_flow_refl01]
      congr 1; apply euc5_ext <;> simp [q_u, refl01A1]
    have h4 : W.flow s q_u = refl4A1 (W.flow s q_u) := by
      rw [← birthCompactVFA1_flow_refl4]
      congr 1; apply euc5_ext <;> simp [q_u, refl4A1]
    have c0 := congrArg (fun z : Euc5 => z 0) h01
    have c1 := congrArg (fun z : Euc5 => z 1) h01
    have c4 := congrArg (fun z : Euc5 => z 4) h4
    simp only [refl01A1, refl4A1, mkEuc5_zero, mkEuc5_one, mkEuc5_four] at c0 c1 c4
    exact ⟨by linarith, by linarith, by linarith⟩
  let r_top : ℝ := (W.flow T_u q_u) 3
  have hr_top_pos : 0 < r_top := by
    by_contra hle; push Not at hle
    have hcont3 : Continuous (fun s => (W.flow s q_u) 3) :=
      (EuclideanSpace.proj (3 : Fin 5) : Euc5 →L[ℝ] ℝ).continuous.comp
        (W.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const))
    have h0 : (W.flow 0 q_u) 3 = ρ / 3 := by simp [W.flow_zero, q_u]
    obtain ⟨s₁, _, hs₁⟩ := intermediate_value_Icc' hTu_nn hcont3.continuousOn ⟨hle, by linarith⟩
    have hsym : refl34 (W.flow s₁ q_u) = W.flow s₁ q_u := by
      have h014 := hqu_symm s₁
      apply euc5_ext <;> simp [refl34, h014.1, h014.2.1, h014.2.2, hs₁]
    have hback : refl34 q_u = q_u := by
      have h1 := birthCompactVFA1_flow_refl34 ρ δ 4 (by norm_num) (-s₁) (W.flow s₁ q_u)
      rw [hsym, W.flow_add, neg_add_cancel, W.flow_zero] at h1
      exact h1.symm
    have h3 := congrArg (fun z : Euc5 => z 3) hback
    simp only [refl34, q_u, mkEuc5_three] at h3
    linarith
  have hr_top_lt : r_top < ρ := by
    have hrp := (hTu_bd T_u ⟨hTu_nn, le_rfl⟩).1
    have h014 := hqu_symm T_u
    have hsq : birthRPerpSq (W.flow T_u q_u) = r_top ^ 2 := by
      simp [birthRPerpSq, r_top, h014.1, h014.2.1, h014.2.2]
    rw [hsq] at hrp
    nlinarith
  let G_top : Set Euc5 := {x : Euc5 |
    x 0 ^ 2 + x 1 ^ 2 < r_top ^ 2 / 100 ∧
    r_top ^ 2 / 2 < x 3 ^ 2 + x 4 ^ 2 ∧
    x 3 ^ 2 + x 4 ^ 2 < 3 * ρ ^ 2 / 2 ∧
    |x 2 - c_top| < δ / 2}
  have hG_top_open : IsOpen G_top := by
    have hc : ∀ i : Fin 5, Continuous (fun x : Euc5 => x i) := fun i =>
      (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
    have h01 : Continuous (fun x : Euc5 => x 0 ^ 2 + x 1 ^ 2) := ((hc 0).pow 2).add ((hc 1).pow 2)
    have h34 : Continuous (fun x : Euc5 => x 3 ^ 2 + x 4 ^ 2) := ((hc 3).pow 2).add ((hc 4).pow 2)
    have h2 : Continuous (fun x : Euc5 => |x 2 - c_top|) := ((hc 2).sub continuous_const).abs
    exact (isOpen_lt h01 continuous_const).inter
      ((isOpen_lt continuous_const h34).inter
        ((isOpen_lt h34 continuous_const).inter (isOpen_lt h2 continuous_const)))
  let circ : ℝ → Euc5 := fun θ => rot34A1 θ q_u
  have hcirc_cont : Continuous circ := by
    have hpi : Continuous (fun θ : ℝ => ![q_u 0, q_u 1, q_u 2,
        Real.cos θ * q_u 3 - Real.sin θ * q_u 4, Real.sin θ * q_u 3 + Real.cos θ * q_u 4]) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
      · exact (Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const)
      · exact (Real.continuous_sin.mul continuous_const).add (Real.continuous_cos.mul continuous_const)
    exact ((WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv).continuous.comp hpi
  let C_u : Set Euc5 := circ '' Set.Icc 0 (2 * Real.pi)
  have hCu_cpt : IsCompact C_u := isCompact_Icc.image hcirc_cont
  have hCu_sub : C_u ⊆ (W.flow T_u) ⁻¹' G_top := by
    rintro _ ⟨θ, _, rfl⟩
    change W.flow T_u (rot34A1 θ q_u) ∈ G_top
    rw [birthCompactVFA1_flow_rot34]
    have h014 := hqu_symm T_u
    have hcs := Real.sin_sq_add_cos_sq θ
    have h0_eq : (rot34A1 θ (W.flow T_u q_u)) 0 = 0 := by simp [rot34A1, h014.1]
    have h1_eq : (rot34A1 θ (W.flow T_u q_u)) 1 = 0 := by simp [rot34A1, h014.2.1]
    have h2_eq : (rot34A1 θ (W.flow T_u q_u)) 2 = c_top := by simpa [rot34A1, W, c_top] using hTu_y2
    have h3_eq : (rot34A1 θ (W.flow T_u q_u)) 3 = Real.cos θ * r_top := by simp [rot34A1, r_top, h014.2.2]
    have h4_eq : (rot34A1 θ (W.flow T_u q_u)) 4 = Real.sin θ * r_top := by simp [rot34A1, r_top, h014.2.2]
    have h34_sq : (rot34A1 θ (W.flow T_u q_u)) 3 ^ 2 + (rot34A1 θ (W.flow T_u q_u)) 4 ^ 2 = r_top ^ 2 := by
      rw [h3_eq, h4_eq]; nlinarith only [hcs]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h0_eq, h1_eq]; norm_num; positivity
    · rw [h34_sq]; nlinarith only [sq_pos_of_pos hr_top_pos]
    · rw [h34_sq]; nlinarith only [hr_top_pos, hr_top_lt, hρ]
    · rw [h2_eq, sub_self, abs_zero]; positivity
  obtain ⟨η₁_raw, hη₁_raw_pos, hη₁_sub⟩ :=
    hCu_cpt.exists_thickening_subset_open (hG_top_open.preimage (W.flow_continuous T_u)) hCu_sub
  let η₁ : ℝ := min η₁_raw 1
  have hη₁_pos : 0 < η₁ := lt_min hη₁_raw_pos zero_lt_one
  have hη₁_le1 : η₁ ≤ 1 := min_le_right _ _
  have hη₁_mem : ∀ z : Euc5, (∃ w ∈ C_u, ‖z - w‖ < η₁) → W.flow T_u z ∈ G_top := by
    rintro z ⟨w, hw, hzw⟩
    apply hη₁_sub
    rw [Metric.mem_thickening_iff]
    exact ⟨w, hw, by rw [dist_eq_norm]; exact hzw.trans_le (min_le_left _ _)⟩
  let O3 : Set Euc5 := {y : Euc5 |
    F1 y < c_top - δ ∧
    y 0 ^ 2 + y 1 ^ 2 < min (η₁ ^ 2 / 16) (ρ ^ 2 / 16) ∧
    y 3 ^ 2 + y 4 ^ 2 < ρ ^ 2 / 9 ∧
    |birthXShift y + 3 * δ / 4| < min (η₁ / 4) (δ / 8)}
  have hO3_open : IsOpen O3 := by
    have hc : ∀ i : Fin 5, Continuous (fun x : Euc5 => x i) := fun i =>
      (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
    exact (isOpen_lt hF1_cd.continuous continuous_const).inter
      ((isOpen_lt (((hc 0).pow 2).add ((hc 1).pow 2)) continuous_const).inter
        ((isOpen_lt (((hc 3).pow 2).add ((hc 4).pow 2)) continuous_const).inter
          (isOpen_lt (hcont_xs.add continuous_const).abs continuous_const)))
  have hp3_O3 : p3 ∈ O3 := by
    refine ⟨by linarith [hc_top_gt_p3], ?_, ?_, ?_⟩
    · have h0 : p3 0 = 0 := by simp [p3, localBirth23_p3]
      have h1 : p3 1 = 0 := by simp [p3, localBirth23_p3]
      rw [h0, h1]; norm_num; exact ⟨by positivity, by positivity⟩
    · have h3 : p3 3 = 0 := by simp [p3, localBirth23_p3]
      have h4 : p3 4 = 0 := by simp [p3, localBirth23_p3]
      rw [h3, h4]; norm_num; positivity
    · have : birthXShift p3 + 3 * δ / 4 = 0 := by simp [birthXShift, p3, localBirth23_p3]
      rw [this, abs_zero]; exact lt_min (by positivity : (0 : ℝ) < _) (by positivity : (0 : ℝ) < _)
  obtain ⟨r3_raw, hr3_raw_pos, hr3_sub⟩ := Metric.isOpen_iff.mp hO3_open p3 hp3_O3
  let r_0 : ℝ := r3_raw / 2
  have hr0_pos : 0 < r_0 := half_pos hr3_raw_pos
  have hball_O3 : Metric.ball p3 (2 * r_0) ⊆ O3 := by
    have hEq : 2 * r_0 = r3_raw := by dsimp [r_0]; ring
    rw [hEq]; exact hr3_sub
  refine ⟨r_top, r_0, hr_top_pos, hr_top_lt, hr0_pos, ?_, ?_⟩
  · intro y hy
    have hO3 := hball_O3 hy
    exact ⟨hO3.1, by unfold birthRPerpSq; linarith [hO3.2.1, min_le_right (η₁ ^ 2 / 16) (ρ ^ 2 / 16), hO3.2.2.1]⟩
  · intro y hy T hT hFT
    have hyO3 := hball_O3 hy
    have h34_pos : 0 < y 3 ^ 2 + y 4 ^ 2 :=
      birth_p3_exit_pos_34_A1 hρ hρ_small hδ hM hsmall hδρ
        (lt_of_lt_of_le hyO3.2.1 (min_le_right _ _))
        (lt_of_lt_of_le hyO3.2.2.2 (min_le_right _ _)) hT hFT
    -- Now `0 < y 3 ^ 2 + y 4 ^ 2 < ρ ^ 2 / 9`. Define exact closed-form time `t₁ > 0`!
    let t₁ : ℝ := (1 / 4 : ℝ) * Real.log ((ρ ^ 2 / 9) / (y 3 ^ 2 + y 4 ^ 2))
    let z₁ := W.flow t₁ y
    obtain ⟨ht1_pos, hw_t1, hz1_34, hz1_01⟩ :=
      birth_p3_exit_inner_t1_A1 hρ hρ_small hδ hδρ hyO3.2.1 h34_pos hyO3.2.2.1 hyO3.2.2.2
    -- Find `θ ∈ [0, 2π]` such that `(cos θ * (ρ/3), sin θ * (ρ/3)) = (z₁ 3, z₁ 4)`.
    have hθ_ex : ∃ θ ∈ Set.Icc 0 (2 * Real.pi),
        Real.cos θ * (ρ / 3) = z₁ 3 ∧ Real.sin θ * (ρ / 3) = z₁ 4 := by
      let c : ℂ := ⟨z₁ 3 / (ρ / 3), z₁ 4 / (ρ / 3)⟩
      have hc_norm : ‖c‖ = 1 := by
        rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
        change (z₁ 3 / (ρ / 3)) * (z₁ 3 / (ρ / 3)) + (z₁ 4 / (ρ / 3)) * (z₁ 4 / (ρ / 3)) = 1
        have hρ3 : (ρ / 3) ≠ 0 := by positivity
        field_simp [hρ3]
        nlinarith only [hz1_34]
      let θ₀ := Complex.arg c
      have hcos : Real.cos θ₀ = z₁ 3 / (ρ / 3) := by
        have h := Complex.cos_arg (show c ≠ 0 by intro h0; rw [h0, norm_zero] at hc_norm; norm_num at hc_norm)
        rw [hc_norm, div_one] at h; exact h
      have hsin : Real.sin θ₀ = z₁ 4 / (ρ / 3) := by
        have h := Complex.sin_arg c
        rw [hc_norm, div_one] at h; exact h
      have harg_bds := Complex.neg_pi_lt_arg c
      have harg_le := Complex.arg_le_pi c
      by_cases hnn : 0 ≤ θ₀
      · refine ⟨θ₀, ⟨hnn, by linarith [Real.pi_pos]⟩, ?_, ?_⟩
        · rw [hcos, div_mul_cancel₀ _ (by positivity)]
        · rw [hsin, div_mul_cancel₀ _ (by positivity)]
      · push Not at hnn
        refine ⟨θ₀ + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_, ?_⟩
        · rw [Real.cos_add_two_pi, hcos, div_mul_cancel₀ _ (by positivity)]
        · rw [Real.sin_add_two_pi, hsin, div_mul_cancel₀ _ (by positivity)]
    obtain ⟨θ, hθ_Icc, hθ_cos, hθ_sin⟩ := hθ_ex
    have hz1_near : ‖z₁ - circ θ‖ < η₁ := by
      have hsq : ‖z₁ - circ θ‖ ^ 2 < η₁ ^ 2 := by
        rw [norm_sq_euc5]
        have h0 : (z₁ - circ θ) 0 = z₁ 0 := by simp [circ, rot34A1, q_u]
        have h1 : (z₁ - circ θ) 1 = z₁ 1 := by simp [circ, rot34A1, q_u]
        have h3 : (z₁ - circ θ) 3 = 0 := by
          simp only [PiLp.sub_apply, circ, rot34A1, q_u, mkEuc5_three, mkEuc5_four, mul_zero, sub_zero]
          linarith [hθ_cos]
        have h4 : (z₁ - circ θ) 4 = 0 := by
          simp only [PiLp.sub_apply, circ, rot34A1, q_u, mkEuc5_three, mkEuc5_four, mul_zero, add_zero]
          linarith [hθ_sin]
        have h2 : (z₁ - circ θ) 2 = (birthXShift z₁ + 3 * δ / 4) - (z₁ 0 ^ 2 + z₁ 1 ^ 2) := by
          have hc2 : (circ θ) 2 = -(3 * δ / 4) + ρ ^ 2 / 9 := by simp [circ, rot34A1, q_u]
          have hxs_z1 : z₁ 2 = birthXShift z₁ - (z₁ 0 ^ 2 + z₁ 1 ^ 2) + (z₁ 3 ^ 2 + z₁ 4 ^ 2) := by
            unfold birthXShift; ring
          change z₁ 2 - (circ θ) 2 = _
          rw [hc2, hxs_z1, hz1_34]; ring
        rw [h0, h1, h2, h3, h4]
        have h2_abs : |(birthXShift z₁ + 3 * δ / 4) - (z₁ 0 ^ 2 + z₁ 1 ^ 2)| < η₁ / 2 := by
          rw [abs_lt]
          have hwt := abs_lt.mp hw_t1
          have h01_le : z₁ 0 ^ 2 + z₁ 1 ^ 2 < η₁ / 16 := by nlinarith only [hz1_01, hη₁_pos, hη₁_le1]
          constructor <;> linarith only [hwt.1, hwt.2, h01_le, sq_nonneg (z₁ 0), sq_nonneg (z₁ 1), hη₁_pos]
        have h2_sq : ((birthXShift z₁ + 3 * δ / 4) - (z₁ 0 ^ 2 + z₁ 1 ^ 2)) ^ 2 < (η₁ / 2) ^ 2 := by
          have h2a := abs_lt.mp h2_abs; nlinarith only [h2a.1, h2a.2]
        nlinarith only [hz1_01, h2_sq, sq_pos_of_pos hη₁_pos]
      nlinarith only [hsq, norm_nonneg (z₁ - circ θ), hη₁_pos]
    have hz_end_G : W.flow T_u z₁ ∈ G_top := hη₁_mem z₁ ⟨circ θ, ⟨θ, hθ_Icc, rfl⟩, hz1_near⟩
    let z_end := W.flow T_u z₁
    let Δt : ℝ := c_top - z_end 2
    have hΔt_abs : |Δt| < δ / 2 := by
      have : |z_end 2 - c_top| < δ / 2 := hz_end_G.2.2.2
      rwa [abs_sub_comm] at this
    have hz_end_rp : birthRPerpSq z_end < 2 * ρ ^ 2 := by
      unfold birthRPerpSq; nlinarith only [hz_end_G.1, hz_end_G.2.2.1, hr_top_pos, hr_top_lt, hρ]
    have hvert_Δ := birthCompactVFA1_flow_vertical hρ hδ (by norm_num : (0 : ℝ) < 4)
      (z := z_end) (a := min 0 Δt) (b := max 0 Δt) (min_le_left _ _) (le_max_left _ _) (fun τ hτ => by
        have hy2_eq : (z_end + τ • mkEuc5 0 0 1 0 0) 2 = z_end 2 + τ := by simp
        have hy2_ge : ρ ^ 2 + 2 * δ ≤ (z_end + τ • mkEuc5 0 0 1 0 0) 2 := by
          rw [hy2_eq]; have hdt := abs_lt.mp hΔt_abs
          have hτ_lo : -δ / 2 ≤ τ := by
            rcases le_total 0 Δt with h | h
            · linarith only [hτ.1, min_eq_left h, hδ]
            · linarith only [hτ.1, min_eq_right h, hdt.1]
          have hΔ_def : Δt = c_top - z_end 2 := rfl
          have hct_def : c_top = ρ ^ 2 + 7 * δ := rfl
          linarith only [hdt.1, hdt.2, hτ_lo, hΔ_def, hct_def, hδ]
        have hy2_le1 : |(z_end + τ • mkEuc5 0 0 1 0 0) 2| ≤ 1 := by
          rw [hy2_eq, abs_le]; have hdt := abs_lt.mp hΔt_abs
          have hτ_hi : τ ≤ δ / 2 := by
            rcases le_total 0 Δt with h | h
            · linarith only [hτ.2, max_eq_right h, hdt.2]
            · linarith only [hτ.2, max_eq_left h, hδ]
          have hτ_lo : -δ / 2 ≤ τ := by
            rcases le_total 0 Δt with h | h
            · linarith only [hτ.1, min_eq_left h, hδ]
            · linarith only [hτ.1, min_eq_right h, hdt.1]
          have hΔ_def : Δt = c_top - z_end 2 := rfl
          have hct_def : c_top = ρ ^ 2 + 7 * δ := rfl
          constructor <;> linarith only [hdt.1, hdt.2, hτ_hi, hτ_lo, hΔ_def, hct_def, hρ_sq_small, hδ_small, sq_nonneg ρ, hδ]
        have hrp_eq : birthRPerpSq (z_end + τ • mkEuc5 0 0 1 0 0) = birthRPerpSq z_end := by
          simp [birthRPerpSq]
        refine ⟨Or.inr (by rw [abs_of_nonneg (by linarith only [hy2_ge, sq_nonneg ρ, hδ])]; exact hy2_ge), ?_⟩
        exact (norm_le_of_rp_and_y2 (by positivity) zero_le_one
          (show birthRPerpSq (z_end + τ • mkEuc5 0 0 1 0 0) ≤ (2 * ρ) ^ 2 by rw [hrp_eq]; nlinarith only [hz_end_rp, sq_nonneg ρ]) hy2_le1).trans
          (by linarith only [hρ_small]))
      Δt ⟨min_le_right _ _, le_max_right _ _⟩
    let T_star : ℝ := t₁ + T_u + Δt
    have hTstar_eq : W.flow T_star y = z_end + Δt • mkEuc5 0 0 1 0 0 := by
      have h1 : W.flow T_star y = W.flow Δt z_end := by
        dsimp only [T_star, z_end, z₁]; rw [W.flow_add, W.flow_add]; congr 1; ring
      rw [h1, hvert_Δ]
    have hTstar_y2 : (W.flow T_star y) 2 = c_top := by
      rw [hTstar_eq]; simp [Δt]
    have hTstar_F1 : F1 (W.flow T_star y) = c_top := by
      rw [hF1_eq_y2_of_ge _ (by rw [hTstar_y2]; dsimp [c_top]; linarith), hTstar_y2]
    -- Show `T = T_star`: since `F1` is strictly increasing around `c_top` (in fact on `F1 ≥ ρ² + 6δ`),
    -- `F1 (W.flow T y) = c_top = F1 (W.flow T_star y)` forces `T = T_star`!
    have hT_eq_Tstar : T = T_star := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hconst : ∀ s ∈ Set.Icc T T_star, F1 (W.flow s y) = c_top := fun s hs =>
          le_antisymm (hTstar_F1 ▸ hF1_mon y hs.2) (hFT ▸ hF1_mon y hs.1)
        have hd0 : deriv (fun s => F1 (W.flow s y)) T = 0 := by
          have hpos_d : ∀ s ∈ Set.Ioo T T_star, HasDerivAt (fun u => F1 (W.flow u y)) 0 s := fun s hs => by
            have hev : (fun u => F1 (W.flow u y)) =ᶠ[𝓝 s] fun _ => c_top := by
              filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu; exact hconst u ⟨hu.1.le, hu.2.le⟩
            exact (hasDerivAt_const s c_top).congr_of_eventuallyEq hev
          obtain ⟨s₀, hs₀⟩ := exists_between hlt
          have h1 := (hpos_d s₀ hs₀).unique (hasDerivAt_localBirth23Fun_flow y s₀)
          have hy2_s0 := hF1_eq_y2_of_F1_ge (W.flow s₀ y) (by rw [hconst s₀ ⟨hs₀.1.le, hs₀.2.le⟩]; dsimp [c_top]; linarith)
          have hnorm_s0 : ‖W.flow s₀ y‖ ≤ 4 := by
            have hrp0 : birthRPerpSq y < ρ ^ 2 := by
              unfold birthRPerpSq; linarith [hyO3.2.1, min_le_right (η₁ ^ 2 / 16) (ρ ^ 2 / 16), hyO3.2.2.1]
            have hTstar_nn : 0 ≤ T_star := by
              by_contra hneg; push Not at hneg
              have hle := hF1_mon y hneg.le; rw [W.flow_zero, hTstar_F1] at hle; linarith [hyO3.1]
            have hy2_bd : ∀ u ∈ Set.Icc 0 T_star, |(W.flow u y) 2| ≤ 2 := fun u hu => by
              have hlo : F1 y ≤ F1 (W.flow u y) := by simpa [W.flow_zero] using hF1_mon y hu.1
              have hhi : F1 (W.flow u y) ≤ c_top := hTstar_F1 ▸ hF1_mon y hu.2
              have hd := abs_le.mp (abs_localBirth23Fun_sub_proj2_le_A1 (ρ := ρ) hδ (W.flow u y))
              have hF1_y_lo : -(12 * δ) ≤ F1 y := by
                have hd0 := abs_le.mp (abs_localBirth23Fun_sub_proj2_le_A1 (ρ := ρ) hδ y)
                have hy20 : -(ρ ^ 2 + 2 * δ) ≤ y 2 := by
                  have hxs := abs_lt.mp (lt_of_lt_of_le hyO3.2.2.2 (min_le_right _ _))
                  unfold birthXShift at hxs; linarith [hyO3.2.1, min_le_right (η₁ ^ 2 / 16) (ρ ^ 2 / 16),
                    sq_nonneg (y 3), sq_nonneg (y 4)]
                linarith [hρ_sq_small, hδ_small]
              rw [abs_le]; constructor <;> linarith [hρ_sq_small, hδ_small]
            have hrp_s0 := birthRPerpSq_lt_of_flow hρ (by linarith) hδ hrp0 hTstar_nn hy2_bd s₀
              ⟨hT.trans hs₀.1.le, hs₀.2.le⟩
            exact (norm_le_of_rp_and_y2 hρ.le (by norm_num) hrp_s0.le (hy2_bd s₀ ⟨hT.trans hs₀.1.le, hs₀.2.le⟩)).trans
              (by linarith)
          have hpos_val : 0 < fderiv ℝ F1 (W.flow s₀ y) (W.V (W.flow s₀ y)) := by
            change 0 < fderiv ℝ F1 _ (radCutA1 4 _ • X1 _)
            rw [radCutA1_one (by norm_num) hnorm_s0, one_smul]
            refine (fderiv_localBirth23Fun_birthGradVF_nonneg_and_pos_iff hρ hδ hM hsmall _).2.mpr ?_
            have hF_s0 : F1 (W.flow s₀ y) = c_top := hconst s₀ ⟨hs₀.1.le, hs₀.2.le⟩
            exact ⟨fun h => by rw [h] at hF_s0; linarith [hsp2_lt_p3, hc_top_gt_p3],
              fun h => by rw [h] at hF_s0; linarith [hc_top_gt_p3]⟩
          linarith
        linarith
      · have hconst : ∀ s ∈ Set.Icc T_star T, F1 (W.flow s y) = c_top := fun s hs =>
          le_antisymm (hFT ▸ hF1_mon y hs.2) (hTstar_F1 ▸ hF1_mon y hs.1)
        obtain ⟨s₀, hs₀⟩ := exists_between hgt
        have hev : (fun u => F1 (W.flow u y)) =ᶠ[𝓝 s₀] fun _ => c_top := by
          filter_upwards [isOpen_Ioo.mem_nhds hs₀] with u hu; exact hconst u ⟨hu.1.le, hu.2.le⟩
        have h1 := ((hasDerivAt_const s₀ c_top).congr_of_eventuallyEq hev).unique (hasDerivAt_localBirth23Fun_flow y s₀)
        have hrp0 : birthRPerpSq y < ρ ^ 2 := by
          unfold birthRPerpSq; linarith [hyO3.2.1, min_le_right (η₁ ^ 2 / 16) (ρ ^ 2 / 16), hyO3.2.2.1]
        have hy2_bd : ∀ u ∈ Set.Icc 0 T, |(W.flow u y) 2| ≤ 2 := fun u hu => by
          have hlo : F1 y ≤ F1 (W.flow u y) := by simpa [W.flow_zero] using hF1_mon y hu.1
          have hhi : F1 (W.flow u y) ≤ c_top := hFT ▸ hF1_mon y hu.2
          have hd := abs_le.mp (abs_localBirth23Fun_sub_proj2_le_A1 (ρ := ρ) hδ (W.flow u y))
          have hF1_y_lo : -(12 * δ) ≤ F1 y := by
            have hd0 := abs_le.mp (abs_localBirth23Fun_sub_proj2_le_A1 (ρ := ρ) hδ y)
            have hy20 : -(ρ ^ 2 + 2 * δ) ≤ y 2 := by
              have hxs := abs_lt.mp (lt_of_lt_of_le hyO3.2.2.2 (min_le_right _ _))
              unfold birthXShift at hxs; linarith [hyO3.2.1, min_le_right (η₁ ^ 2 / 16) (ρ ^ 2 / 16),
                sq_nonneg (y 3), sq_nonneg (y 4)]
            linarith [hρ_sq_small, hδ_small]
          rw [abs_le]; constructor <;> linarith [hρ_sq_small, hδ_small]
        have hTstar_nn : 0 ≤ T_star := by
          by_contra hneg; push Not at hneg
          have hle := hF1_mon y hneg.le; rw [W.flow_zero, hTstar_F1] at hle; linarith [hyO3.1]
        have hrp_s0 := birthRPerpSq_lt_of_flow hρ (by linarith) hδ hrp0 hT hy2_bd s₀
          ⟨hTstar_nn.trans hs₀.1.le, hs₀.2.le⟩
        have hnorm_s0 : ‖W.flow s₀ y‖ ≤ 4 :=
          (norm_le_of_rp_and_y2 hρ.le (by norm_num) hrp_s0.le (hy2_bd s₀ ⟨hTstar_nn.trans hs₀.1.le, hs₀.2.le⟩)).trans
            (by linarith)
        have hpos_val : 0 < fderiv ℝ F1 (W.flow s₀ y) (W.V (W.flow s₀ y)) := by
          change 0 < fderiv ℝ F1 _ (radCutA1 4 _ • X1 _)
          rw [radCutA1_one (by norm_num) hnorm_s0, one_smul]
          refine (fderiv_localBirth23Fun_birthGradVF_nonneg_and_pos_iff hρ hδ hM hsmall _).2.mpr ?_
          have hF_s0 : F1 (W.flow s₀ y) = c_top := hconst s₀ ⟨hs₀.1.le, hs₀.2.le⟩
          exact ⟨fun h => by rw [h] at hF_s0; linarith [hsp2_lt_p3, hc_top_gt_p3],
            fun h => by rw [h] at hF_s0; linarith [hc_top_gt_p3]⟩
        linarith
    rw [hT_eq_Tstar, hTstar_eq]
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkEuc5_zero, mkEuc5_one,
      mkEuc5_three, mkEuc5_four, mul_zero, add_zero] using ⟨hz_end_G.1, hz_end_G.2.1, hz_end_G.2.2.1⟩

/-- Helper 3a: backward invariance and convergence `W.flow t q_pert → p₂` as `t → -∞`. -/
private lemma birth_qpert_bwd_tendsto_A1 {ρ δ s_pert : ℝ}
    (hρ : 0 < ρ) (hρ_small : ρ < 1 / 64) (hδ : 0 < δ) (hδρ : 40 * δ < ρ ^ 2)
    (hs_pert_pos : 0 < s_pert) (hs_sq_le : s_pert ^ 2 ≤ δ / 8) (hs_le_ρ4 : s_pert ≤ ρ / 4) :
    let W := birthCompactVFA1 ρ δ 4 (by norm_num)
    let q_pert : Euc5 := mkEuc5 0 0 (2 * δ) s_pert 0
    (∀ t : ℝ, t ≤ 0 →
      birthRPerpSq (W.flow t q_pert) ≤ s_pert ^ 2 ∧
      3 * δ / 4 < birthXShift (W.flow t q_pert) ∧ birthXShift (W.flow t q_pert) ≤ 2 * δ - s_pert ^ 2 ∧
      W.flow t q_pert 3 = s_pert * Real.exp (2 * t) ∧
      |(W.flow t q_pert) 2| ≤ 2 * δ ∧ ‖W.flow t q_pert‖ ≤ 1) ∧
    Tendsto (fun t => W.flow t q_pert) atBot (𝓝 (localBirth23_p2 δ)) := by
  intro W q_pert
  let p2 : Euc5 := localBirth23_p2 δ
  have hρ_sq_small : ρ ^ 2 < 1 / 4000 := by nlinarith only [hρ, hρ_small]
  have hδ_small : δ < 1 / 100000 := by nlinarith only [hδ, hδρ, hρ_sq_small]
  have hcont_rp : Continuous birthRPerpSq := by
    have hc : ∀ i : Fin 5, Continuous (fun x : Euc5 => x i) := fun i =>
      (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
    exact ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)
  have hcont_xs : Continuous birthXShift := by
    have hc : ∀ i : Fin 5, Continuous (fun x : Euc5 => x i) := fun i =>
      (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
    exact ((hc 2).add (((hc 0).pow 2).add ((hc 1).pow 2))).sub (((hc 3).pow 2).add ((hc 4).pow 2))
  have hqpert_symm : ∀ t : ℝ, W.flow t q_pert 0 = 0 ∧ W.flow t q_pert 1 = 0 ∧ W.flow t q_pert 4 = 0 := fun t => by
    have h01 : W.flow t q_pert = refl01A1 (W.flow t q_pert) := by
      rw [← birthCompactVFA1_flow_refl01]; congr 1; apply euc5_ext <;> simp [q_pert, refl01A1]
    have h4 : W.flow t q_pert = refl4A1 (W.flow t q_pert) := by
      rw [← birthCompactVFA1_flow_refl4]; congr 1; apply euc5_ext <;> simp [q_pert, refl4A1]
    have c0 := congrArg (fun z : Euc5 => z 0) h01
    have c1 := congrArg (fun z : Euc5 => z 1) h01
    have c4 := congrArg (fun z : Euc5 => z 4) h4
    simp only [refl01A1, refl4A1, mkEuc5_zero, mkEuc5_one, mkEuc5_four] at c0 c1 c4
    exact ⟨by linarith only [c0], by linarith only [c1], by linarith only [c4]⟩
  have hqpert_bwd : ∀ t : ℝ, t ≤ 0 →
      birthRPerpSq (W.flow t q_pert) ≤ s_pert ^ 2 ∧
      3 * δ / 4 < birthXShift (W.flow t q_pert) ∧ birthXShift (W.flow t q_pert) ≤ 2 * δ - s_pert ^ 2 ∧
      W.flow t q_pert 3 = s_pert * Real.exp (2 * t) ∧
      |(W.flow t q_pert) 2| ≤ 2 * δ ∧ ‖W.flow t q_pert‖ ≤ 1 := by
    intro t ht
    let BadB : Set ℝ := {s ∈ Set.Icc t 0 |
      ρ ^ 2 / 4 ≤ birthRPerpSq (W.flow s q_pert) ∨
      ρ ^ 2 / 2 + 2 * δ ≤ |(W.flow s q_pert) 2| ∨
      birthXShift (W.flow s q_pert) ≤ 3 * δ / 4 ∨
      2 * δ ≤ birthXShift (W.flow s q_pert) ∨
      4 ≤ ‖W.flow s q_pert‖}
    have hBadB_empty : BadB = ∅ := by
      by_contra hne
      have hne' : BadB.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
      have hfl_c : Continuous (fun s => W.flow s q_pert) :=
        W.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const)
      have hBad_cl : IsClosed BadB := isClosed_Icc.inter
        ((isClosed_Ici.preimage (hcont_rp.comp hfl_c)).union
          ((isClosed_Ici.preimage (((EuclideanSpace.proj (2 : Fin 5) : Euc5 →L[ℝ] ℝ).continuous.comp hfl_c).abs)).union
            ((isClosed_Iic.preimage (hcont_xs.comp hfl_c)).union
              ((isClosed_Ici.preimage (hcont_xs.comp hfl_c)).union
                (isClosed_Ici.preimage hfl_c.norm)))))
      let s₁ := sSup BadB
      have hs₁_mem : s₁ ∈ BadB := hBad_cl.csSup_mem hne' ⟨0, fun _ h => h.1.2⟩
      have hin_s1 : ∀ s ∈ Set.Icc s₁ 0,
          birthRPerpSq (W.flow s q_pert) ≤ ρ ^ 2 / 4 ∧ |(W.flow s q_pert) 2| ≤ ρ ^ 2 / 2 + 2 * δ ∧
          3 * δ / 4 ≤ birthXShift (W.flow s q_pert) ∧ birthXShift (W.flow s q_pert) ≤ 2 * δ ∧
          ‖W.flow s q_pert‖ ≤ 4 := by
        have hlt_s1 : ∀ s, s₁ < s → s ≤ 0 →
            birthRPerpSq (W.flow s q_pert) < ρ ^ 2 / 4 ∧ |(W.flow s q_pert) 2| < ρ ^ 2 / 2 + 2 * δ ∧
            3 * δ / 4 < birthXShift (W.flow s q_pert) ∧ birthXShift (W.flow s q_pert) < 2 * δ ∧
            ‖W.flow s q_pert‖ < 4 := by
          intro s hslt hs0; by_contra hnot; push Not at hnot
          have hmem : s ∈ BadB := by
            refine ⟨⟨hs₁_mem.1.1.trans hslt.le, hs0⟩, ?_⟩
            by_cases h1 : ρ ^ 2 / 4 ≤ birthRPerpSq (W.flow s q_pert)
            · exact Or.inl h1
            · by_cases h2 : ρ ^ 2 / 2 + 2 * δ ≤ |(W.flow s q_pert) 2|
              · exact Or.inr (Or.inl h2)
              · by_cases h3 : birthXShift (W.flow s q_pert) ≤ 3 * δ / 4
                · exact Or.inr (Or.inr (Or.inl h3))
                · by_cases h4 : 2 * δ ≤ birthXShift (W.flow s q_pert)
                  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (hnot (lt_of_not_ge h1) (lt_of_not_ge h2)
                      (lt_of_not_ge h3) (lt_of_not_ge h4)))))
          exact not_le_of_gt hslt (le_csSup ⟨0, fun _ h => h.1.2⟩ hmem)
        intro s hs
        rcases eq_or_lt_of_le hs.1 with rfl | hgt
        · rcases eq_or_lt_of_le hs₁_mem.1.2 with hs1_0 | hs1_neg
          · rw [hs1_0, W.flow_zero]
            have hrp0 : birthRPerpSq q_pert = s_pert ^ 2 := by simp [birthRPerpSq, q_pert]
            have hxs0 : birthXShift q_pert = 2 * δ - s_pert ^ 2 := by simp [birthXShift, q_pert]
            have hy20 : |q_pert 2| = 2 * δ := by simp [q_pert, abs_of_pos hδ]
            have hnorm0 : ‖q_pert‖ ≤ 4 := (norm_le_of_rp_and_y2 (by positivity) (by positivity)
              (show birthRPerpSq q_pert ≤ (ρ / 4) ^ 2 by rw [hrp0]; nlinarith only [hs_le_ρ4, hs_pert_pos, hρ])
              hy20.le).trans (by linarith only [hρ_small, hδ_small])
            exact ⟨by rw [hrp0]; nlinarith only [hs_le_ρ4, hs_pert_pos, hρ],
              by rw [hy20]; linarith only [sq_pos_of_pos hρ],
              by rw [hxs0]; linarith only [hs_sq_le, hδ],
              by rw [hxs0]; linarith only [sq_pos_of_pos hs_pert_pos], hnorm0⟩
          · have hseq : Tendsto (fun n : ℕ => s₁ + (-s₁) / ((n : ℝ) + 2)) atTop (𝓝 s₁) := by
              have h1 : Tendsto (fun n : ℕ => (-s₁) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              simpa using tendsto_const_nhds.add h1
            have hgt_n : ∀ n : ℕ, s₁ < s₁ + (-s₁) / ((n : ℝ) + 2) ∧ s₁ + (-s₁) / ((n : ℝ) + 2) ≤ 0 := fun n => by
              have hpos : (0 : ℝ) < (-s₁) / ((n : ℝ) + 2) := div_pos (by linarith only [hs1_neg]) (by positivity)
              have hlt1 : (-s₁) / ((n : ℝ) + 2) < -s₁ := by
                rw [div_lt_iff₀ (by positivity)]
                have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
                nlinarith only [hs1_neg, hgt1]
              exact ⟨by linarith only [hpos], by linarith only [hlt1]⟩
            refine ⟨le_of_tendsto ((hcont_rp.comp hfl_c).continuousAt.tendsto.comp hseq)
                (Eventually.of_forall fun n => (hlt_s1 _ (hgt_n n).1 (hgt_n n).2).1.le),
              le_of_tendsto ((((EuclideanSpace.proj (2 : Fin 5) : Euc5 →L[ℝ] ℝ).continuous.comp hfl_c).abs).continuousAt.tendsto.comp hseq)
                (Eventually.of_forall fun n => (hlt_s1 _ (hgt_n n).1 (hgt_n n).2).2.1.le),
              ge_of_tendsto ((hcont_xs.comp hfl_c).continuousAt.tendsto.comp hseq)
                (Eventually.of_forall fun n => (hlt_s1 _ (hgt_n n).1 (hgt_n n).2).2.2.1.le),
              le_of_tendsto ((hcont_xs.comp hfl_c).continuousAt.tendsto.comp hseq)
                (Eventually.of_forall fun n => (hlt_s1 _ (hgt_n n).1 (hgt_n n).2).2.2.2.1.le),
              le_of_tendsto (hfl_c.norm.continuousAt.tendsto.comp hseq)
                (Eventually.of_forall fun n => (hlt_s1 _ (hgt_n n).1 (hgt_n n).2).2.2.2.2.le)⟩
        · have h := hlt_s1 s hgt hs.2; exact ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.1.le, h.2.2.2.2.le⟩
      have hexp := birthInnerVF_exp_coords_on_Icc hρ hδ hs₁_mem.1.2 le_rfl
        (fun s hs => ⟨(hin_s1 s hs).1, (hin_s1 s hs).2.1, (hin_s1 s hs).2.2.2.2⟩) s₁ ⟨le_rfl, hs₁_mem.1.2⟩
      have hw_mono : MonotoneOn (fun s => birthXShift (W.flow s q_pert)) (Set.Icc s₁ 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc s₁ 0)
          ((hcont_xs.comp (W.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn)
          (fun s hs => (birthInnerVF_coord_derivs hρ hδ (hin_s1 s (interior_subset hs)).1
            (hin_s1 s (interior_subset hs)).2.1 (hin_s1 s (interior_subset hs)).2.2.2.2).2.2.2.2.differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hs' := interior_subset hs
            rw [(birthInnerVF_coord_derivs hρ hδ (hin_s1 s hs').1 (hin_s1 s hs').2.1
              (hin_s1 s hs').2.2.2.2).2.2.2.2.deriv]
            rcases eq_or_lt_of_le (hin_s1 s hs').2.2.1 with hEq | hlt
            · rw [← hEq, show 3 * δ / 4 / δ = 3 / 4 by field_simp [hδ.ne']]
              rw [(one_add_birthDerivShift_eq_zero_iff (3 / 4)).mpr (Or.inr rfl)]
            · exact (one_add_birthDerivShift_pos_of_gt_A1 (by rw [lt_div_iff₀ hδ]; linarith only [hlt])).le)
      have hw_le_0 : birthXShift (W.flow s₁ q_pert) ≤ 2 * δ - s_pert ^ 2 := by
        have h1 := hw_mono ⟨le_rfl, hs₁_mem.1.2⟩ ⟨hs₁_mem.1.2, le_rfl⟩ hs₁_mem.1.2
        simpa [W.flow_zero, birthXShift, q_pert] using h1
      have hw_gt : 3 * δ / 4 < birthXShift (W.flow s₁ q_pert) := by
        by_contra hle; push Not at hle
        have hEq : birthXShift (W.flow s₁ q_pert) = 3 * δ / 4 :=
          le_antisymm hle (hin_s1 s₁ ⟨le_rfl, hs₁_mem.1.2⟩).2.2.1
        have hg_cd : ContDiff ℝ 1 (fun u : ℝ => 1 + birthDerivShift (u / δ)) :=
          (contDiff_const.add (contDiff_birthDerivShift.comp (contDiff_id.div_const δ))).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
        obtain ⟨u_m, _, hu_m⟩ := (isCompact_Icc (a := 3 * δ / 4) (b := 2 * δ)).exists_isMaxOn
          ⟨2 * δ, by linarith only [hδ], le_rfl⟩ (hg_cd.continuous_deriv (by simp)).abs.continuousOn
        let L : ℝ := |deriv (fun u : ℝ => 1 + birthDerivShift (u / δ)) u_m| + 1
        have hL_pos : 0 < L := by positivity
        have hlip : ∀ u ∈ Set.Icc (3 * δ / 4) (2 * δ), 1 + birthDerivShift (u / δ) ≤ L * (u - 3 * δ / 4) := by
          intro u hu
          rcases eq_or_lt_of_le hu.1 with rfl | hlt
          · rw [show 3 * δ / 4 / δ = 3 / 4 by field_simp [hδ.ne'],
              (one_add_birthDerivShift_eq_zero_iff (3 / 4)).mpr (Or.inr rfl)]; ring_nf; exact le_rfl
          · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun v : ℝ => 1 + birthDerivShift (v / δ)) hlt
              hg_cd.continuous.continuousOn (fun v _ => (hg_cd.differentiable (by simp) v).differentiableWithinAt)
            have h0v : 1 + birthDerivShift ((3 * δ / 4) / δ) = 0 := by
              rw [show 3 * δ / 4 / δ = 3 / 4 by field_simp [hδ.ne']]
              exact (one_add_birthDerivShift_eq_zero_iff (3 / 4)).mpr (Or.inr rfl)
            rw [h0v, sub_zero] at hslope
            have hmax : |deriv (fun v : ℝ => 1 + birthDerivShift (v / δ)) ξ| ≤
                |deriv (fun v : ℝ => 1 + birthDerivShift (v / δ)) u_m| :=
              hu_m ⟨hξ.1.le, hξ.2.le.trans hu.2⟩
            have hder_le : deriv (fun v : ℝ => 1 + birthDerivShift (v / δ)) ξ ≤ L :=
              le_trans (le_abs_self _) (by dsimp [L]; linarith only [hmax])
            have hmul := mul_le_mul_of_nonneg_right (hslope ▸ hder_le) (sub_pos.mpr hlt).le
            rwa [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul
        have hanti : AntitoneOn (fun s => (birthXShift (W.flow s q_pert) - 3 * δ / 4) * Real.exp (-L * s))
            (Set.Icc s₁ 0) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc s₁ 0) ?_ ?_ ?_
          · exact (((hcont_xs.comp (W.contDiff_flow_joint.continuous.comp
              (continuous_id.prodMk continuous_const))).sub continuous_const).mul
              (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
          · intro s hs
            have hdw := (birthInnerVF_coord_derivs hρ hδ (hin_s1 s (interior_subset hs)).1
              (hin_s1 s (interior_subset hs)).2.1 (hin_s1 s (interior_subset hs)).2.2.2.2).2.2.2.2
            have hexp_d : HasDerivAt (fun u => Real.exp (-L * u)) (Real.exp (-L * s) * (-L)) s := by
              have h1 := (Real.hasDerivAt_exp (-L * s)).comp s ((hasDerivAt_id' s).const_mul (-L))
              simpa [Function.comp_def] using h1
            exact ((hdw.sub_const _).mul hexp_d).differentiableAt.differentiableWithinAt
          · intro s hs
            have hs' := interior_subset hs
            have hdw := (birthInnerVF_coord_derivs hρ hδ (hin_s1 s hs').1 (hin_s1 s hs').2.1
              (hin_s1 s hs').2.2.2.2).2.2.2.2
            have hexp_d : HasDerivAt (fun u => Real.exp (-L * u)) (Real.exp (-L * s) * (-L)) s := by
              have h1 := (Real.hasDerivAt_exp (-L * s)).comp s ((hasDerivAt_id' s).const_mul (-L))
              simpa [Function.comp_def] using h1
            have hd_prod : HasDerivAt (fun τ => (birthXShift (W.flow τ q_pert) - 3 * δ / 4) * Real.exp (-L * τ))
                ((1 + birthDerivShift (birthXShift (W.flow s q_pert) / δ)) * Real.exp (-L * s) +
                  (birthXShift (W.flow s q_pert) - 3 * δ / 4) * (Real.exp (-L * s) * -L)) s :=
              (hdw.sub_const _).mul hexp_d
            rw [hd_prod.deriv]
            have hle_lip := hlip _ ⟨(hin_s1 s hs').2.2.1, (hin_s1 s hs').2.2.2.1⟩
            nlinarith only [hle_lip, Real.exp_pos (-L * s)]
        have hcomp := hanti ⟨le_rfl, hs₁_mem.1.2⟩ ⟨hs₁_mem.1.2, le_rfl⟩ hs₁_mem.1.2
        dsimp only at hcomp
        rw [hEq, sub_self, zero_mul, W.flow_zero, mul_zero, Real.exp_zero, mul_one] at hcomp
        have h0_xs : birthXShift q_pert = 2 * δ - s_pert ^ 2 := by simp [birthXShift, q_pert]
        linarith only [hcomp, h0_xs, hs_sq_le, hδ]
      have hexp3_le : Real.exp (2 * s₁) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs₁_mem.1.2])
      have hrp_s1 : birthRPerpSq (W.flow s₁ q_pert) ≤ s_pert ^ 2 := by
        unfold birthRPerpSq
        rw [hexp.1, hexp.2.1, hexp.2.2.1, hexp.2.2.2]
        simp only [q_pert, mkEuc5_zero, mkEuc5_one, mkEuc5_three, mkEuc5_four, zero_mul, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add]
        have he2 : Real.exp (2 * s₁) ^ 2 ≤ 1 := by nlinarith only [hexp3_le, Real.exp_pos (2 * s₁)]
        nlinarith only [he2, sq_nonneg s_pert]
      have hy2_s1 : |(W.flow s₁ q_pert) 2| ≤ 2 * δ := by
        have hxs_def : (W.flow s₁ q_pert) 2 = birthXShift (W.flow s₁ q_pert) + (W.flow s₁ q_pert) 3 ^ 2 := by
          have h014 := hqpert_symm s₁; unfold birthXShift; rw [h014.1, h014.2.1, h014.2.2]; ring
        have h3sq : (W.flow s₁ q_pert) 3 ^ 2 ≤ s_pert ^ 2 := by
          have : birthRPerpSq (W.flow s₁ q_pert) = (W.flow s₁ q_pert) 3 ^ 2 := by
            have h014 := hqpert_symm s₁; unfold birthRPerpSq; rw [h014.1, h014.2.1, h014.2.2]; ring
          linarith only [this, hrp_s1]
        rw [hxs_def, abs_le]; constructor <;> linarith only [hw_gt, hw_le_0, h3sq, sq_nonneg ((W.flow s₁ q_pert) 3), hs_sq_le, hδ]
      have hnorm_s1 : ‖W.flow s₁ q_pert‖ < 4 := (norm_le_of_rp_and_y2 (by positivity) (by positivity)
        hrp_s1 hy2_s1).trans_lt (by linarith only [hs_le_ρ4, hρ_small, hδ_small])
      rcases hs₁_mem.2 with h1 | h2 | h3 | h4 | h5
      · nlinarith only [h1, hrp_s1, hs_pert_pos, hs_le_ρ4, hρ]
      · linarith only [h2, hy2_s1, sq_pos_of_pos hρ]
      · linarith only [h3, hw_gt]
      · linarith only [h4, hw_le_0, sq_pos_of_pos hs_pert_pos]
      · linarith only [h5, hnorm_s1]
    have hin_t : ∀ s ∈ Set.Icc t 0,
        birthRPerpSq (W.flow s q_pert) < ρ ^ 2 / 4 ∧ |(W.flow s q_pert) 2| < ρ ^ 2 / 2 + 2 * δ ∧
        3 * δ / 4 < birthXShift (W.flow s q_pert) ∧ birthXShift (W.flow s q_pert) < 2 * δ ∧
        ‖W.flow s q_pert‖ < 4 := fun s hs => by
      have hnot : s ∉ BadB := by rw [hBadB_empty]; exact id
      refine ⟨lt_of_not_ge fun h => hnot ⟨hs, Or.inl h⟩,
        lt_of_not_ge fun h => hnot ⟨hs, Or.inr (Or.inl h)⟩,
        lt_of_not_ge fun h => hnot ⟨hs, Or.inr (Or.inr (Or.inl h))⟩,
        lt_of_not_ge fun h => hnot ⟨hs, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩,
        lt_of_not_ge fun h => hnot ⟨hs, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩⟩
    have hexp_t := birthInnerVF_exp_coords_on_Icc hρ hδ ht le_rfl
      (fun s hs => ⟨(hin_t s hs).1.le, (hin_t s hs).2.1.le, (hin_t s hs).2.2.2.2.le⟩) t ⟨le_rfl, ht⟩
    have hw_mono : MonotoneOn (fun s => birthXShift (W.flow s q_pert)) (Set.Icc t 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t 0)
        ((hcont_xs.comp (W.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn)
        (fun s hs => (birthInnerVF_coord_derivs hρ hδ (hin_t s (interior_subset hs)).1.le
          (hin_t s (interior_subset hs)).2.1.le (hin_t s (interior_subset hs)).2.2.2.2.le).2.2.2.2.differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' := interior_subset hs
          rw [(birthInnerVF_coord_derivs hρ hδ (hin_t s hs').1.le (hin_t s hs').2.1.le
            (hin_t s hs').2.2.2.2.le).2.2.2.2.deriv]
          exact (one_add_birthDerivShift_pos_of_gt_A1 (by rw [lt_div_iff₀ hδ]; linarith only [(hin_t s hs').2.2.1])).le)
    have hw_le_0 : birthXShift (W.flow t q_pert) ≤ 2 * δ - s_pert ^ 2 := by
      simpa [W.flow_zero, birthXShift, q_pert] using hw_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    have h3_eq : W.flow t q_pert 3 = s_pert * Real.exp (2 * t) := by
      simpa [q_pert] using hexp_t.2.2.1
    have hrp_t : birthRPerpSq (W.flow t q_pert) ≤ s_pert ^ 2 := by
      have h014 := hqpert_symm t
      have hEq : birthRPerpSq (W.flow t q_pert) = (s_pert * Real.exp (2 * t)) ^ 2 := by
        unfold birthRPerpSq; rw [h014.1, h014.2.1, h014.2.2, h3_eq]; ring
      rw [hEq]
      have he2 : Real.exp (2 * t) ^ 2 ≤ 1 := by
        have hexp_le := Real.exp_le_one_iff.mpr (by linarith only [ht] : 2 * t ≤ 0)
        nlinarith only [hexp_le, Real.exp_pos (2 * t)]
      nlinarith only [he2, sq_nonneg s_pert]
    have hy2_t : |(W.flow t q_pert) 2| ≤ 2 * δ := by
      have hxs_def : (W.flow t q_pert) 2 = birthXShift (W.flow t q_pert) + (W.flow t q_pert) 3 ^ 2 := by
        have h014 := hqpert_symm t; unfold birthXShift; rw [h014.1, h014.2.1, h014.2.2]; ring
      have h3sq : (W.flow t q_pert) 3 ^ 2 ≤ s_pert ^ 2 := by
        have : birthRPerpSq (W.flow t q_pert) = (W.flow t q_pert) 3 ^ 2 := by
          have h014 := hqpert_symm t; unfold birthRPerpSq; rw [h014.1, h014.2.1, h014.2.2]; ring
        linarith only [this, hrp_t]
      rw [hxs_def, abs_le]; constructor <;> linarith only [(hin_t t ⟨le_rfl, ht⟩).2.2.1, hw_le_0, h3sq, sq_nonneg ((W.flow t q_pert) 3), hs_sq_le, hδ]
    exact ⟨hrp_t, (hin_t t ⟨le_rfl, ht⟩).2.2.1, hw_le_0, h3_eq, hy2_t,
      (norm_le_of_rp_and_y2 hs_pert_pos.le (by positivity) hrp_t hy2_t).trans
        (by linarith only [hs_le_ρ4, hρ_small, hδ_small])⟩
  refine ⟨hqpert_bwd, ?_⟩
  have hw_tend : Tendsto (fun t => birthXShift (W.flow t q_pert)) atBot (𝓝 (3 * δ / 4)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_atBot]
    let ε' := min ε (δ / 8)
    have hε'_pos : 0 < ε' := lt_min hε (by positivity)
    have hcont_g : Continuous (fun u : ℝ => 1 + birthDerivShift (u / δ)) :=
      continuous_const.add (contDiff_birthDerivShift.continuous.comp (continuous_id.div_const δ))
    obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_Icc (a := 3 * δ / 4 + ε' / 2) (b := 2 * δ)).exists_isMinOn
      ⟨2 * δ, by linarith only [min_le_right ε (δ / 8), hδ], le_rfl⟩ hcont_g.continuousOn
    let m := 1 + birthDerivShift (u₀ / δ)
    have hm_pos : 0 < m := one_add_birthDerivShift_pos_of_gt_A1 (by rw [lt_div_iff₀ hδ]; linarith only [hu₀.1, hε'_pos])
    refine ⟨-((2 * δ) / m + 1), fun t ht => ?_⟩
    have ht_neg : t ≤ 0 := by have : 0 < (2 * δ) / m := div_pos (by positivity) hm_pos; linarith only [this, ht]
    have hbd_t := hqpert_bwd t ht_neg
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hbd_t.2.1)]
    by_contra hge; push Not at hge
    have hge_all : ∀ s ∈ Set.Icc t 0, 3 * δ / 4 + ε' / 2 ≤ birthXShift (W.flow s q_pert) := by
      intro s hs
      have hw_mono : MonotoneOn (fun u => birthXShift (W.flow u q_pert)) (Set.Icc t 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc t 0)
          ((hcont_xs.comp (W.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn)
          (fun u hu => by
            have hb := hqpert_bwd u (interior_subset hu).2
            exact (birthInnerVF_coord_derivs hρ hδ
              (hb.1.trans (by nlinarith only [hs_pert_pos, hs_le_ρ4, hρ]))
              (hb.2.2.2.2.1.trans (by linarith only [sq_pos_of_pos hρ])) (hb.2.2.2.2.2.trans (by norm_num))).2.2.2.2.differentiableAt.differentiableWithinAt)
          (fun u hu => by
            have hb := hqpert_bwd u (interior_subset hu).2
            rw [(birthInnerVF_coord_derivs hρ hδ
              (hb.1.trans (by nlinarith only [hs_pert_pos, hs_le_ρ4, hρ]))
              (hb.2.2.2.2.1.trans (by linarith only [sq_pos_of_pos hρ])) (hb.2.2.2.2.2.trans (by norm_num))).2.2.2.2.deriv]
            exact (one_add_birthDerivShift_pos_of_gt_A1 (by rw [lt_div_iff₀ hδ]; linarith only [hb.2.1])).le)
      have hle := hw_mono ⟨le_rfl, ht_neg⟩ hs hs.1
      have : ε' ≤ ε := min_le_left _ _
      linarith only [hle, this, hbd_t.2.1, hge, hε'_pos]
    have ht_lt0 : t < 0 := by have : 0 < (2 * δ) / m := div_pos (by positivity) hm_pos; linarith only [this, ht]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => birthXShift (W.flow s q_pert))
      (fun s => 1 + birthDerivShift (birthXShift (W.flow s q_pert) / δ)) ht_lt0
      ((hcont_xs.comp (W.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn)
      (fun s hs => by
        have hb := hqpert_bwd s hs.2.le
        exact (birthInnerVF_coord_derivs hρ hδ
          (hb.1.trans (by nlinarith only [hs_pert_pos, hs_le_ρ4, hρ]))
          (hb.2.2.2.2.1.trans (by linarith only [sq_pos_of_pos hρ])) (hb.2.2.2.2.2.trans (by norm_num))).2.2.2.2)
    have hc_m : m ≤ 1 + birthDerivShift (birthXShift (W.flow c q_pert) / δ) :=
      hmin ⟨hge_all c ⟨hc.1.le, hc.2.le⟩, (hqpert_bwd c hc.2.le).2.2.1.trans (by nlinarith only [sq_nonneg s_pert])⟩
    rw [hslope] at hc_m
    have hmul := (le_div_iff₀ (sub_pos.mpr ht_lt0)).mp hc_m
    rw [W.flow_zero] at hmul
    have h0_xs : birthXShift q_pert = 2 * δ - s_pert ^ 2 := by simp [birthXShift, q_pert]
    have hm_t : m * (0 - t) ≥ 2 * δ + m := by
      have : -t ≥ (2 * δ) / m + 1 := by linarith only [ht]
      have h1 := mul_le_mul_of_nonneg_left this hm_pos.le
      have h2 : m * ((2 * δ) / m + 1) = 2 * δ + m := by field_simp [hm_pos.ne']
      linarith only [h1, h2]
    linarith only [hmul, h0_xs, hm_t, hbd_t.2.1, sq_nonneg s_pert, hm_pos, hδ]
  have h3_tend : Tendsto (fun t => W.flow t q_pert 3) atBot (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => s_pert * Real.exp (2 * t)) atBot (𝓝 0) := by
      have h2 : Tendsto (fun t : ℝ => 2 * t) atBot atBot := by
        rw [Filter.tendsto_atBot_atBot]; intro b; exact ⟨b / 2, fun t ht => by linarith only [ht]⟩
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h2)
    exact h1.congr' (Filter.eventually_le_atBot 0 |>.mono fun t ht => (hqpert_bwd t ht).2.2.2.1.symm)
  have h2_tend : Tendsto (fun t => W.flow t q_pert 2) atBot (𝓝 (3 * δ / 4)) := by
    have heq : (fun t => W.flow t q_pert 2) = fun t => birthXShift (W.flow t q_pert) + (W.flow t q_pert 3) ^ 2 := by
      ext t; have h014 := hqpert_symm t; unfold birthXShift; rw [h014.1, h014.2.1, h014.2.2]; ring
    rw [heq]
    simpa using hw_tend.add (h3_tend.pow 2)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h2_ev := (Metric.tendsto_nhds.mp h2_tend) (ε / 2) (half_pos hε)
  have h3_ev := (Metric.tendsto_nhds.mp h3_tend) (ε / 2) (half_pos hε)
  filter_upwards [h2_ev, h3_ev] with t ht2 ht3
  rw [dist_eq_norm]
  have h014 := hqpert_symm t
  have hsq : ‖W.flow t q_pert - p2‖ ^ 2 = (W.flow t q_pert 2 - 3 * δ / 4) ^ 2 + (W.flow t q_pert 3) ^ 2 := by
    rw [norm_sq_euc5]; simp [p2, localBirth23_p2, h014.1, h014.2.1, h014.2.2]
  rw [Real.dist_eq] at ht2 ht3; rw [sub_zero] at ht3
  have h2sq : (W.flow t q_pert 2 - 3 * δ / 4) ^ 2 < (ε / 2) ^ 2 := by
    have ht2' := abs_lt.mp ht2; nlinarith only [ht2'.1, ht2'.2]
  have h3sq : (W.flow t q_pert 3) ^ 2 < (ε / 2) ^ 2 := by
    have ht3' := abs_lt.mp ht3; nlinarith only [ht3'.1, ht3'.2]
  nlinarith only [hsq, h2sq, h3sq, norm_nonneg (W.flow t q_pert - p2), hε]

/-- Helper 3: two unstable rays `γ_pos`, `γ_neg` of `p₂` exiting at `(0, 0, ρ² + 7δ, ±r_out, 0)`
with `0 < r_out < r_top / 4`. -/
private lemma exists_birth_p2_unstable_rays {ρ δ M r_top : ℝ}
    (hρ : 0 < ρ) (hρ_small : ρ < 1 / 64) (hδ : 0 < δ)
    (hM : ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ M)
    (hsmall : 8 * M * δ < ρ ^ 2) (hδρ : 40 * δ < ρ ^ 2)
    (hr_top_pos : 0 < r_top) (hr_top_lt : r_top < ρ) :
    let c_top : ℝ := ρ ^ 2 + 7 * δ
    ∃ (r_out : ℝ) (γ_pos γ_neg : ℝ → Euc5),
      0 < r_out ∧ r_out < r_top / 4 ∧
      γ_pos 0 = mkEuc5 0 0 c_top r_out 0 ∧
      (∀ t : ℝ, t ≤ 0 → HasDerivAt γ_pos (birthGradVF ρ δ (γ_pos t)) t) ∧
      Tendsto γ_pos atBot (𝓝 (localBirth23_p2 δ)) ∧
      γ_neg 0 = mkEuc5 0 0 c_top (-r_out) 0 ∧
      (∀ t : ℝ, t ≤ 0 → HasDerivAt γ_neg (birthGradVF ρ δ (γ_neg t)) t) ∧
      Tendsto γ_neg atBot (𝓝 (localBirth23_p2 δ)) := by
  intro c_top
  let F1 : Euc5 → ℝ := localBirth23Fun ρ δ
  let X1 : Euc5 → Euc5 := birthGradVF ρ δ
  let p2 : Euc5 := localBirth23_p2 δ
  let p3 : Euc5 := localBirth23_p3 δ
  let W : SmoothCompactVF 5 := birthCompactVFA1 ρ δ 4 (by norm_num)
  have hF1_cd : ContDiff ℝ ∞ F1 := contDiff_localBirth23Fun ρ δ
  have hcb := localBirth23Fun_crit_bounds hρ hδ
  have hρ_sq_small : ρ ^ 2 < 1 / 4000 := by nlinarith
  have hδ_small : δ < 1 / 100000 := by nlinarith
  have hsp2_lo : -(11 * δ / 4) ≤ F1 p2 := hcb.1
  have hp3_hi : F1 p3 ≤ 3 * δ / 4 := hcb.2.2
  have hF1_eq_y2_of_ge : ∀ z : Euc5, ρ ^ 2 + 2 * δ ≤ z 2 → F1 z = z 2 := fun z hz =>
    localBirth23Fun_eq_proj2_of_out hρ hδ (Or.inr (by rw [abs_of_nonneg (by linarith [sq_nonneg ρ, hδ])]; exact hz))
  have hF1_mon : ∀ y, Monotone (fun t => F1 (W.flow t y)) :=
    monotone_localBirth23Fun_flow hρ hδ hM hsmall
  have hcont_rp : Continuous birthRPerpSq := by
    have hc : ∀ i : Fin 5, Continuous (fun x : Euc5 => x i) := fun i =>
      (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
    exact ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)
  have hcont_xs : Continuous birthXShift := by
    have hc : ∀ i : Fin 5, Continuous (fun x : Euc5 => x i) := fun i =>
      (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
    exact ((hc 2).add (((hc 0).pow 2).add ((hc 1).pow 2))).sub (((hc 3).pow 2).add ((hc 4).pow 2))
  let q_ax : Euc5 := mkEuc5 0 0 (2 * δ) 0 0
  have hqax_val : F1 q_ax = 2 * δ := by
    have hxs : birthXShift q_ax / δ = 2 := by simp [birthXShift, q_ax]; field_simp [hδ.ne']
    change localBirth23Fun ρ δ q_ax = 2 * δ
    unfold localBirth23Fun; rw [hxs, birthDelta_zero_of_two_le le_rfl]; simp [q_ax]
  obtain ⟨T_ax, hTax_nn, hTax_y2, _, _⟩ := exists_birth_hit_ctop_above_p3 hρ hρ_small hδ hM hsmall hδρ
    (z := q_ax) (by linarith [hp3_hi]) (by linarith) (by simp [birthRPerpSq, q_ax]; positivity)
  have hqax_symm : ∀ t : ℝ, W.flow t q_ax 0 = 0 ∧ W.flow t q_ax 1 = 0 ∧ W.flow t q_ax 3 = 0 ∧ W.flow t q_ax 4 = 0 := fun t => by
    have h01 : W.flow t q_ax = refl01A1 (W.flow t q_ax) := by
      rw [← birthCompactVFA1_flow_refl01]; congr 1; apply euc5_ext <;> simp [q_ax, refl01A1]
    have h34 : W.flow t q_ax = refl34 (W.flow t q_ax) := by
      rw [← birthCompactVFA1_flow_refl34]; congr 1; apply euc5_ext <;> simp [q_ax, refl34]
    have c0 := congrArg (fun z : Euc5 => z 0) h01
    have c1 := congrArg (fun z : Euc5 => z 1) h01
    have c3 := congrArg (fun z : Euc5 => z 3) h34
    have c4 := congrArg (fun z : Euc5 => z 4) h34
    simp only [refl01A1, refl34, mkEuc5_zero, mkEuc5_one, mkEuc5_three, mkEuc5_four] at c0 c1 c3 c4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- Pick `s_pert > 0` small enough by continuity of `W.flow T_ax` at `q_ax`.
  let G_ax : Set Euc5 := {z : Euc5 | |z 2 - c_top| < δ / 2 ∧ |z 3| < r_top / 4}
  have hGax_open : IsOpen G_ax :=
    (isOpen_lt (((EuclideanSpace.proj (2 : Fin 5) : Euc5 →L[ℝ] ℝ).continuous.sub continuous_const).abs) continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (3 : Fin 5) : Euc5 →L[ℝ] ℝ).continuous.abs) continuous_const)
  have hqax_Gax : W.flow T_ax q_ax ∈ G_ax := by
    refine ⟨by rw [hTax_y2, sub_self, abs_zero]; positivity,
      by rw [(hqax_symm T_ax).2.2.1, abs_zero]; positivity⟩
  obtain ⟨s_raw, hs_raw_pos, hs_sub⟩ := Metric.isOpen_iff.mp (hGax_open.preimage (W.flow_continuous T_ax)) q_ax hqax_Gax
  let s_pert : ℝ := min (s_raw / 2) (min (Real.sqrt (δ / 8)) (ρ / 4))
  have hs_pert_pos : 0 < s_pert := lt_min (half_pos hs_raw_pos) (lt_min (Real.sqrt_pos.mpr (by positivity)) (by positivity))
  let q_pert : Euc5 := mkEuc5 0 0 (2 * δ) s_pert 0
  have hqpert_dist : dist q_pert q_ax < s_raw := by
    rw [dist_eq_norm]
    have hsq : ‖q_pert - q_ax‖ ^ 2 = s_pert ^ 2 := by
      rw [norm_sq_euc5]; simp [q_pert, q_ax]
    have hnorm : ‖q_pert - q_ax‖ = s_pert := by nlinarith [norm_nonneg (q_pert - q_ax)]
    rw [hnorm]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hs_raw_pos)
  have hqpert_Gax : W.flow T_ax q_pert ∈ G_ax := hs_sub hqpert_dist
  have hqpert_symm : ∀ t : ℝ, W.flow t q_pert 0 = 0 ∧ W.flow t q_pert 1 = 0 ∧ W.flow t q_pert 4 = 0 := fun t => by
    have h01 : W.flow t q_pert = refl01A1 (W.flow t q_pert) := by
      rw [← birthCompactVFA1_flow_refl01]; congr 1; apply euc5_ext <;> simp [q_pert, refl01A1]
    have h4 : W.flow t q_pert = refl4A1 (W.flow t q_pert) := by
      rw [← birthCompactVFA1_flow_refl4]; congr 1; apply euc5_ext <;> simp [q_pert, refl4A1]
    have c0 := congrArg (fun z : Euc5 => z 0) h01
    have c1 := congrArg (fun z : Euc5 => z 1) h01
    have c4 := congrArg (fun z : Euc5 => z 4) h4
    simp only [refl01A1, refl4A1, mkEuc5_zero, mkEuc5_one, mkEuc5_four] at c0 c1 c4
    exact ⟨by linarith, by linarith, by linarith⟩
  let r_out : ℝ := (W.flow T_ax q_pert) 3
  have hr_out_pos : 0 < r_out := by
    by_contra hle; push Not at hle
    have hcont3 : Continuous (fun s => (W.flow s q_pert) 3) :=
      (EuclideanSpace.proj (3 : Fin 5) : Euc5 →L[ℝ] ℝ).continuous.comp
        (W.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const))
    have h0 : (W.flow 0 q_pert) 3 = s_pert := by simp [W.flow_zero, q_pert]
    obtain ⟨s₁, _, hs₁⟩ := intermediate_value_Icc' hTax_nn hcont3.continuousOn ⟨hle, by linarith⟩
    have hsym : refl34 (W.flow s₁ q_pert) = W.flow s₁ q_pert := by
      have h014 := hqpert_symm s₁; apply euc5_ext <;> simp [refl34, h014.1, h014.2.1, h014.2.2, hs₁]
    have hback : refl34 q_pert = q_pert := by
      have h1 := birthCompactVFA1_flow_refl34 ρ δ 4 (by norm_num) (-s₁) (W.flow s₁ q_pert)
      rw [hsym, W.flow_add, neg_add_cancel, W.flow_zero] at h1; exact h1.symm
    have h3 := congrArg (fun z : Euc5 => z 3) hback
    simp only [refl34, q_pert, mkEuc5_three] at h3; linarith
  have hr_out_lt : r_out < r_top / 4 := lt_of_le_of_lt (le_abs_self r_out) hqpert_Gax.2
  let Δt_ax : ℝ := c_top - (W.flow T_ax q_pert) 2
  have hΔtax_abs : |Δt_ax| < δ / 2 := by have := hqpert_Gax.1; rwa [abs_sub_comm] at this
  have hvert_ax := birthCompactVFA1_flow_vertical hρ hδ (by norm_num : (0 : ℝ) < 4)
    (z := W.flow T_ax q_pert) (a := min 0 Δt_ax) (b := max 0 Δt_ax) (min_le_left _ _) (le_max_left _ _) (fun τ hτ => by
      have hy2_eq : (W.flow T_ax q_pert + τ • mkEuc5 0 0 1 0 0) 2 = (W.flow T_ax q_pert) 2 + τ := by simp
      have hy2_ge : ρ ^ 2 + 2 * δ ≤ (W.flow T_ax q_pert + τ • mkEuc5 0 0 1 0 0) 2 := by
        rw [hy2_eq]; have := abs_lt.mp hΔtax_abs
        have hτ_lo : -δ / 2 ≤ τ := by
          rcases le_total 0 Δt_ax with h | h
          · linarith [hτ.1, min_eq_left h]
          · linarith [hτ.1, min_eq_right h]
        dsimp [c_top] at this ⊢; linarith
      have hy2_le1 : |(W.flow T_ax q_pert + τ • mkEuc5 0 0 1 0 0) 2| ≤ 1 := by
        rw [hy2_eq, abs_le]; have := abs_lt.mp hΔtax_abs
        have hτ_hi : τ ≤ δ / 2 := by
          rcases le_total 0 Δt_ax with h | h
          · linarith [hτ.2, max_eq_right h]
          · linarith [hτ.2, max_eq_left h]
        dsimp [c_top] at this ⊢; constructor <;> linarith [hρ_sq_small, hδ_small]
      have hrp_le : birthRPerpSq (W.flow T_ax q_pert + τ • mkEuc5 0 0 1 0 0) ≤ ρ ^ 2 := by
        have h014 := hqpert_symm T_ax
        have hEq : birthRPerpSq (W.flow T_ax q_pert + τ • mkEuc5 0 0 1 0 0) = r_out ^ 2 := by
          simp [birthRPerpSq, r_out, h014.1, h014.2.1, h014.2.2]
        rw [hEq]; nlinarith
      refine ⟨Or.inr (by rw [abs_of_nonneg (by linarith [sq_nonneg ρ, hδ])]; exact hy2_ge), ?_⟩
      exact (norm_le_of_rp_and_y2 hρ.le zero_le_one hrp_le hy2_le1).trans (by linarith))
    Δt_ax ⟨min_le_right _ _, le_max_right _ _⟩
  let T_s : ℝ := T_ax + Δt_ax
  have hTs_eq : W.flow T_s q_pert = mkEuc5 0 0 c_top r_out 0 := by
    have h1 : W.flow T_s q_pert = W.flow Δt_ax (W.flow T_ax q_pert) := by
      dsimp [T_s]; rw [W.flow_add]; congr 1; ring
    rw [h1, hvert_ax]
    have h014 := hqpert_symm T_ax
    apply euc5_ext <;> simp [h014.1, h014.2.1, h014.2.2, Δt_ax, r_out]
  -- Backward convergence `W.flow t q_pert → p2` as `t → -∞`!
  have hs_sq_le : s_pert ^ 2 ≤ δ / 8 := by
    have h1 : s_pert ≤ Real.sqrt (δ / 8) := le_trans (min_le_right _ _) (min_le_left _ _)
    nlinarith only [h1, hs_pert_pos, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ δ / 8)]
  have hs_le_ρ4 : s_pert ≤ ρ / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨hqpert_bwd, hqpert_tendsto⟩ :=
    birth_qpert_bwd_tendsto_A1 hρ hρ_small hδ hδρ hs_pert_pos hs_sq_le hs_le_ρ4
  -- Build `γ_pos` and `γ_neg` with `γ_pos 0 = (0, 0, c_top, r_out, 0)`!
  let γ_pos : ℝ → Euc5 := fun t => W.flow (t + T_s) q_pert
  let γ_neg : ℝ → Euc5 := fun t => refl34 (γ_pos t)
  have hγpos_0 : γ_pos 0 = mkEuc5 0 0 c_top r_out 0 := by simp [γ_pos, hTs_eq]
  have hγneg_0 : γ_neg 0 = mkEuc5 0 0 c_top (-r_out) 0 := by
    simp [γ_neg, hγpos_0, refl34]
  have hγpos_tend : Tendsto γ_pos atBot (𝓝 p2) :=
    hqpert_tendsto.comp (by rw [Filter.tendsto_atBot_atBot]; intro b; exact ⟨b - T_s, fun t ht => by linarith⟩)
  have hγneg_tend : Tendsto γ_neg atBot (𝓝 p2) := by
    have hcont : Continuous refl34 := by
      let L : Euc5 →L[ℝ] Euc5 :=
        LinearMap.toContinuousLinearMap
          ({ toFun := refl34
             map_add' := fun u v => by apply euc5_ext <;> simp [refl34] <;> ring
             map_smul' := fun r v => by apply euc5_ext <;> simp [refl34] } : Euc5 →ₗ[ℝ] Euc5)
      exact L.continuous
    have hp2_r : refl34 p2 = p2 := by apply euc5_ext <;> simp [p2, localBirth23_p2, refl34]
    rw [← hp2_r]
    exact (hcont.continuousAt.tendsto).comp hγpos_tend
  have hγpos_norm4 : ∀ t : ℝ, t ≤ 0 → ‖γ_pos t‖ ≤ 4 := fun t ht => by
    have hF_hi : F1 (γ_pos t) ≤ c_top := by
      have h1 := hF1_mon q_pert (by linarith : t + T_s ≤ T_s)
      have h2 : F1 (W.flow T_s q_pert) = c_top := by
        rw [hTs_eq, hF1_eq_y2_of_ge _ (by simp [c_top]; linarith)]; simp
      simpa [γ_pos, h2] using h1
    have hF_lo : F1 p2 ≤ F1 (γ_pos t) := by
      have hlim : Tendsto (fun s => F1 (γ_pos s)) atBot (𝓝 (F1 p2)) :=
        hF1_cd.continuous.continuousAt.tendsto.comp hγpos_tend
      exact le_of_tendsto hlim (Filter.eventually_le_atBot t |>.mono fun s hs =>
        hF1_mon q_pert (by linarith))
    have hy2_bd : ∀ u ∈ Set.Icc 0 (max 0 T_s), |(W.flow u q_pert) 2| ≤ 2 := fun u hu => by
      have hlo : F1 q_pert ≤ F1 (W.flow u q_pert) := by simpa [W.flow_zero] using hF1_mon q_pert hu.1
      have hhi : F1 (W.flow u q_pert) ≤ max (F1 q_pert) c_top := by
        rcases le_total 0 T_s with hTs0 | hTs0
        · rw [max_eq_right hTs0] at hu
          have h1 := hF1_mon q_pert hu.2
          have h2 : F1 (W.flow T_s q_pert) = c_top := by
            rw [hTs_eq, hF1_eq_y2_of_ge _ (by simp [c_top]; linarith)]; simp
          dsimp only at h1; rw [h2] at h1
          exact h1.trans (le_max_right _ _)
        · rw [max_eq_left hTs0] at hu
          have hu0 : u = 0 := le_antisymm hu.2 hu.1
          rw [hu0, W.flow_zero]; exact le_max_left _ _
      have hd := abs_le.mp (abs_localBirth23Fun_sub_proj2_le_A1 (ρ := ρ) hδ (W.flow u q_pert))
      have hFq_lo : -(4 * δ) ≤ F1 q_pert := by
        have hd0 := abs_le.mp (abs_localBirth23Fun_sub_proj2_le_A1 (ρ := ρ) hδ q_pert)
        have : q_pert 2 = 2 * δ := by simp [q_pert]
        linarith
      have hFq_hi : F1 q_pert ≤ 6 * δ := by
        have hd0 := abs_le.mp (abs_localBirth23Fun_sub_proj2_le_A1 (ρ := ρ) hδ q_pert)
        have : q_pert 2 = 2 * δ := by simp [q_pert]
        linarith
      have hmax_le : max (F1 q_pert) c_top ≤ c_top + 6 * δ := max_le (by dsimp [c_top]; linarith) (by linarith)
      rw [abs_le]; constructor <;> linarith [hρ_sq_small, hδ_small]
    by_cases hts : t + T_s ≤ 0
    · exact (hqpert_bwd (t + T_s) hts).2.2.2.2.2.trans (by norm_num)
    · push Not at hts
      have hrp_q : birthRPerpSq q_pert < ρ ^ 2 := by
        have h1 : s_pert ≤ ρ / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
        simp [birthRPerpSq, q_pert]; nlinarith
      have hmem : t + T_s ∈ Set.Icc 0 (max 0 T_s) := ⟨hts.le, (by linarith : t + T_s ≤ T_s).trans (le_max_right _ _)⟩
      have hrp_t := birthRPerpSq_lt_of_flow hρ (by linarith) hδ hrp_q (le_max_left _ _) hy2_bd (t + T_s) hmem
      exact (norm_le_of_rp_and_y2 hρ.le (by norm_num) hrp_t.le (hy2_bd (t + T_s) hmem)).trans (by linarith)
  have hγpos_deriv : ∀ t : ℝ, t ≤ 0 → HasDerivAt γ_pos (X1 (γ_pos t)) t := fun t ht => by
    have hd := (W.flow_hasDerivAt (t + T_s) q_pert).scomp t ((hasDerivAt_id' t).add_const T_s)
    simp only [one_smul] at hd
    have hW_eq : W.V (γ_pos t) = X1 (γ_pos t) := by
      change radCutA1 4 (γ_pos t) • X1 (γ_pos t) = X1 (γ_pos t)
      rw [radCutA1_one (by norm_num) (hγpos_norm4 t ht), one_smul]
    change W.V (W.flow (t + T_s) q_pert) = X1 (W.flow (t + T_s) q_pert) at hW_eq
    rwa [hW_eq] at hd
  have hγneg_deriv : ∀ t : ℝ, t ≤ 0 → HasDerivAt γ_neg (X1 (γ_neg t)) t := fun t ht => by
    let L : Euc5 →L[ℝ] Euc5 :=
      LinearMap.toContinuousLinearMap
        ({ toFun := refl34
           map_add' := fun u v => by apply euc5_ext <;> simp [refl34] <;> ring
           map_smul' := fun r v => by apply euc5_ext <;> simp [refl34] } : Euc5 →ₗ[ℝ] Euc5)
    have h1 := L.hasFDerivAt.comp_hasDerivAt t (hγpos_deriv t ht)
    change HasDerivAt γ_neg (refl34 (X1 (γ_pos t))) t at h1
    rwa [← birthGradVF_refl34] at h1
  exact ⟨r_out, γ_pos, γ_neg, hr_out_pos, hr_out_lt, hγpos_0, hγpos_deriv, hγpos_tend, hγneg_0, hγneg_deriv, hγneg_tend⟩

/-- Helper 4a: Smooth `birthGradVF`-invariant bump `ρ3` supported around the unstable tube of `p₃`,
equal to `1` near `p₃`, vanishing outside `{birthRPerpSq < 3 ρ²}` and on the clearance slab
`{y 2 ≥ c_top, y 3 ^ 2 + y 4 ^ 2 ≤ (r_top / 3) ^ 2}`. -/
private lemma exists_birth_p3_invariant_bump_A1 {ρ δ M r_top r_0 : ℝ}
    (hρ : 0 < ρ) (hρ_small : ρ < 1 / 64) (hδ : 0 < δ)
    (hM : ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ M)
    (hsmall : 8 * M * δ < ρ ^ 2) (hδρ : 40 * δ < ρ ^ 2)
    (hr_top_pos : 0 < r_top) (hr_top_lt : r_top < ρ) (hr0_pos : 0 < r_0)
    (hball_O3 : ∀ y ∈ Metric.ball (localBirth23_p3 δ) (2 * r_0),
      localBirth23Fun ρ δ y < ρ ^ 2 + 7 * δ - δ ∧ birthRPerpSq y < ρ ^ 2)
    (hball_exit_top : ∀ y ∈ Metric.ball (localBirth23_p3 δ) (2 * r_0), ∀ T : ℝ, 0 ≤ T →
      localBirth23Fun ρ δ ((birthCompactVFA1 ρ δ 4 (by norm_num)).flow T y) = ρ ^ 2 + 7 * δ →
      ((birthCompactVFA1 ρ δ 4 (by norm_num)).flow T y) 0 ^ 2 +
        ((birthCompactVFA1 ρ δ 4 (by norm_num)).flow T y) 1 ^ 2 < r_top ^ 2 / 100 ∧
      r_top ^ 2 / 2 < ((birthCompactVFA1 ρ δ 4 (by norm_num)).flow T y) 3 ^ 2 +
        ((birthCompactVFA1 ρ δ 4 (by norm_num)).flow T y) 4 ^ 2 ∧
      ((birthCompactVFA1 ρ δ 4 (by norm_num)).flow T y) 3 ^ 2 +
        ((birthCompactVFA1 ρ δ 4 (by norm_num)).flow T y) 4 ^ 2 < 3 * ρ ^ 2 / 2) :
    let s_p2 : ℝ := localBirth23Fun ρ δ (localBirth23_p2 δ)
    let a : ℝ := (s_p2 + localBirth23Fun ρ δ (localBirth23_p3 δ)) / 2
    let b : ℝ := s_p2 + 13 / 10
    ∃ ρ3 : Euc5 → ℝ,
      ContDiff ℝ ∞ ρ3 ∧
      (∀ y, ρ3 y ∈ Set.Icc (0 : ℝ) 1) ∧
      (ρ3 =ᶠ[𝓝 (localBirth23_p3 δ)] fun _ => (1 : ℝ)) ∧
      (∀ y, localBirth23Fun ρ δ y ∈ Set.Ioo a b → fderiv ℝ ρ3 y (birthGradVF ρ δ y) = 0) ∧
      (∀ y, 3 * ρ ^ 2 ≤ birthRPerpSq y → ρ3 y = 0) ∧
      (∀ y, ρ ^ 2 + 7 * δ ≤ y 2 → y 3 ^ 2 + y 4 ^ 2 ≤ (r_top / 3) ^ 2 → ρ3 y = 0) := by
  intro s_p2 a b
  let c_top : ℝ := ρ ^ 2 + 7 * δ
  let F1 : Euc5 → ℝ := localBirth23Fun ρ δ
  let X1 : Euc5 → Euc5 := birthGradVF ρ δ
  let p2 : Euc5 := localBirth23_p2 δ
  let p3 : Euc5 := localBirth23_p3 δ
  let W : SmoothCompactVF 5 := birthCompactVFA1 ρ δ 4 (by norm_num)
  have hF1_cd : ContDiff ℝ ∞ F1 := contDiff_localBirth23Fun ρ δ
  have hcb := localBirth23Fun_crit_bounds hρ hδ
  have hρ_sq_small : ρ ^ 2 < 1 / 4000 := by nlinarith only [hρ, hρ_small]
  have hδ_small : δ < 1 / 100000 := by nlinarith only [hδ, hδρ, hρ_sq_small]
  have hsp2_lo : -(11 * δ / 4) ≤ s_p2 := hcb.1
  have hsp2_lt_p3 : s_p2 < F1 p3 := hcb.2.1
  have hp3_hi : F1 p3 ≤ 3 * δ / 4 := hcb.2.2
  have hc_top_gt_p3 : F1 p3 + 2 * δ < c_top := by dsimp [c_top]; linarith only [hp3_hi, hδρ, hδ]
  have hF1_eq_y2_of_ge : ∀ z : Euc5, ρ ^ 2 + 2 * δ ≤ z 2 → F1 z = z 2 := fun z hz =>
    localBirth23Fun_eq_proj2_of_out hρ hδ (Or.inr (by rw [abs_of_nonneg (by linarith only [hz, sq_nonneg ρ, hδ])]; exact hz))
  have hX1_eq_e2_of_ge : ∀ z : Euc5, ρ ^ 2 + 2 * δ ≤ z 2 → X1 z = mkEuc5 0 0 1 0 0 := fun z hz =>
    birthGradVF_eq_e2_of_out hρ hδ (Or.inr (by rw [abs_of_nonneg (by linarith only [hz, sq_nonneg ρ, hδ])]; exact hz))
  have hF1_eq_y2_of_F1_ge : ∀ z : Euc5, ρ ^ 2 + 6 * δ ≤ F1 z → F1 z = z 2 ∧ ρ ^ 2 + 2 * δ ≤ z 2 := fun z hz => by
    have hd := (abs_le.mp (abs_localBirth23Fun_sub_proj2_le_A1 (ρ := ρ) hδ z)).2
    have hy2 : ρ ^ 2 + 2 * δ ≤ z 2 := by linarith only [hd, hz]
    exact ⟨hF1_eq_y2_of_ge z hy2, hy2⟩
  have hF1_mon : ∀ y, Monotone (fun t => F1 (W.flow t y)) :=
    monotone_localBirth23Fun_flow hρ hδ hM hsmall
  have hcont_rp : Continuous birthRPerpSq := by
    have hc : ∀ i : Fin 5, Continuous (fun x : Euc5 => x i) := fun i =>
      (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
    exact ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)
  let a_lo : ℝ := (s_p2 + a) / 2
  let b_hi : ℝ := s_p2 + 7 / 5
  have ha_bds : s_p2 < a_lo ∧ a_lo < a ∧ a < F1 p3 ∧ F1 p3 < c_top ∧
      c_top < s_p2 + 11 / 10 ∧ s_p2 + 11 / 10 < b ∧ b < b_hi := by
    refine ⟨by dsimp [a_lo, a]; linarith only [hsp2_lt_p3], by dsimp [a_lo, a]; linarith only [hsp2_lt_p3],
      by dsimp [a]; linarith only [hsp2_lt_p3], by linarith only [hc_top_gt_p3, hδ],
      by dsimp [c_top]; linarith only [hsp2_lo, hρ_sq_small, hδ_small],
      by dsimp [b]; norm_num, by dsimp [b, b_hi]; norm_num⟩
  let K_reg : Set Euc5 :=
    {y : Euc5 | birthRPerpSq y ≤ 4 * ρ ^ 2 ∧ F1 y ∈ Set.Icc a_lo b_hi} \ Metric.ball p3 r_0
  let U_reg : Set Euc5 := {y : Euc5 | 0 < fderiv ℝ F1 y (X1 y) ∧ ‖y‖ < 4}
  have hKreg_cpt : IsCompact K_reg := by
    have hcl : IsClosed K_reg :=
      ((isClosed_Iic.preimage hcont_rp).inter (isClosed_Icc.preimage hF1_cd.continuous)).sdiff Metric.isOpen_ball
    refine (isCompact_closedBall (0 : Euc5) 3).of_isClosed_subset hcl fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hy2 : |y 2| ≤ 2 := by
      have hd := abs_le.mp (abs_localBirth23Fun_sub_proj2_le_A1 (ρ := ρ) hδ y)
      have hbhi : b_hi = s_p2 + 7 / 5 := rfl
      rw [abs_le]; constructor <;> linarith only [hy.1.2.1, hy.1.2.2, ha_bds.1, hbhi, hsp2_lo, hsp2_lt_p3, hp3_hi, hδ_small, hd.1, hd.2]
    exact (norm_le_of_rp_and_y2 (by positivity) (by norm_num)
      (show birthRPerpSq y ≤ (2 * ρ) ^ 2 by nlinarith only [hy.1.1, sq_nonneg ρ]) hy2).trans (by linarith only [hρ_small])
  have hUreg_open : IsOpen U_reg := by
    have hc : Continuous (fun y : Euc5 => fderiv ℝ F1 y (X1 y)) :=
      ((hF1_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_fderiv (by simp)).clm_apply (contDiff_birthGradVF ρ δ).continuous
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt continuous_norm continuous_const)
  have hKreg_sub : K_reg ⊆ U_reg := fun y hy => by
    have hy2 : |y 2| ≤ 2 := by
      have hd := abs_le.mp (abs_localBirth23Fun_sub_proj2_le_A1 (ρ := ρ) hδ y)
      have hbhi : b_hi = s_p2 + 7 / 5 := rfl
      rw [abs_le]; constructor <;> linarith only [hy.1.2.1, hy.1.2.2, ha_bds.1, hbhi, hsp2_lo, hsp2_lt_p3, hp3_hi, hδ_small, hd.1, hd.2]
    have hnorm : ‖y‖ < 4 := (norm_le_of_rp_and_y2 (by positivity) (by norm_num)
      (show birthRPerpSq y ≤ (2 * ρ) ^ 2 by nlinarith only [hy.1.1, sq_nonneg ρ]) hy2).trans_lt (by linarith only [hρ_small])
    refine ⟨(fderiv_localBirth23Fun_birthGradVF_nonneg_and_pos_iff hρ hδ hM hsmall y).2.mpr ⟨?_, ?_⟩, hnorm⟩
    · intro h; rw [h] at hy; linarith [hy.1.2.1, ha_bds.1]
    · intro h; rw [h] at hy; exact hy.2 (Metric.mem_ball_self hr0_pos)
  obtain ⟨η, V_reg, L_supp, hVreg_open, hKreg_Vreg, hVreg_L, hL_cpt, hL_Ureg, hη_sm, hη_rng, hη_one, hη_zero⟩ :=
    exists_smooth_bump_on_compact_in_open (n := 5) hKreg_cpt hUreg_open hKreg_sub
  have hη_cd : ContDiff ℝ ∞ η := contMDiff_iff_contDiff.mp hη_sm
  have hX1_F1_cd : ContDiff ℝ ∞ (fun y : Euc5 => fderiv ℝ F1 y (X1 y)) :=
    (hF1_cd.fderiv_right (by simp)).clm_apply (contDiff_birthGradVF ρ δ)
  let denom : Euc5 → ℝ := fun y => η y * fderiv ℝ F1 y (X1 y) + (1 - η y)
  have hdenom_pos : ∀ y, 0 < denom y := fun y => by
    by_cases h0 : η y = 0
    · simp [denom, h0]
    · have hηp : 0 < η y := lt_of_le_of_ne (hη_rng y).1 (Ne.symm h0)
      have hyL : y ∈ L_supp := by by_contra hn; exact h0 (hη_zero y hn)
      dsimp [denom]; nlinarith only [(hL_Ureg hyL).1, (hη_rng y).2, hηp]
  have hdenom_cd : ContDiff ℝ ∞ denom := (hη_cd.mul hX1_F1_cd).add (contDiff_const.sub hη_cd)
  let scale : Euc5 → ℝ := fun y => η y / denom y
  have hscale_cd : ContDiff ℝ ∞ scale := hη_cd.div hdenom_cd (fun y => (hdenom_pos y).ne')
  let V_norm : SmoothCompactVF 5 :=
    { V := fun y => scale y • X1 y
      supp := L_supp
      isCompact_supp := hL_cpt
      contDiff_V := hscale_cd.smul (contDiff_birthGradVF ρ δ)
      vanish_outside := fun y hy => by simp [scale, hη_zero y hy] }
  have hVnorm_col : ∀ z ∈ V_reg, ∃ c : ℝ, 0 < c ∧ V_norm.V z = c • W.V z := fun z hz => by
    have hzL := hVreg_L hz
    have hW_eq : W.V z = X1 z := by
      change radCutA1 4 z • X1 z = X1 z
      rw [radCutA1_one (by norm_num) (hL_Ureg hzL).2.le, one_smul]
    refine ⟨scale z, ?_, by change scale z • X1 z = scale z • W.V z; rw [hW_eq]⟩
    change 0 < η z / denom z; rw [hη_one z hz]; exact div_pos zero_lt_one (hdenom_pos z)
  have hVnorm_unit : ∀ z ∈ V_reg, fderiv ℝ F1 z (V_norm.V z) = 1 := fun z hz => by
    change fderiv ℝ F1 z (scale z • X1 z) = 1
    rw [map_smul, smul_eq_mul]
    have hpos := (hL_Ureg (hVreg_L hz)).1
    simp only [scale, denom, hη_one z hz, one_mul, sub_self, add_zero]
    exact div_mul_cancel₀ _ hpos.ne'
  -- Define smooth transverse bump `β` on `{y 2 = c_top}`.
  let β : Euc5 → ℝ := fun z =>
    Real.smoothTransition ((r_top ^ 2 / 25 - (z 0 ^ 2 + z 1 ^ 2)) / (r_top ^ 2 / 50)) *
      (Real.smoothTransition (((z 3 ^ 2 + z 4 ^ 2) - r_top ^ 2 / 4) / (r_top ^ 2 / 4)) *
       Real.smoothTransition ((2 * ρ ^ 2 - (z 3 ^ 2 + z 4 ^ 2)) / (ρ ^ 2 / 2)))
  have hβ_cd : ContDiff ℝ ∞ β := by
    have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun z : Euc5 => z i) := fun i =>
      (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff
    have h01 := ((hc 0).pow 2).add ((hc 1).pow 2)
    have h34 := ((hc 3).pow 2).add ((hc 4).pow 2)
    exact (Real.smoothTransition.contDiff.comp ((contDiff_const.sub h01).div_const _)).mul
      ((Real.smoothTransition.contDiff.comp ((h34.sub contDiff_const).div_const _)).mul
        (Real.smoothTransition.contDiff.comp ((contDiff_const.sub h34).div_const _)))
  have hβ_Icc : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1 := fun z => by
    have h1 := Real.smoothTransition.nonneg ((r_top ^ 2 / 25 - (z 0 ^ 2 + z 1 ^ 2)) / (r_top ^ 2 / 50))
    have h1' := Real.smoothTransition.le_one ((r_top ^ 2 / 25 - (z 0 ^ 2 + z 1 ^ 2)) / (r_top ^ 2 / 50))
    have h2 := Real.smoothTransition.nonneg (((z 3 ^ 2 + z 4 ^ 2) - r_top ^ 2 / 4) / (r_top ^ 2 / 4))
    have h2' := Real.smoothTransition.le_one (((z 3 ^ 2 + z 4 ^ 2) - r_top ^ 2 / 4) / (r_top ^ 2 / 4))
    have h3 := Real.smoothTransition.nonneg ((2 * ρ ^ 2 - (z 3 ^ 2 + z 4 ^ 2)) / (ρ ^ 2 / 2))
    have h3' := Real.smoothTransition.le_one ((2 * ρ ^ 2 - (z 3 ^ 2 + z 4 ^ 2)) / (ρ ^ 2 / 2))
    have h23 : Real.smoothTransition (((z 3 ^ 2 + z 4 ^ 2) - r_top ^ 2 / 4) / (r_top ^ 2 / 4)) *
        Real.smoothTransition ((2 * ρ ^ 2 - (z 3 ^ 2 + z 4 ^ 2)) / (ρ ^ 2 / 2)) ≤ 1 := by
      nlinarith only [h2, h2', h3, h3']
    have h23_nn : 0 ≤ Real.smoothTransition (((z 3 ^ 2 + z 4 ^ 2) - r_top ^ 2 / 4) / (r_top ^ 2 / 4)) *
        Real.smoothTransition ((2 * ρ ^ 2 - (z 3 ^ 2 + z 4 ^ 2)) / (ρ ^ 2 / 2)) := mul_nonneg h2 h3
    refine ⟨mul_nonneg h1 h23_nn, by dsimp [β]; nlinarith only [h1, h1', h23_nn, h23]⟩
  have hβ_one : ∀ z : Euc5, z 0 ^ 2 + z 1 ^ 2 ≤ r_top ^ 2 / 50 →
      r_top ^ 2 / 2 ≤ z 3 ^ 2 + z 4 ^ 2 → z 3 ^ 2 + z 4 ^ 2 ≤ 3 * ρ ^ 2 / 2 → β z = 1 := fun z h01 h34_lo h34_hi => by
    unfold β
    have hA : (1 : ℝ) ≤ (r_top ^ 2 / 25 - (z 0 ^ 2 + z 1 ^ 2)) / (r_top ^ 2 / 50) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [h01]
    have hB : (1 : ℝ) ≤ ((z 3 ^ 2 + z 4 ^ 2) - r_top ^ 2 / 4) / (r_top ^ 2 / 4) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [h34_lo]
    have hC : (1 : ℝ) ≤ (2 * ρ ^ 2 - (z 3 ^ 2 + z 4 ^ 2)) / (ρ ^ 2 / 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [h34_hi]
    rw [Real.smoothTransition.one_of_one_le hA, Real.smoothTransition.one_of_one_le hB,
      Real.smoothTransition.one_of_one_le hC, mul_one, mul_one]
  have hβ_zero_of_34_le : ∀ z : Euc5, z 3 ^ 2 + z 4 ^ 2 ≤ r_top ^ 2 / 4 → β z = 0 := fun z h34 => by
    unfold β
    rw [Real.smoothTransition.zero_of_nonpos (x := ((z 3 ^ 2 + z 4 ^ 2) - r_top ^ 2 / 4) / (r_top ^ 2 / 4))
      (div_nonpos_of_nonpos_of_nonneg (by linarith only [h34]) (by positivity)), zero_mul, mul_zero]
  have hβ_zero_of_rp_ge : ∀ z : Euc5, 5 / 2 * ρ ^ 2 ≤ birthRPerpSq z → β z = 0 := fun z hrp => by
    by_cases h34 : 2 * ρ ^ 2 ≤ z 3 ^ 2 + z 4 ^ 2
    · unfold β
      rw [Real.smoothTransition.zero_of_nonpos (x := (2 * ρ ^ 2 - (z 3 ^ 2 + z 4 ^ 2)) / (ρ ^ 2 / 2))
        (div_nonpos_of_nonpos_of_nonneg (by linarith only [h34]) (by positivity)), mul_zero, mul_zero]
    · push Not at h34
      have h01 : r_top ^ 2 / 25 ≤ z 0 ^ 2 + z 1 ^ 2 := by
        unfold birthRPerpSq at hrp; nlinarith only [hrp, h34, hr_top_pos, hr_top_lt, hρ]
      unfold β
      rw [Real.smoothTransition.zero_of_nonpos (x := (r_top ^ 2 / 25 - (z 0 ^ 2 + z 1 ^ 2)) / (r_top ^ 2 / 50))
        (div_nonpos_of_nonpos_of_nonneg (by linarith only [h01]) (by positivity)), zero_mul]
  -- Three open sets covering `{y | F1 y ∈ Ioo a_lo b_hi}`:
  let pr : Euc5 → Euc5 := fun y => V_norm.flow (c_top - F1 y) y
  have hpr_cd : ContDiff ℝ ∞ pr := V_norm.contDiff_flow_joint.comp ((contDiff_const.sub hF1_cd).prodMk contDiff_id)
  let U_1 : Set Euc5 := {y : Euc5 | F1 y ∈ Set.Ioo a_lo b_hi ∧ ∃ t : ℝ, 0 ≤ t ∧ W.flow t y ∈ Metric.ball p3 (2 * r_0)}
  let U_flow : Set Euc5 := {y : Euc5 | F1 y ∈ Set.Ioo a_lo b_hi ∧ ∀ τ ∈ Set.uIcc 0 (c_top - F1 y), V_norm.flow τ y ∈ V_reg}
  let U_out : Set Euc5 := {y : Euc5 | F1 y ∈ Set.Ioo a_lo b_hi ∧ 5 / 2 * ρ ^ 2 < birthRPerpSq y}
  have hU1_open : IsOpen U_1 := by
    have hEq : U_1 = (F1 ⁻¹' Set.Ioo a_lo b_hi) ∩ ⋃ (t : ℝ) (_ : 0 ≤ t), (W.flow t) ⁻¹' Metric.ball p3 (2 * r_0) := by
      ext y; simp [U_1]
    rw [hEq]
    exact (isOpen_Ioo.preimage hF1_cd.continuous).inter
      (isOpen_biUnion fun t _ => Metric.isOpen_ball.preimage (W.flow_continuous t))
  have hUout_open : IsOpen U_out :=
    (isOpen_Ioo.preimage hF1_cd.continuous).inter (isOpen_lt continuous_const hcont_rp)
  have hUflow_open : IsOpen U_flow := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    let A := min 0 (c_top - F1 y)
    let B := max 0 (c_top - F1 y)
    have hO : IsOpen ((fun p : ℝ × Euc5 => V_norm.flow p.1 p.2) ⁻¹' V_reg) :=
      hVreg_open.preimage V_norm.contDiff_flow_joint.continuous
    have hslice : Set.Icc A B ×ˢ {y} ⊆ (fun p : ℝ × Euc5 => V_norm.flow p.1 p.2) ⁻¹' V_reg := by
      rintro ⟨τ, x⟩ ⟨hτ, hx⟩; dsimp only at hτ hx; rw [Set.mem_singleton_iff] at hx; subst hx
      exact hy.2 τ hτ
    obtain ⟨I, J, hI_open, hJ_open, hsubI, hsubJ, hIJ⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton hO hslice
    have hA_I : A ∈ I := hsubI ⟨le_rfl, min_le_max⟩
    have hB_I : B ∈ I := hsubI ⟨min_le_max, le_rfl⟩
    obtain ⟨δ₁, hδ₁_pos, hballA⟩ := Metric.isOpen_iff.mp hI_open A hA_I
    obtain ⟨δ₂, hδ₂_pos, hballB⟩ := Metric.isOpen_iff.mp hI_open B hB_I
    let δ_t := min δ₁ δ₂
    have hδt_pos : 0 < δ_t := lt_min hδ₁_pos hδ₂_pos
    have hIcc_I : Set.Icc (A - δ_t / 2) (B + δ_t / 2) ⊆ I := fun τ hτ => by
      by_cases h1 : τ < A
      · apply hballA; rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith only [h1])]
        have hle1 : δ_t ≤ δ₁ := min_le_left _ _; linarith only [hτ.1, h1, hle1, hδt_pos]
      · by_cases h2 : B < τ
        · apply hballB; rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith only [h2])]
          have hle2 : δ_t ≤ δ₂ := min_le_right _ _; linarith only [hτ.2, h2, hle2, hδt_pos]
        · exact hsubI ⟨not_lt.mp h1, not_lt.mp h2⟩
    have hJ_nhds : J ∈ 𝓝 y := hJ_open.mem_nhds (hsubJ rfl)
    have hF_nhds : ∀ᶠ x in 𝓝 y, F1 x ∈ Set.Ioo a_lo b_hi ∧ |F1 x - F1 y| < δ_t / 2 := by
      have h1 : ∀ᶠ x in 𝓝 y, F1 x ∈ Set.Ioo a_lo b_hi :=
        (isOpen_Ioo.preimage hF1_cd.continuous).mem_nhds hy.1
      have h2 : ∀ᶠ x in 𝓝 y, |F1 x - F1 y| < δ_t / 2 := by
        have hb := hF1_cd.continuous.continuousAt.eventually (Metric.ball_mem_nhds (F1 y) (half_pos hδt_pos))
        exact hb.mono fun x hx => by simpa [Metric.mem_ball, Real.dist_eq] using hx
      exact h1.and h2
    filter_upwards [hJ_nhds, hF_nhds] with x hxJ hxF
    refine ⟨hxF.1, fun τ hτ => ?_⟩
    have hτ_in : τ ∈ Set.Icc (A - δ_t / 2) (B + δ_t / 2) := by
      have hdiff := abs_lt.mp hxF.2
      rw [Set.mem_uIcc] at hτ
      rcases hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith only [h1, min_le_left (0 : ℝ) (c_top - F1 y), hδt_pos],
          by linarith only [h2, hdiff.1, hdiff.2, le_max_right (0 : ℝ) (c_top - F1 y)]⟩
      · exact ⟨by linarith only [h1, hdiff.1, hdiff.2, min_le_right (0 : ℝ) (c_top - F1 y)],
          by linarith only [h2, le_max_left (0 : ℝ) (c_top - F1 y), hδt_pos]⟩
    exact hIJ (show (τ, x) ∈ I ×ˢ J from ⟨hIcc_I hτ_in, hxJ⟩)
  -- Helper: on `{y | c_top ≤ F1 y}` or `{y | ρ² ≤ birthRPerpSq y}`, `V_norm` flows vertically along `e₂`!
  have hVnorm_vert_flow : ∀ (y : Euc5) (a_t b_t : ℝ), a_t ≤ 0 → 0 ≤ b_t →
      (∀ τ ∈ Set.Icc a_t b_t,
        (ρ ^ 2 ≤ birthRPerpSq (y + τ • mkEuc5 0 0 1 0 0) ∨
          ρ ^ 2 + 2 * δ ≤ (y + τ • mkEuc5 0 0 1 0 0) 2) ∧
        y + τ • mkEuc5 0 0 1 0 0 ∈ V_reg) →
      ∀ τ ∈ Set.Icc a_t b_t, V_norm.flow τ y = y + τ • mkEuc5 0 0 1 0 0 := by
    intro y a_t b_t ha_t hb_t hcond
    refine smoothCompactVF_flow_eq_on_Icc V_norm ha_t hb_t (by simp) fun τ hτ => ?_
    have hz_cond := hcond τ hτ
    let z := y + τ • mkEuc5 0 0 1 0 0
    have hX1z : X1 z = mkEuc5 0 0 1 0 0 := by
      rcases hz_cond.1 with hrp | hy2
      · exact birthGradVF_eq_e2_of_out hρ hδ (Or.inl hrp)
      · exact hX1_eq_e2_of_ge z hy2
    have hF1_d : fderiv ℝ F1 z (X1 z) = 1 := by
      have hfd := (hasFDerivAt_localBirth23Fun ρ hδ z).fderiv
      have hgrad_z : gradLocalBirth23Fun ρ δ z = mkEuc5 0 0 1 0 0 := by
        rcases hz_cond.1 with hrp | hy2
        · exact gradLocalBirth23Fun_eq_e2_of_out hρ hδ (Or.inl hrp)
        · exact gradLocalBirth23Fun_eq_e2_of_out hρ hδ (Or.inr (by rw [abs_of_nonneg (by linarith [sq_nonneg ρ, hδ])]; exact hy2))
      change fderiv ℝ (localBirth23Fun ρ δ) z (X1 z) = 1
      rw [hfd, hX1z, hgrad_z, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_five]
    have hVnorm_z : V_norm.V z = mkEuc5 0 0 1 0 0 := by
      change scale z • X1 z = mkEuc5 0 0 1 0 0
      simp only [scale, denom, hη_one z hz_cond.2, hF1_d, mul_one, sub_self, add_zero, div_one, one_smul]
      exact hX1z
    rw [hVnorm_z]
    simpa using ((hasDerivAt_id τ).smul_const (mkEuc5 0 0 1 0 0)).const_add y
  -- Overlap 1: `U_1 ∩ U_out = ∅`.
  have hU1_Uout_disj : Disjoint U_1 U_out := Set.disjoint_left.mpr fun y hy1 hyo => by
    obtain ⟨t, _, hmem⟩ := hy1.2
    have hmt_rp : birthRPerpSq (W.flow t y) < ρ ^ 2 := (hball_O3 _ hmem).2
    have hW_vert : ∀ z : Euc5, ρ ^ 2 ≤ birthRPerpSq z →
        W.V z 0 = 0 ∧ W.V z 1 = 0 ∧ W.V z 3 = 0 ∧ W.V z 4 = 0 := fun z hz => by
      have hEq : W.V z = radCutA1 4 z • mkEuc5 0 0 1 0 0 := by
        change radCutA1 4 z • birthGradVF ρ δ z = _; rw [birthGradVF_eq_e2_of_out hρ hδ (Or.inl hz)]
      rw [hEq]; simp
    have h52 : 5 / 2 * ρ ^ 2 < birthRPerpSq y := hyo.2
    have hrp_eq := rp_const_of_ge_rho_sq W hρ hW_vert (by linarith only [h52, sq_pos_of_pos hρ]) t
    linarith only [hmt_rp, hrp_eq, h52, sq_pos_of_pos hρ]
  -- Overlap 2: `∀ y ∈ U_flow ∩ U_out, β (pr y) = 0`.
  have hUflow_Uout : ∀ y ∈ U_flow, y ∈ U_out → β (pr y) = 0 := fun y _ hyo => by
    have hVn_vert : ∀ z : Euc5, ρ ^ 2 ≤ birthRPerpSq z →
        V_norm.V z 0 = 0 ∧ V_norm.V z 1 = 0 ∧ V_norm.V z 3 = 0 ∧ V_norm.V z 4 = 0 := fun z hz => by
      have hEq : V_norm.V z = scale z • mkEuc5 0 0 1 0 0 := by
        change scale z • birthGradVF ρ δ z = _; rw [birthGradVF_eq_e2_of_out hρ hδ (Or.inl hz)]
      rw [hEq]; simp
    have h52 : 5 / 2 * ρ ^ 2 < birthRPerpSq y := hyo.2
    have hrp_eq := rp_const_of_ge_rho_sq V_norm hρ hVn_vert
      (by linarith only [h52, sq_pos_of_pos hρ]) (c_top - F1 y)
    exact hβ_zero_of_rp_ge (pr y) (by rw [hrp_eq]; exact h52.le)
  -- Overlap 3: `∀ y ∈ U_1 ∩ U_flow, β (pr y) = 1`.
  have hU1_Uflow : ∀ y ∈ U_1, y ∈ U_flow → β (pr y) = 1 := fun y hy1 hyf => by
    obtain ⟨t₀, ht₀, ht₀_ball⟩ := hy1.2
    have ht₀_F_lt : F1 (W.flow t₀ y) < c_top := by linarith [(hball_O3 _ ht₀_ball).1]
    have hy_F_lt : F1 y < c_top := lt_of_le_of_lt (by simpa [W.flow_zero] using hF1_mon y ht₀) ht₀_F_lt
    have hctop_sub_pos : 0 < c_top - F1 y := sub_pos.mpr hy_F_lt
    have hyf_Icc : ∀ τ ∈ Set.Icc 0 (c_top - F1 y), V_norm.flow τ y ∈ V_reg := fun τ hτ =>
      hyf.2 τ (by rw [Set.uIcc_of_le hctop_sub_pos.le]; exact hτ)
    -- Show `∀ t ≥ 0, F1 (W.flow t y) ≤ c_top → W.flow t y ∈ V_reg ∧ W.flow t y = V_norm.flow (F1 (W.flow t y) - F1 y) y`.
    have hW_in_Vreg : ∀ t : ℝ, 0 ≤ t → F1 (W.flow t y) ≤ c_top →
        W.flow t y ∈ V_reg ∧ W.flow t y = V_norm.flow (F1 (W.flow t y) - F1 y) y := by
      have hAll_Vreg : ∀ t : ℝ, 0 ≤ t → F1 (W.flow t y) ≤ c_top → W.flow t y ∈ V_reg := by
        by_contra hnot; push Not at hnot
        obtain ⟨t_bad, ht_bad_nn, ht_bad_F, ht_bad_out⟩ := hnot
        let BadV : Set ℝ := {s ∈ Set.Icc 0 t_bad | W.flow s y ∉ V_reg}
        have hBadV_cl : IsClosed BadV := isClosed_Icc.inter
          (hVreg_open.isClosed_compl.preimage
            (W.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const)))
        have hBadV_ne : BadV.Nonempty := ⟨t_bad, ⟨ht_bad_nn, le_rfl⟩, ht_bad_out⟩
        let t_star := sInf BadV
        have ht_star_mem : t_star ∈ BadV := hBadV_cl.csInf_mem hBadV_ne ⟨0, fun _ h => h.1.1⟩
        have ht_star_pos : 0 < t_star := lt_of_le_of_ne ht_star_mem.1.1 (by
          intro h0; have := ht_star_mem.2; rw [← h0, W.flow_zero] at this
          exact this (by simpa [V_norm.flow_zero] using hyf_Icc 0 ⟨le_rfl, hctop_sub_pos.le⟩))
        have hbefore : ∀ s, 0 ≤ s → s < t_star → W.flow s y ∈ V_reg := fun s hs0 hslt => by
          by_contra hout
          exact not_le_of_gt hslt (csInf_le ⟨0, fun _ h => h.1.1⟩ ⟨⟨hs0, hslt.le.trans ht_star_mem.1.2⟩, hout⟩)
        have hseq : Tendsto (fun n : ℕ => t_star - t_star / ((n : ℝ) + 2)) atTop (𝓝 t_star) := by
          have h1 : Tendsto (fun n : ℕ => t_star / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub h1
        have hseq_eq : ∀ n : ℕ, W.flow (t_star - t_star / ((n : ℝ) + 2)) y =
            V_norm.flow (F1 (W.flow (t_star - t_star / ((n : ℝ) + 2)) y) - F1 y) y := fun n => by
          have hpos : (0 : ℝ) < t_star / ((n : ℝ) + 2) := by positivity
          have hlt1 : t_star / ((n : ℝ) + 2) < t_star := by
            rw [div_lt_iff₀ (by positivity)]
            have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
            nlinarith only [hgt1, ht_star_pos]
          let s_n := t_star - t_star / ((n : ℝ) + 2)
          exact flow_eq_vnorm_on_Vreg hF1_cd hVreg_open hVnorm_col hVnorm_unit le_rfl (by dsimp [s_n]; linarith only [hlt1])
            (fun u hu => hbefore u hu.1 (lt_of_le_of_lt hu.2 (by dsimp [s_n]; linarith only [hpos]))) s_n
            ⟨by dsimp [s_n]; linarith only [hlt1], le_rfl⟩
        have hlim1 : Tendsto (fun n : ℕ => W.flow (t_star - t_star / ((n : ℝ) + 2)) y) atTop (𝓝 (W.flow t_star y)) :=
          (W.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hseq
        have hlim2 : Tendsto (fun n : ℕ => V_norm.flow (F1 (W.flow (t_star - t_star / ((n : ℝ) + 2)) y) - F1 y) y)
            atTop (𝓝 (V_norm.flow (F1 (W.flow t_star y) - F1 y) y)) :=
          (V_norm.contDiff_flow_joint.continuous.comp
            (((hF1_cd.continuous.comp (W.contDiff_flow_joint.continuous.comp
              (continuous_id.prodMk continuous_const))).sub continuous_const).prodMk continuous_const)).continuousAt.tendsto.comp hseq
        have htstar_eq : W.flow t_star y = V_norm.flow (F1 (W.flow t_star y) - F1 y) y :=
          tendsto_nhds_unique hlim1 (hlim2.congr fun n => (hseq_eq n).symm)
        have hF_tstar_lo : F1 y ≤ F1 (W.flow t_star y) := by simpa [W.flow_zero] using hF1_mon y ht_star_mem.1.1
        have hF_tstar_hi : F1 (W.flow t_star y) ≤ c_top := (hF1_mon y ht_star_mem.1.2).trans ht_bad_F
        have hmem_Vreg : W.flow t_star y ∈ V_reg := by
          rw [htstar_eq]; exact hyf_Icc _ ⟨by linarith, by linarith⟩
        exact ht_star_mem.2 hmem_Vreg
      intro t ht hFt
      have hall : ∀ s ∈ Set.Icc 0 t, W.flow s y ∈ V_reg := fun s hs =>
        hAll_Vreg s hs.1 ((hF1_mon y hs.2).trans hFt)
      exact ⟨hall t ⟨ht, le_rfl⟩, flow_eq_vnorm_on_Vreg hF1_cd hVreg_open hVnorm_col hVnorm_unit le_rfl ht hall t ⟨ht, le_rfl⟩⟩
    -- On compact `K_tr := V_norm.flow '' [0, c_top - F1 y] ⊆ V_reg`, `fderiv F1 z (W.V z) ≥ m_tr > 0`.
    let K_tr : Set Euc5 := (fun τ => V_norm.flow τ y) '' Set.Icc 0 (c_top - F1 y)
    have hKtr_cpt : IsCompact K_tr := isCompact_Icc.image
      (V_norm.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const))
    have hcont_d : Continuous (fun x : Euc5 => fderiv ℝ F1 x (W.V x)) :=
      ((hF1_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_fderiv (by simp)).clm_apply W.contDiff_V.continuous
    obtain ⟨z_m, hz_m, hm_tr⟩ := hKtr_cpt.exists_isMinOn ⟨y, 0, ⟨le_rfl, hctop_sub_pos.le⟩, V_norm.flow_zero y⟩ hcont_d.continuousOn
    have hm_pos : 0 < fderiv ℝ F1 z_m (W.V z_m) := by
      rcases hz_m with ⟨τ, hτ, rfl⟩
      have hV := hyf_Icc τ hτ
      obtain ⟨c, hc, hVc⟩ := hVnorm_col _ hV
      have hu := hVnorm_unit _ hV
      rw [hVc, map_smul, smul_eq_mul] at hu
      nlinarith only [hc, hu]
    let m_tr := fderiv ℝ F1 z_m (W.V z_m)
    let T_max := (c_top - F1 y) / m_tr + 1
    have hTmax_pos : 0 < T_max := by dsimp [T_max]; have : 0 < (c_top - F1 y) / m_tr := div_pos hctop_sub_pos hm_pos; linarith
    have hreach : c_top ≤ F1 (W.flow T_max y) := by
      by_contra hlt; push Not at hlt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ => F1 (W.flow τ y))
        (fun τ => fderiv ℝ F1 (W.flow τ y) (W.V (W.flow τ y))) hTmax_pos
        (hF1_cd.continuous.comp (W.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
        (fun τ _ => hasDerivAt_localBirth23Fun_flow y τ)
      rw [W.flow_zero, sub_zero] at hslope
      have hc_F_lo : F1 y ≤ F1 (W.flow c y) := by simpa [W.flow_zero] using hF1_mon y hc.1.le
      have hc_F_hi : F1 (W.flow c y) ≤ c_top := (hF1_mon y hc.2.le).trans hlt.le
      have hc_eq := (hW_in_Vreg c hc.1.le hc_F_hi).2
      have hc_mem : W.flow c y ∈ K_tr := ⟨F1 (W.flow c y) - F1 y, ⟨by linarith, by linarith⟩, hc_eq.symm⟩
      have hge : m_tr ≤ fderiv ℝ F1 (W.flow c y) (W.V (W.flow c y)) := hm_tr hc_mem
      rw [hslope] at hge
      have h1 := (le_div_iff₀ hTmax_pos).mp hge
      have hmtr_pos : 0 < m_tr := hm_pos
      have h2 : m_tr * T_max = c_top - F1 y + m_tr := by dsimp [T_max]; field_simp [hmtr_pos.ne']
      linarith only [h1, h2, hlt, hmtr_pos]
    obtain ⟨T_hit, hThit_mem, hThit_F⟩ := intermediate_value_Icc hTmax_pos.le
      (hF1_cd.continuous.comp (W.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
      ⟨by simpa [W.flow_zero] using hy_F_lt.le, hreach⟩
    change F1 (W.flow T_hit y) = c_top at hThit_F
    have hThit_eq_pr : W.flow T_hit y = pr y := by
      have h1 := (hW_in_Vreg T_hit hThit_mem.1 hThit_F.le).2
      simpa [pr, hThit_F] using h1
    have ht0_le_Thit : t₀ ≤ T_hit := by
      by_contra hgt; push Not at hgt
      have hle := hF1_mon y hgt.le; dsimp only at hle; rw [hThit_F] at hle; linarith only [hle, ht₀_F_lt]
    have hflow_from_t0 : W.flow (T_hit - t₀) (W.flow t₀ y) = pr y := by
      rw [W.flow_add, sub_add_cancel, hThit_eq_pr]
    have hexit := hball_exit_top (W.flow t₀ y) ht₀_ball (T_hit - t₀) (by linarith only [ht0_le_Thit])
      (by rw [hflow_from_t0, ← hThit_eq_pr]; exact hThit_F)
    rw [hflow_from_t0] at hexit
    exact hβ_one (pr y) (by linarith [hexit.1, sq_pos_of_pos hr_top_pos]) hexit.2.1.le hexit.2.2.le
  -- Cover: `∀ y, F1 y ∈ Ioo a_lo b_hi → y ∈ U_1 ∨ y ∈ U_flow ∨ y ∈ U_out`.
  have hcover : ∀ y : Euc5, F1 y ∈ Set.Ioo a_lo b_hi → y ∈ U_1 ∨ y ∈ U_flow ∨ y ∈ U_out := by
    intro y hyF
    by_cases hout : 5 / 2 * ρ ^ 2 < birthRPerpSq y
    · exact Or.inr (Or.inr ⟨hyF, hout⟩)
    · push Not at hout
      by_cases h1 : ∃ t : ℝ, 0 ≤ t ∧ W.flow t y ∈ Metric.ball p3 (2 * r_0)
      · exact Or.inl ⟨hyF, h1⟩
      · push Not at h1
        right; left; refine ⟨hyF, ?_⟩
        by_cases hct : c_top ≤ F1 y
        · -- Subcase 1: `c_top ≤ F1 y`, vertical flow down to `c_top`.
          have hy2_eq : F1 y = y 2 ∧ ρ ^ 2 + 2 * δ ≤ y 2 := hF1_eq_y2_of_F1_ge y (by dsimp [c_top] at hct; linarith)
          have hcond : ∀ τ ∈ Set.Icc (c_top - F1 y) 0,
              (ρ ^ 2 ≤ birthRPerpSq (y + τ • mkEuc5 0 0 1 0 0) ∨
                ρ ^ 2 + 2 * δ ≤ (y + τ • mkEuc5 0 0 1 0 0) 2) ∧
              y + τ • mkEuc5 0 0 1 0 0 ∈ V_reg := fun τ hτ => by
            let z := y + τ • mkEuc5 0 0 1 0 0
            have hz2 : z 2 = y 2 + τ := by simp [z]
            have hz2_ge : c_top ≤ z 2 := by linarith only [hz2, hτ.1, hy2_eq.1]
            have hz2_ge2 : ρ ^ 2 + 2 * δ ≤ z 2 := by dsimp [c_top] at hz2_ge; linarith only [hz2_ge, hδ]
            have hzF : F1 z = z 2 := hF1_eq_y2_of_ge z hz2_ge2
            have hz_rp : birthRPerpSq z = birthRPerpSq y := by simp [z, birthRPerpSq]
            have hz_Kreg : z ∈ K_reg := by
              refine ⟨⟨by rw [hz_rp]; linarith only [hout, sq_pos_of_pos hρ],
                ⟨by rw [hzF]; linarith only [hz2_ge, ha_bds.2.1, ha_bds.2.2.1, ha_bds.2.2.2.1],
                 by rw [hzF]; linarith only [hz2, hτ.2, hy2_eq.1, hyF.2]⟩⟩, fun hmem => ?_⟩
              have hlt := (hball_O3 _ (Metric.ball_subset_ball (by linarith only [hr0_pos] : r_0 ≤ 2 * r_0) hmem)).1
              linarith only [hzF, hz2_ge, hlt, hδ]
            exact ⟨Or.inr hz2_ge2, hKreg_Vreg hz_Kreg⟩
          intro τ hτ
          rw [Set.uIcc_of_ge (by linarith only [hct])] at hτ
          rw [hVnorm_vert_flow y (c_top - F1 y) 0 (by linarith only [hct]) le_rfl hcond τ hτ]
          exact (hcond τ hτ).2
        · push Not at hct
          by_cases hrp_ge : ρ ^ 2 ≤ birthRPerpSq y
          · -- Subcase 2: `F1 y < c_top` and `ρ² ≤ rp y ≤ 5/2 ρ²`, vertical flow up to `c_top`.
            have hyF_eq : F1 y = y 2 := localBirth23Fun_eq_proj2_of_out hρ hδ (Or.inl hrp_ge)
            have hcond : ∀ τ ∈ Set.Icc 0 (c_top - F1 y),
                (ρ ^ 2 ≤ birthRPerpSq (y + τ • mkEuc5 0 0 1 0 0) ∨
                  ρ ^ 2 + 2 * δ ≤ (y + τ • mkEuc5 0 0 1 0 0) 2) ∧
                y + τ • mkEuc5 0 0 1 0 0 ∈ V_reg := fun τ hτ => by
              let z := y + τ • mkEuc5 0 0 1 0 0
              have hz_rp : birthRPerpSq z = birthRPerpSq y := by simp [z, birthRPerpSq]
              have hzF : F1 z = y 2 + τ := by
                change localBirth23Fun ρ δ z = y 2 + τ
                rw [localBirth23Fun_eq_proj2_of_out hρ hδ (Or.inl (hz_rp ▸ hrp_ge))]; simp [z]
              have hz_Kreg : z ∈ K_reg := by
                refine ⟨⟨by rw [hz_rp]; linarith only [hout, sq_pos_of_pos hρ],
                  ⟨by linarith only [hzF, hyF.1, hyF_eq, hτ.1],
                   by linarith only [hzF, hτ.2, hyF_eq, ha_bds.2.2.2.2.1, ha_bds.2.2.2.2.2.1, ha_bds.2.2.2.2.2.2]⟩⟩,
                  fun hmem => ?_⟩
                have hz_rp_lt : birthRPerpSq z < ρ ^ 2 :=
                  (hball_O3 _ (Metric.ball_subset_ball (by linarith only [hr0_pos] : r_0 ≤ 2 * r_0) hmem)).2
                linarith only [hz_rp, hrp_ge, hz_rp_lt]
              exact ⟨Or.inl (hz_rp ▸ hrp_ge), hKreg_Vreg hz_Kreg⟩
            intro τ hτ
            rw [Set.uIcc_of_le (by linarith only [hct])] at hτ
            rw [hVnorm_vert_flow y 0 (c_top - F1 y) le_rfl (by linarith only [hct]) hcond τ hτ]
            exact (hcond τ hτ).2
          · -- Subcase 3: `F1 y < c_top`, `birthRPerpSq y < ρ²`, and `W.flow t y` avoids `ball p3 (2 r_0)`!
            push Not at hrp_ge
            have hcont_d : Continuous (fun x : Euc5 => fderiv ℝ F1 x (W.V x)) :=
              ((hF1_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_fderiv (by simp)).clm_apply W.contDiff_V.continuous
            have hy_Kreg : y ∈ K_reg := ⟨⟨by linarith only [hrp_ge, sq_pos_of_pos hρ], ⟨hyF.1.le, hyF.2.le⟩⟩,
              fun hmem => h1 0 le_rfl (by rw [W.flow_zero]; exact Metric.ball_subset_ball (by linarith only [hr0_pos]) hmem)⟩
            obtain ⟨z_m, hz_m, hm_reg⟩ := hKreg_cpt.exists_isMinOn ⟨y, hy_Kreg⟩ hcont_d.continuousOn
            have hm_pos : 0 < fderiv ℝ F1 z_m (W.V z_m) := by
              have hU := hKreg_sub hz_m
              change 0 < fderiv ℝ F1 z_m (radCutA1 4 z_m • X1 z_m)
              rw [radCutA1_one (by norm_num) hU.2.le, one_smul]; exact hU.1
            let m_reg := fderiv ℝ F1 z_m (W.V z_m)
            have hmreg_pos : 0 < m_reg := hm_pos
            let T_max := (c_top - F1 y) / m_reg + 1
            have hTmax_pos : 0 < T_max := by dsimp [T_max]; have : 0 < (c_top - F1 y) / m_reg := div_pos (by linarith only [hct]) hmreg_pos; linarith only [this]
            have hW_Kreg_of_le : ∀ T : ℝ, 0 ≤ T → F1 (W.flow T y) ≤ c_top →
                ∀ s ∈ Set.Icc 0 T, W.flow s y ∈ K_reg := by
              intro T hT hFT
              have hy2_bd : ∀ s ∈ Set.Icc 0 T, |(W.flow s y) 2| ≤ 2 := fun s hs => by
                have hlo : F1 y ≤ F1 (W.flow s y) := by simpa [W.flow_zero] using hF1_mon y hs.1
                have hhi : F1 (W.flow s y) ≤ c_top := (hF1_mon y hs.2).trans hFT
                have hd := abs_le.mp (abs_localBirth23Fun_sub_proj2_le_A1 (ρ := ρ) hδ (W.flow s y))
                have hct_eq : c_top = ρ ^ 2 + 7 * δ := rfl
                rw [abs_le]; constructor <;> linarith only [hlo, hhi, hd.1, hd.2, hct_eq, hyF.1, hsp2_lo, hρ_sq_small, hδ_small, ha_bds.1]
              have hrp_bd := birthRPerpSq_lt_of_flow hρ (by linarith only [hρ_small]) hδ hrp_ge hT hy2_bd
              intro s hs
              refine ⟨⟨by linarith only [hrp_bd s hs, sq_pos_of_pos hρ],
                ⟨le_trans hyF.1.le (by simpa [W.flow_zero] using hF1_mon y hs.1),
                 ((hF1_mon y hs.2).trans hFT).trans (by linarith only [ha_bds.2.2.2.2.1, ha_bds.2.2.2.2.2.1, ha_bds.2.2.2.2.2.2])⟩⟩,
                fun hmem => h1 s hs.1 (Metric.ball_subset_ball (by linarith only [hr0_pos]) hmem)⟩
            have hreach : c_top ≤ F1 (W.flow T_max y) := by
              by_contra hlt; push Not at hlt
              obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ => F1 (W.flow τ y))
                (fun τ => fderiv ℝ F1 (W.flow τ y) (W.V (W.flow τ y))) hTmax_pos
                (hF1_cd.continuous.comp (W.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
                (fun τ _ => hasDerivAt_localBirth23Fun_flow y τ)
              rw [W.flow_zero, sub_zero] at hslope
              have hge : m_reg ≤ fderiv ℝ F1 (W.flow c y) (W.V (W.flow c y)) :=
                hm_reg (hW_Kreg_of_le T_max hTmax_pos.le hlt.le c ⟨hc.1.le, hc.2.le⟩)
              rw [hslope] at hge
              have h1' := (le_div_iff₀ hTmax_pos).mp hge
              have h2' : m_reg * T_max = c_top - F1 y + m_reg := by dsimp [T_max]; field_simp [hmreg_pos.ne']
              linarith only [h1', h2', hlt, hmreg_pos]
            obtain ⟨T_hit, hThit_mem, hThit_F⟩ := intermediate_value_Icc hTmax_pos.le
              (hF1_cd.continuous.comp (W.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
              ⟨by simpa [W.flow_zero] using hct.le, hreach⟩
            change F1 (W.flow T_hit y) = c_top at hThit_F
            have hKreg_all := hW_Kreg_of_le T_hit hThit_mem.1 hThit_F.le
            have hVreg_all : ∀ s ∈ Set.Icc 0 T_hit, W.flow s y ∈ V_reg := fun s hs => hKreg_Vreg (hKreg_all s hs)
            have hrep := flow_eq_vnorm_on_Vreg hF1_cd hVreg_open hVnorm_col hVnorm_unit le_rfl hThit_mem.1 hVreg_all
            intro τ hτ
            rw [Set.uIcc_of_le (by linarith only [hct])] at hτ
            have hcont_sub : Continuous (fun s => F1 (W.flow s y) - F1 y) :=
              (hF1_cd.continuous.comp (W.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const))).sub continuous_const
            obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc hThit_mem.1 hcont_sub.continuousOn
              ⟨by simpa [W.flow_zero] using hτ.1, by simpa [hThit_F] using hτ.2⟩
            rw [← hs_eq, ← hrep s hs]
            exact hVreg_all s hs
  -- Smooth `X1`-invariant bump `ρ₃`!
  let a_cut : ℝ := (a_lo + a) / 2
  let b_cut : ℝ := (b + b_hi) / 2
  let ψ_F : ℝ → ℝ := fun s =>
    Real.smoothTransition ((s - a_cut) / (a - a_cut)) * Real.smoothTransition ((b_cut - s) / (b_cut - b))
  have hψF_cd : ContDiff ℝ ∞ ψ_F :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hψF_Icc : ∀ s, ψ_F s ∈ Set.Icc (0 : ℝ) 1 := fun s =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
     by nlinarith only [Real.smoothTransition.nonneg ((s - a_cut) / (a - a_cut)),
       Real.smoothTransition.le_one ((s - a_cut) / (a - a_cut)),
       Real.smoothTransition.nonneg ((b_cut - s) / (b_cut - b)),
       Real.smoothTransition.le_one ((b_cut - s) / (b_cut - b))]⟩
  have hψF_one : ∀ s ∈ Set.Icc a b, ψ_F s = 1 := fun s hs => by
    unfold ψ_F
    have h1 : (1 : ℝ) ≤ (s - a_cut) / (a - a_cut) := by
      rw [le_div_iff₀ (by dsimp [a_cut]; linarith only [ha_bds.2.1])]; linarith only [hs.1]
    have h2 : (1 : ℝ) ≤ (b_cut - s) / (b_cut - b) := by
      rw [le_div_iff₀ (by dsimp [b_cut]; linarith only [ha_bds.2.2.2.2.2.2])]; linarith only [hs.2]
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]
  have hψF_zero : ∀ s : ℝ, s ≤ a_cut ∨ b_cut ≤ s → ψ_F s = 0 := fun s hs => by
    unfold ψ_F
    rcases hs with h1 | h2
    · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [h1])
        (by dsimp [a_cut]; linarith only [ha_bds.2.1])), zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (x := (b_cut - s) / (b_cut - b))
        (div_nonpos_of_nonpos_of_nonneg (by linarith only [h2]) (by dsimp [b_cut]; linarith only [ha_bds.2.2.2.2.2.2])), mul_zero]
  let ρ3_raw : Euc5 → ℝ := fun y => if y ∈ U_1 then 1 else if y ∈ U_flow then β (pr y) else 0
  let ρ3 : Euc5 → ℝ := fun y => ψ_F (F1 y) * ρ3_raw y
  have hρ3_raw_U1 : ∀ y ∈ U_1, ρ3_raw y = 1 := fun y hy => by simp [ρ3_raw, hy]
  have hρ3_raw_Uflow : ∀ y ∈ U_flow, ρ3_raw y = β (pr y) := fun y hy => by
    unfold ρ3_raw
    split_ifs with h1
    · exact (hU1_Uflow y h1 hy).symm
    · rfl
  have hρ3_raw_Uout : ∀ y ∈ U_out, ρ3_raw y = 0 := fun y hy => by
    unfold ρ3_raw
    split_ifs with h1 h2
    · exact (Set.disjoint_left.mp hU1_Uout_disj h1 hy).elim
    · exact hUflow_Uout y h2 hy
    · rfl
  have hρ3_cd : ContDiff ℝ ∞ ρ3 := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hband : F1 y ∈ Set.Ioo a_lo b_hi
    · have hraw_at : ContDiffAt ℝ ∞ ρ3_raw y := by
        rcases hcover y hband with h1 | h2 | h3
        · exact contDiffAt_const.congr_of_eventuallyEq
            (Filter.eventually_of_mem (hU1_open.mem_nhds h1) fun z hz => hρ3_raw_U1 z hz)
        · exact (hβ_cd.comp hpr_cd).contDiffAt.congr_of_eventuallyEq
            (Filter.eventually_of_mem (hUflow_open.mem_nhds h2) fun z hz => hρ3_raw_Uflow z hz)
        · exact contDiffAt_const.congr_of_eventuallyEq
            (Filter.eventually_of_mem (hUout_open.mem_nhds h3) fun z hz => hρ3_raw_Uout z hz)
      exact (hψF_cd.comp hF1_cd).contDiffAt.mul hraw_at
    · have hout_cut : F1 y < a_cut ∨ b_cut < F1 y := by
        by_cases h1 : a_lo < F1 y
        · right; have h2 : b_hi ≤ F1 y := not_lt.mp fun hlt => hband ⟨h1, hlt⟩
          dsimp [b_cut]; linarith [ha_bds.2.2.2.2.2.2]
        · left; have h2 : F1 y ≤ a_lo := not_lt.mp h1
          dsimp [a_cut]; linarith [ha_bds.2.1]
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      rcases hout_cut with hlt | hgt
      · filter_upwards [(isOpen_lt hF1_cd.continuous continuous_const).mem_nhds hlt] with z hz
        simp [ρ3, hψF_zero (F1 z) (Or.inl hz.le)]
      · filter_upwards [(isOpen_lt continuous_const hF1_cd.continuous).mem_nhds hgt] with z hz
        simp [ρ3, hψF_zero (F1 z) (Or.inr hz.le)]
  have hρ3_Icc : ∀ y, ρ3 y ∈ Set.Icc (0 : ℝ) 1 := fun y => by
    have hraw_Icc : ρ3_raw y ∈ Set.Icc (0 : ℝ) 1 := by
      unfold ρ3_raw; split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · exact hβ_Icc _
      · exact ⟨le_rfl, zero_le_one⟩
    have hψ := hψF_Icc (F1 y)
    exact ⟨mul_nonneg hψ.1 hraw_Icc.1, by nlinarith only [hψ.1, hψ.2, hraw_Icc.1, hraw_Icc.2]⟩
  have hρ3_one_p3 : ρ3 =ᶠ[𝓝 p3] fun _ => (1 : ℝ) := by
    have hp3_U1 : p3 ∈ U_1 := ⟨⟨ha_bds.2.1.trans ha_bds.2.2.1,
        ha_bds.2.2.2.1.trans (ha_bds.2.2.2.2.1.trans (ha_bds.2.2.2.2.2.1.trans ha_bds.2.2.2.2.2.2))⟩,
      0, le_rfl, by rw [W.flow_zero]; exact Metric.mem_ball_self (by positivity)⟩
    have hp3_ab : F1 p3 ∈ Set.Ioo a b := ⟨ha_bds.2.2.1, ha_bds.2.2.2.1.trans (ha_bds.2.2.2.2.1.trans ha_bds.2.2.2.2.2.1)⟩
    filter_upwards [hU1_open.mem_nhds hp3_U1, (isOpen_Ioo.preimage hF1_cd.continuous).mem_nhds hp3_ab] with z hz1 hzab
    simp only [ρ3, hψF_one (F1 z) ⟨hzab.1.le, hzab.2.le⟩, hρ3_raw_U1 z hz1, mul_one]
  -- `X1`-invariance of `ρ3` on `F1 ∈ Ioo a b`!
  have hρ3_inv : ∀ y : Euc5, F1 y ∈ Set.Ioo a b → fderiv ℝ ρ3 y (X1 y) = 0 := by
    intro y hyab
    have hband : F1 y ∈ Set.Ioo a_lo b_hi := ⟨ha_bds.2.1.trans hyab.1, hyab.2.trans ha_bds.2.2.2.2.2.2⟩
    have hev_raw : ρ3 =ᶠ[𝓝 y] ρ3_raw := by
      filter_upwards [(isOpen_Ioo.preimage hF1_cd.continuous).mem_nhds hyab] with z hzab
      simp only [ρ3, hψF_one (F1 z) ⟨hzab.1.le, hzab.2.le⟩, one_mul]
    rw [hev_raw.fderiv_eq]
    rcases hcover y hband with h1 | h2 | h3
    · have hev : ρ3_raw =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (hU1_open.mem_nhds h1) fun z hz => hρ3_raw_U1 z hz
      have h0 : fderiv ℝ (fun _ : Euc5 => (1 : ℝ)) y = 0 := (hasFDerivAt_const (1 : ℝ) y).fderiv
      rw [hev.fderiv_eq, h0]; simp
    · have hev : ρ3_raw =ᶠ[𝓝 y] fun z => β (pr z) :=
        Filter.eventually_of_mem (hUflow_open.mem_nhds h2) fun z hz => hρ3_raw_Uflow z hz
      rw [hev.fderiv_eq]
      -- Compute `fderiv (β ∘ pr) y (X1 y) = 0` since `y ∈ V_reg` and `s ↦ pr (V_norm.flow s y)` is const near `0`!
      have hy_Vreg : y ∈ V_reg := by simpa [V_norm.flow_zero] using h2.2 0 Set.left_mem_uIcc
      have hcont : Continuous (fun s : ℝ => V_norm.flow s y) :=
        V_norm.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const)
      obtain ⟨ε_s, hε_s, hball_s⟩ := Metric.isOpen_iff.mp (hVreg_open.preimage hcont) 0
        (by simpa [V_norm.flow_zero] using hy_Vreg)
      have hF_lin : Set.EqOn (fun s => F1 (V_norm.flow s y)) (fun s => F1 y + s) (Metric.ball 0 ε_s) := by
        refine Metric.isOpen_ball.eqOn_of_deriv_eq isPreconnected_ball ?_ ?_ ?_ (Metric.mem_ball_self hε_s)
          (by simp [V_norm.flow_zero])
        · intro s _
          exact ((hF1_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
            (V_norm.flow_hasDerivAt s y)).differentiableAt.differentiableWithinAt
        · exact ((differentiable_const _).add differentiable_id).differentiableOn
        · intro s hs
          have hd : HasDerivAt (fun τ => F1 (V_norm.flow τ y))
              (fderiv ℝ F1 (V_norm.flow s y) (V_norm.V (V_norm.flow s y))) s :=
            (hF1_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (V_norm.flow_hasDerivAt s y)
          have hlin : HasDerivAt (fun τ => F1 y + τ) 1 s := by simpa using (hasDerivAt_id' s).const_add (F1 y)
          rw [hd.deriv, hVnorm_unit _ (hball_s hs), hlin.deriv]
      have hβpr_ev : (fun s : ℝ => β (pr (V_norm.flow s y))) =ᶠ[𝓝 (0 : ℝ)] fun _ => β (pr y) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε_s] with s hs
        dsimp only [pr]
        have hFs : F1 (V_norm.flow s y) = F1 y + s := hF_lin hs
        rw [hFs, V_norm.flow_add]
        congr 2; ring
      let γ_v : ℝ → Euc5 := fun τ => V_norm.flow τ y
      have hv0 : HasDerivAt γ_v (V_norm.V y) (0 : ℝ) := by
        simpa [γ_v, V_norm.flow_zero] using V_norm.flow_hasDerivAt 0 y
      have hd0 : HasDerivAt (fun τ : ℝ => β (pr (V_norm.flow τ y)))
          (fderiv ℝ (fun z => β (pr z)) y (V_norm.V y)) (0 : ℝ) := by
        have h1 := ((hβ_cd.comp hpr_cd).differentiable (by simp) y).hasFDerivAt
        have hγ0 : γ_v 0 = y := V_norm.flow_zero y
        simpa only [Function.comp_def, γ_v] using (hγ0.symm ▸ h1).comp_hasDerivAt (0 : ℝ) hv0
      have hzero_Vn : fderiv ℝ (fun z => β (pr z)) y (V_norm.V y) = 0 := by
        rw [← hd0.deriv, hβpr_ev.deriv_eq, deriv_const]
      obtain ⟨c, hc, hVc⟩ := hVnorm_col y hy_Vreg
      have hW_X1 : W.V y = X1 y := by
        change radCutA1 4 y • X1 y = X1 y
        rw [radCutA1_one (by norm_num) (hL_Ureg (hVreg_L hy_Vreg)).2.le, one_smul]
      rw [hVc, hW_X1, map_smul, smul_eq_mul] at hzero_Vn
      exact (mul_eq_zero.mp hzero_Vn).resolve_left hc.ne'
    · have hev : ρ3_raw =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hUout_open.mem_nhds h3) fun z hz => hρ3_raw_Uout z hz
      have h0 : fderiv ℝ (fun _ : Euc5 => (0 : ℝ)) y = 0 := (hasFDerivAt_const (0 : ℝ) y).fderiv
      rw [hev.fderiv_eq, h0]; simp
  refine ⟨ρ3, hρ3_cd, hρ3_Icc, hρ3_one_p3, hρ3_inv, ?_, ?_⟩
  · intro y hrp
    by_cases hband : F1 y ∈ Set.Ioo a_lo b_hi
    · have hy_out : y ∈ U_out := ⟨hband, by linarith only [hrp, sq_pos_of_pos hρ]⟩
      simp [ρ3, hρ3_raw_Uout y hy_out]
    · have hout_cut : F1 y ≤ a_cut ∨ b_cut ≤ F1 y := by
        by_cases h1 : a_lo < F1 y
        · right; have h2 : b_hi ≤ F1 y := not_lt.mp fun hlt => hband ⟨h1, hlt⟩
          dsimp [b_cut]; linarith only [h2, ha_bds.2.2.2.2.2.2]
        · left; have h2 : F1 y ≤ a_lo := not_lt.mp h1; dsimp [a_cut]; linarith only [h2, ha_bds.2.1]
      simp [ρ3, hψF_zero (F1 y) hout_cut]
  · intro y hy2_ctop h34_le
    have hF1y : F1 y = y 2 := hF1_eq_y2_of_ge y (by linarith only [hy2_ctop, hδ])
    by_cases hband : F1 y ∈ Set.Ioo a_lo b_hi
    · by_cases hout : 5 / 2 * ρ ^ 2 < birthRPerpSq y
      · simp [ρ3, hρ3_raw_Uout y ⟨hband, hout⟩]
      · push Not at hout
        have hnotU1 : y ∉ U_1 := fun h1 => by
          obtain ⟨t, ht, hmem⟩ := h1.2
          have hle : F1 y ≤ F1 (W.flow t y) := by simpa [W.flow_zero] using hF1_mon y ht
          have hlt := (hball_O3 _ hmem).1
          linarith only [hle, hlt, hy2_ctop, hF1y, hδ]
        have hcond : ∀ τ ∈ Set.Icc (c_top - F1 y) 0,
            (ρ ^ 2 ≤ birthRPerpSq (y + τ • mkEuc5 0 0 1 0 0) ∨
              ρ ^ 2 + 2 * δ ≤ (y + τ • mkEuc5 0 0 1 0 0) 2) ∧
            y + τ • mkEuc5 0 0 1 0 0 ∈ V_reg := fun τ hτ => by
          let z := y + τ • mkEuc5 0 0 1 0 0
          have hz2 : z 2 = y 2 + τ := by simp [z]
          have hz2_ge : c_top ≤ z 2 := by linarith only [hz2, hτ.1, hF1y]
          have hz2_ge2 : ρ ^ 2 + 2 * δ ≤ z 2 := by dsimp [c_top] at hz2_ge; linarith only [hz2_ge, hδ]
          have hzF : F1 z = z 2 := hF1_eq_y2_of_ge z hz2_ge2
          have hz_rp : birthRPerpSq z = birthRPerpSq y := by simp [z, birthRPerpSq]
          refine ⟨Or.inr hz2_ge2, hKreg_Vreg ⟨⟨by rw [hz_rp]; linarith only [hout, sq_pos_of_pos hρ],
            ⟨by rw [hzF]; linarith only [hz2_ge, ha_bds.2.1, ha_bds.2.2.1, ha_bds.2.2.2.1],
             by rw [hzF]; linarith only [hz2, hτ.2, hF1y, hband.2]⟩⟩, fun hmem => ?_⟩⟩
          have hlt := (hball_O3 _ (Metric.ball_subset_ball (by linarith only [hr0_pos] : r_0 ≤ 2 * r_0) hmem)).1
          linarith only [hzF, hz2_ge, hlt, hδ]
        have hpr_eq : pr y = y + (c_top - F1 y) • mkEuc5 0 0 1 0 0 :=
          hVnorm_vert_flow y (c_top - F1 y) 0 (by dsimp [c_top]; linarith only [hy2_ctop, hF1y]) le_rfl hcond
            (c_top - F1 y) ⟨le_rfl, by dsimp [c_top]; linarith only [hy2_ctop, hF1y]⟩
        have hβ0 : β (pr y) = 0 := by
          apply hβ_zero_of_34_le
          rw [hpr_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkEuc5_three, mkEuc5_four,
            mul_zero, add_zero]
          have hsq : (r_top / 3) ^ 2 ≤ r_top ^ 2 / 4 := by nlinarith only [sq_pos_of_pos hr_top_pos]
          linarith only [h34_le, hsq]
        have hρ0 : ρ3_raw y = 0 := by
          simp only [ρ3_raw, hnotU1, ↓reduceIte]; split_ifs
          · exact hβ0
          · rfl
        simp [ρ3, hρ0]
    · have hout_cut : F1 y ≤ a_cut ∨ b_cut ≤ F1 y := by
        by_cases h1 : a_lo < F1 y
        · right; have h2 : b_hi ≤ F1 y := not_lt.mp fun hlt => hband ⟨h1, hlt⟩
          dsimp [b_cut]; linarith only [h2, ha_bds.2.2.2.2.2.2]
        · left; have h2 : F1 y ≤ a_lo := not_lt.mp h1; dsimp [a_cut]; linarith only [h2, ha_bds.2.1]
      simp [ρ3, hψF_zero (F1 y) hout_cut]

/-- Exact unshifted `(2, 3)` pair with `p₃` lifted to `s_p2 + 11/10` and clearance slab above `c_top`. -/
private theorem exists_unshifted_23_pair_A1 {ρ δ M : ℝ}
    (hρ : 0 < ρ) (hρ_small : ρ < 1 / 64) (hδ : 0 < δ)
    (hM : ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ M)
    (hsmall : 8 * M * δ < ρ ^ 2) (hδρ : 40 * δ < ρ ^ 2) :
    let c_top : ℝ := ρ ^ 2 + 7 * δ
    let s_p2 : ℝ := localBirth23Fun ρ δ (localBirth23_p2 δ)
    ∃ (F_sh : Euc5 → ℝ) (r_bot r_out r_sep : ℝ),
      0 < r_bot ∧ r_bot < ρ ∧
      0 < r_out ∧ r_out < r_sep ∧ r_sep < ρ ∧
      ContDiff ℝ ∞ F_sh ∧
      F_sh (localBirth23_p2 δ) = s_p2 ∧
      F_sh (localBirth23_p3 δ) = s_p2 + 11 / 10 ∧
      (F_sh =ᶠ[𝓝 (localBirth23_p2 δ)] localBirth23Fun ρ δ) ∧
      (F_sh =ᶠ[𝓝 (localBirth23_p3 δ)] fun y =>
        localBirth23Fun ρ δ y + (s_p2 + 11 / 10 - localBirth23Fun ρ δ (localBirth23_p3 δ))) ∧
      (∀ y : Euc5, 3 * ρ ^ 2 ≤ birthRPerpSq y ∨ y 2 ≤ -(ρ ^ 2 + 2 * δ) ∨
        s_p2 + 7 / 5 ≤ y 2 ∨ (c_top ≤ y 2 ∧ y 3 ^ 2 + y 4 ^ 2 ≤ r_sep ^ 2) →
        F_sh y = y 2) ∧
      (∀ y : Euc5, 0 ≤ fderiv ℝ F_sh y (birthGradVF ρ δ y) ∧
        (0 < fderiv ℝ F_sh y (birthGradVF ρ δ y) ↔
          y ≠ localBirth23_p2 δ ∧ y ≠ localBirth23_p3 δ)) ∧
      (∀ y : Euc5, fderiv ℝ F_sh y = 0 ↔ y = localBirth23_p2 δ ∨ y = localBirth23_p3 δ) ∧
      (∀ θ : ℝ, ∃ γ : ℝ → Euc5,
        γ 0 = mkEuc5 (r_bot * Real.cos θ) (r_bot * Real.sin θ) (-(ρ ^ 2 + 7 * δ)) 0 0 ∧
        (∀ t : ℝ, 0 ≤ t → HasDerivAt γ (birthGradVF ρ δ (γ t)) t) ∧
        Tendsto γ atTop (𝓝 (localBirth23_p2 δ))) ∧
      (∃ γ_pos γ_neg : ℝ → Euc5,
        γ_pos 0 = mkEuc5 0 0 c_top r_out 0 ∧
        (∀ t : ℝ, t ≤ 0 → HasDerivAt γ_pos (birthGradVF ρ δ (γ_pos t)) t) ∧
        Tendsto γ_pos atBot (𝓝 (localBirth23_p2 δ)) ∧
        γ_neg 0 = mkEuc5 0 0 c_top (-r_out) 0 ∧
        (∀ t : ℝ, t ≤ 0 → HasDerivAt γ_neg (birthGradVF ρ δ (γ_neg t)) t) ∧
        Tendsto γ_neg atBot (𝓝 (localBirth23_p2 δ))) := by
  intro c_top s_p2
  let F1 : Euc5 → ℝ := localBirth23Fun ρ δ
  let X1 : Euc5 → Euc5 := birthGradVF ρ δ
  let p2 : Euc5 := localBirth23_p2 δ
  let p3 : Euc5 := localBirth23_p3 δ
  have hF1_cd : ContDiff ℝ ∞ F1 := contDiff_localBirth23Fun ρ δ
  have hcb := localBirth23Fun_crit_bounds hρ hδ
  have hρ_sq_small : ρ ^ 2 < 1 / 4000 := by nlinarith only [hρ, hρ_small]
  have hδ_small : δ < 1 / 100000 := by nlinarith only [hδ, hδρ, hρ_sq_small]
  have hsp2_lo : -(11 * δ / 4) ≤ s_p2 := hcb.1
  have hsp2_lt_p3 : s_p2 < F1 p3 := hcb.2.1
  have hp3_hi : F1 p3 ≤ 3 * δ / 4 := hcb.2.2
  have hc_top_gt_p3 : F1 p3 + 2 * δ < c_top := by dsimp [c_top]; linarith only [hp3_hi, hδρ, hδ]
  have hF1_eq_y2_of_ge : ∀ z : Euc5, ρ ^ 2 + 2 * δ ≤ z 2 → F1 z = z 2 := fun z hz =>
    localBirth23Fun_eq_proj2_of_out hρ hδ (Or.inr (by rw [abs_of_nonneg (by linarith only [hz, sq_nonneg ρ, hδ])]; exact hz))
  obtain ⟨r_bot, hr_bot_pos, hr_bot_lt, hbot_circle, _⟩ :=
    exists_birthGradVF_bottom_round_circle hρ hδ hM hsmall hδρ
  obtain ⟨r_top, r_0, hr_top_pos, hr_top_lt, hr0_pos, hball_O3, hball_exit_top⟩ :=
    exists_birth_p3_exit_circle hρ hρ_small hδ hM hsmall hδρ
  obtain ⟨r_out, γ_pos, γ_neg, hr_out_pos, hr_out_lt, hγpos_0, hγpos_deriv, hγpos_tend,
      hγneg_0, hγneg_deriv, hγneg_tend⟩ :=
    exists_birth_p2_unstable_rays hρ hρ_small hδ hM hsmall hδρ hr_top_pos hr_top_lt
  let a : ℝ := (s_p2 + F1 p3) / 2
  let a_lo : ℝ := (s_p2 + a) / 2
  let b : ℝ := s_p2 + 13 / 10
  let b_hi : ℝ := s_p2 + 7 / 5
  have ha_bds : s_p2 < a_lo ∧ a_lo < a ∧ a < F1 p3 ∧ F1 p3 < c_top ∧
      c_top < s_p2 + 11 / 10 ∧ s_p2 + 11 / 10 < b ∧ b < b_hi := by
    refine ⟨by dsimp [a_lo, a]; linarith only [hsp2_lt_p3], by dsimp [a_lo, a]; linarith only [hsp2_lt_p3],
      by dsimp [a]; linarith only [hsp2_lt_p3], by linarith only [hc_top_gt_p3, hδ],
      by dsimp [c_top]; linarith only [hsp2_lo, hρ_sq_small, hδ_small],
      by dsimp [b]; norm_num, by dsimp [b, b_hi]; norm_num⟩
  obtain ⟨ρ3, hρ3_cd, hρ3_Icc, hρ3_one_p3, hρ3_inv, hρ3_out_rp, hρ3_clear⟩ :=
    exists_birth_p3_invariant_bump_A1 hρ hρ_small hδ hM hsmall hδρ hr_top_pos hr_top_lt hr0_pos hball_O3 hball_exit_top
  -- Apply 1D value shift `φ` on `(a, b)` sending `F1 p3 ↦ s_p2 + 11 / 10`!
  obtain ⟨φ, a'', b'', η_φ, ha'', hb'', hη_φ, hφ_cd, hφ_pos, hφ_le, hφ_ge, hφ_mid, hφ_p3⟩ :=
    exists_smooth_value_shift_1d_in_Ioo
      (⟨ha_bds.2.2.1, ha_bds.2.2.2.1.trans (ha_bds.2.2.2.2.1.trans ha_bds.2.2.2.2.2.1)⟩ : F1 p3 ∈ Set.Ioo a b)
      (⟨ha_bds.2.2.1.trans (ha_bds.2.2.2.1.trans ha_bds.2.2.2.2.1), ha_bds.2.2.2.2.2.1⟩ : s_p2 + 11 / 10 ∈ Set.Ioo a b)
  let F_sh : Euc5 → ℝ := fun y => (1 - ρ3 y) * F1 y + ρ3 y * φ (F1 y)
  have hFsh_cd : ContDiff ℝ ∞ F_sh :=
    ((contDiff_const.sub hρ3_cd).mul hF1_cd).add (hρ3_cd.mul (hφ_cd.comp hF1_cd))
  have hFsh_ev_p2 : F_sh =ᶠ[𝓝 p2] F1 := by
    have hlt : F1 p2 < a'' := ha_bds.1.trans (ha_bds.2.1.trans ha'')
    filter_upwards [(isOpen_lt hF1_cd.continuous continuous_const).mem_nhds hlt] with z hz
    simp only [F_sh, hφ_le (F1 z) hz.le]; ring
  have hFsh_ev_p3 : F_sh =ᶠ[𝓝 p3] fun y => F1 y + (s_p2 + 11 / 10 - F1 p3) := by
    have hIoo := hF1_cd.continuous.continuousAt.eventually
      (Ioo_mem_nhds (by linarith : F1 p3 - η_φ < F1 p3) (by linarith : F1 p3 < F1 p3 + η_φ))
    filter_upwards [hρ3_one_p3, hIoo] with z hz1 hzI
    simp only [F_sh, hz1, sub_self, zero_mul, zero_add, one_mul]
    exact hφ_mid (F1 z) ⟨hzI.1.le, hzI.2.le⟩
  have hFsh_deriv : ∀ y : Euc5,
      fderiv ℝ F_sh y (X1 y) = ((1 - ρ3 y) + ρ3 y * deriv φ (F1 y)) * fderiv ℝ F1 y (X1 y) := by
    intro y
    by_cases hband : F1 y ∈ Set.Ioo a b
    · have h1 : HasFDerivAt (fun z => 1 - ρ3 z) (-(fderiv ℝ ρ3 y)) y := by
        simpa using (hasFDerivAt_const (1 : ℝ) y).fun_sub ((hρ3_cd.differentiable (by simp) y).hasFDerivAt)
      have h2 := h1.fun_mul ((hF1_cd.differentiable (by simp) y).hasFDerivAt)
      have h3 := ((hρ3_cd.differentiable (by simp) y).hasFDerivAt).fun_mul
        (((hφ_cd.differentiable (by simp) (F1 y)).hasDerivAt).comp_hasFDerivAt y
          ((hF1_cd.differentiable (by simp) y).hasFDerivAt))
      have hsum := h2.fun_add h3
      change HasFDerivAt F_sh _ y at hsum
      rw [hsum.fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.neg_apply, smul_eq_mul, hρ3_inv y hband]
      ring
    · have hout_ab : F1 y < a'' ∨ b'' < F1 y := by
        by_cases h1 : a < F1 y
        · right; exact lt_of_lt_of_le hb'' (not_lt.mp fun hlt => hband ⟨h1, hlt⟩)
        · left; exact lt_of_le_of_lt (not_lt.mp h1) ha''
      rcases hout_ab with hlt | hgt
      · have hev_F : F_sh =ᶠ[𝓝 y] F1 := by
          filter_upwards [(isOpen_lt hF1_cd.continuous continuous_const).mem_nhds hlt] with z hz
          simp only [F_sh, hφ_le (F1 z) hz.le]; ring
        have hφ_d : deriv φ (F1 y) = 1 := by
          have hev : φ =ᶠ[𝓝 (F1 y)] id :=
            Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun s hs => hφ_le s (Set.mem_Iio.mp hs).le
          rw [hev.deriv_eq, deriv_id']
        rw [hev_F.fderiv_eq, hφ_d]; ring
      · have hev_F : F_sh =ᶠ[𝓝 y] F1 := by
          filter_upwards [(isOpen_lt continuous_const hF1_cd.continuous).mem_nhds hgt] with z hz
          simp only [F_sh, hφ_ge (F1 z) hz.le]; ring
        have hφ_d : deriv φ (F1 y) = 1 := by
          have hev : φ =ᶠ[𝓝 (F1 y)] id :=
            Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun s hs => hφ_ge s (Set.mem_Ioi.mp hs).le
          rw [hev.deriv_eq, deriv_id']
        rw [hev_F.fderiv_eq, hφ_d]; ring
  let r_sep : ℝ := r_top / 3
  refine ⟨F_sh, r_bot, r_out, r_sep, hr_bot_pos, hr_bot_lt, hr_out_pos, by dsimp [r_sep]; linarith,
    by dsimp [r_sep]; linarith, hFsh_cd,
    by rw [hFsh_ev_p2.eq_of_nhds], by have := hFsh_ev_p3.eq_of_nhds; linarith,
    hFsh_ev_p2, hFsh_ev_p3, ?_, ?_, ?_, ?_, ?_⟩
  · -- Support & clearance slab!
    intro y hy
    rcases hy with hrp | hy2_lo | hy2_hi | ⟨hy2_ctop, h34_le⟩
    · have hF1y : F1 y = y 2 := localBirth23Fun_eq_proj2_of_out hρ hδ (Or.inl (by linarith only [hrp, sq_pos_of_pos hρ]))
      simp [F_sh, hρ3_out_rp y hrp, hF1y]
    · have hF1y : F1 y = y 2 := localBirth23Fun_eq_proj2_of_out hρ hδ
        (Or.inr (by rw [abs_of_neg (by linarith only [hy2_lo, sq_pos_of_pos hρ, hδ])]; linarith only [hy2_lo, hδ]))
      have hle : F1 y ≤ a'' := by
        rw [hF1y]; linarith only [hy2_lo, hsp2_lo, ha_bds.1, ha_bds.2.1, ha'', hδρ, hδ]
      simp only [F_sh, hφ_le (F1 y) hle]; ring_nf; exact hF1y
    · have hF1y : F1 y = y 2 := hF1_eq_y2_of_ge y (by linarith only [hy2_hi, hsp2_lo, hρ_sq_small, hδ_small])
      have hge : b'' ≤ F1 y := by
        have hbhi : b_hi = s_p2 + 7 / 5 := rfl
        rw [hF1y]; linarith only [hy2_hi, hbhi, hb'', ha_bds.2.2.2.2.2.2]
      simp only [F_sh, hφ_ge (F1 y) hge]; ring_nf; exact hF1y
    · have hF1y : F1 y = y 2 := hF1_eq_y2_of_ge y (by dsimp [c_top] at hy2_ctop; linarith only [hy2_ctop, hδ])
      simp [F_sh, hρ3_clear y hy2_ctop h34_le, hF1y]
  · -- Strict ascent of `X1` on `F_sh`!
    intro y
    rw [hFsh_deriv y]
    have hcoeff_pos : 0 < (1 - ρ3 y) + ρ3 y * deriv φ (F1 y) := by
      have hI := hρ3_Icc y; have hdp := hφ_pos (F1 y)
      by_cases h0 : ρ3 y = 0
      · rw [h0]; norm_num
      · have hp : 0 < ρ3 y := lt_of_le_of_ne hI.1 (Ne.symm h0)
        nlinarith only [hI.1, hI.2, hdp, hp]
    have hF1_pos := fderiv_localBirth23Fun_birthGradVF_nonneg_and_pos_iff hρ hδ hM hsmall y
    refine ⟨mul_nonneg hcoeff_pos.le hF1_pos.1, ?_⟩
    rw [mul_pos_iff_of_pos_left hcoeff_pos]
    exact hF1_pos.2
  · -- Exact critical set `{p2, p3}`!
    intro y
    constructor
    · intro h0
      have hzero : fderiv ℝ F_sh y (X1 y) = 0 := by rw [h0]; rfl
      have hcoeff_pos : 0 < (1 - ρ3 y) + ρ3 y * deriv φ (F1 y) := by
        have hI := hρ3_Icc y; have hdp := hφ_pos (F1 y)
        by_cases h0' : ρ3 y = 0
        · rw [h0']; norm_num
        · have hp : 0 < ρ3 y := lt_of_le_of_ne hI.1 (Ne.symm h0')
          nlinarith only [hI.1, hI.2, hdp, hp]
      rw [hFsh_deriv y] at hzero
      have hF1_z : fderiv ℝ F1 y (X1 y) = 0 := (mul_eq_zero.mp hzero).resolve_left hcoeff_pos.ne'
      have hnot_pos : ¬ (0 < fderiv ℝ F1 y (X1 y)) := by linarith only [hF1_z]
      rw [(fderiv_localBirth23Fun_birthGradVF_nonneg_and_pos_iff hρ hδ hM hsmall y).2] at hnot_pos
      tauto
    · rintro (rfl | rfl)
      · rw [hFsh_ev_p2.fderiv_eq]
        exact (localBirth23Fun_critical_iff hρ hδ hM hsmall p2).mpr (Or.inl rfl)
      · rw [hFsh_ev_p3.fderiv_eq, fderiv_add_const]
        exact (localBirth23Fun_critical_iff hρ hδ hM hsmall p3).mpr (Or.inr rfl)
  · intro θ
    obtain ⟨γ, h0, hd, _, htend⟩ := hbot_circle θ
    exact ⟨γ, h0, hd, htend⟩
  · exact ⟨γ_pos, γ_neg, hγpos_0, hγpos_deriv, hγpos_tend, hγneg_0, hγneg_deriv, hγneg_tend⟩

/-- **Single `(2, 3)` Birth-and-Shift Local Model in `ℝ⁵` (`exists_single_23_pair_box_A1`)**:
For every `ε ∈ (0, 1/100]`, produces a smooth `(F, X)` on `ℝ⁵` equal to `(y 2, e₂)` outside
`{birthRPerpSq < (1/32)², y 2 ∈ (-ε, 7/5)}`, with `X = e₂` outside `{birthRPerpSq < (1/32)², |y 2| < ε}`,
horizontal clearance slab `{ε ≤ y 2 ∧ y 3 ^ 2 + y 4 ^ 2 ≤ r_sep ^ 2}` where `F = y 2`,
EXACTLY TWO Morse critical points `p₂` (index `2`, height `0`) and `p₃` (index `3`, height `11/10`),
two bottom stable rays entering at `(±r_bot, 0, -ε, 0, 0)`, and two top unstable rays exiting at
`(0, 0, +ε, ±r_out, 0)` with `0 < r_out < r_sep < 1/32`. -/
theorem exists_single_23_pair_box_A1 {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 100) :
    ∃ (F : Euc5 → ℝ) (X : Euc5 → Euc5) (p₂ p₃ : Euc5) (r_bot r_out r_sep : ℝ),
      0 < r_bot ∧ r_bot < 1 / 32 ∧
      0 < r_out ∧ r_out < r_sep ∧ r_sep < 1 / 32 ∧
      ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ X ∧
      p₂ ≠ p₃ ∧
      birthRPerpSq p₂ < (1 / 32) ^ 2 ∧ |p₂ 2| < ε ∧
      birthRPerpSq p₃ < (1 / 32) ^ 2 ∧ |p₃ 2| < ε ∧
      F p₂ = 0 ∧ F p₃ = 11 / 10 ∧
      (∀ y : Euc5, (1 / 32 : ℝ) ^ 2 ≤ birthRPerpSq y ∨ ε ≤ |y 2| → X y = mkEuc5 0 0 1 0 0) ∧
      (∀ y : Euc5, (1 / 32 : ℝ) ^ 2 ≤ birthRPerpSq y ∨ y 2 ≤ -ε ∨ (7 / 5 : ℝ) ≤ y 2 ∨
        (ε ≤ y 2 ∧ y 3 ^ 2 + y 4 ^ 2 ≤ r_sep ^ 2) → F y = y 2) ∧
      (∀ y : Euc5, 0 ≤ fderiv ℝ F y (X y) ∧ (0 < fderiv ℝ F y (X y) ↔ y ≠ p₂ ∧ y ≠ p₃)) ∧
      (∀ y : Euc5, fderiv ℝ F y = 0 ↔ y = p₂ ∨ y = p₃) ∧
      (∃ φ₂ : OpenPartialHomeomorph Euc5 Euc5,
        p₂ ∈ φ₂.source ∧ φ₂ p₂ = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₂ φ₂.source ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₂.symm φ₂.target ∧
        ∀ z ∈ φ₂.target, F (φ₂.symm z) = F p₂ + morseQuad 2 5 z) ∧
      (∃ φ₃ : OpenPartialHomeomorph Euc5 Euc5,
        p₃ ∈ φ₃.source ∧ φ₃ p₃ = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₃ φ₃.source ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₃.symm φ₃.target ∧
        ∀ z ∈ φ₃.target, F (φ₃.symm z) = F p₃ + morseQuad 3 5 z) ∧
      (∃ γ_in_pos γ_in_neg : ℝ → Euc5,
        γ_in_pos 0 = mkEuc5 r_bot 0 (-ε) 0 0 ∧
        (∀ t : ℝ, 0 ≤ t → HasDerivAt γ_in_pos (X (γ_in_pos t)) t) ∧
        Tendsto γ_in_pos atTop (𝓝 p₂) ∧
        γ_in_neg 0 = mkEuc5 (-r_bot) 0 (-ε) 0 0 ∧
        (∀ t : ℝ, 0 ≤ t → HasDerivAt γ_in_neg (X (γ_in_neg t)) t) ∧
        Tendsto γ_in_neg atTop (𝓝 p₂)) ∧
      (∃ γ_out_pos γ_out_neg : ℝ → Euc5,
        γ_out_pos 0 = mkEuc5 0 0 ε r_out 0 ∧
        (∀ t : ℝ, t ≤ 0 → HasDerivAt γ_out_pos (X (γ_out_pos t)) t) ∧
        Tendsto γ_out_pos atBot (𝓝 p₂) ∧
        γ_out_neg 0 = mkEuc5 0 0 ε (-r_out) 0 ∧
        (∀ t : ℝ, t ≤ 0 → HasDerivAt γ_out_neg (X (γ_out_neg t)) t) ∧
        Tendsto γ_out_neg atBot (𝓝 p₂)) := by
  obtain ⟨M, hM_pos, hM⟩ := exists_smoothTransition_deriv_bound_A1
  let ρ : ℝ := min (Real.sqrt (ε / 4)) (1 / 128)
  have hρ_pos : 0 < ρ := lt_min (Real.sqrt_pos.mpr (by positivity)) (by norm_num)
  have hρ_small : ρ < 1 / 64 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hρ_sq_le : ρ ^ 2 ≤ ε / 4 := by
    have h1 : ρ ≤ Real.sqrt (ε / 4) := min_le_left _ _
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ε / 4)]
  let δ : ℝ := ρ ^ 2 / (40 * (M + 2))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hsmall : 8 * M * δ < ρ ^ 2 := by
    dsimp [δ]
    have h1 : 8 * M * (ρ ^ 2 / (40 * (M + 2))) = (8 * M / (40 * (M + 2))) * ρ ^ 2 := by ring
    rw [h1]
    have hfrac : 8 * M / (40 * (M + 2)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith [sq_pos_of_pos hρ_pos]
  have hδρ : 40 * δ < ρ ^ 2 := by
    dsimp [δ]
    have h1 : 40 * (ρ ^ 2 / (40 * (M + 2))) = (1 / (M + 2)) * ρ ^ 2 := by field_simp [show M + 2 ≠ 0 by linarith]
    rw [h1]
    have hfrac : 1 / (M + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith [sq_pos_of_pos hρ_pos]
  obtain ⟨F_sh, r_bot, r_out, r_sep, hr_bot_pos, hr_bot_lt, hr_out_pos, hr_out_lt, hr_sep_lt,
    hFsh_cd, hFsh_p2, hFsh_p3, hFsh_ev_p2, hFsh_ev_p3, hFsh_out, hFsh_asc, hFsh_crit, hbot, hout⟩ :=
    exists_unshifted_23_pair_A1 hρ_pos hρ_small hδ_pos hM hsmall hδρ
  let s_p2 : ℝ := localBirth23Fun ρ δ (localBirth23_p2 δ)
  have hcb := localBirth23Fun_crit_bounds hρ_pos hδ_pos
  have hsp2_abs : |s_p2| ≤ 11 * δ / 4 := by
    rw [abs_le]; exact ⟨hcb.1, by linarith [hcb.2.1, hcb.2.2]⟩
  have h3ρ_sq : 3 * ρ ^ 2 < (1 / 32 : ℝ) ^ 2 := by nlinarith
  have hshift_small : ρ ^ 2 + 12 * δ < ε / 2 := by linarith
  -- Shifted coordinates `y ↦ y + s_p2 • e₂`.
  let e2 : Euc5 := mkEuc5 0 0 1 0 0
  let F : Euc5 → ℝ := fun y => F_sh (y + s_p2 • e2) - s_p2
  let X : Euc5 → Euc5 := fun y => birthGradVF ρ δ (y + s_p2 • e2)
  let p₂ : Euc5 := localBirth23_p2 δ - s_p2 • e2
  let p₃ : Euc5 := localBirth23_p3 δ - s_p2 • e2
  have htr_cd : ContDiff ℝ ∞ (fun y : Euc5 => y + s_p2 • e2) := contDiff_id.add contDiff_const
  have hF_cd : ContDiff ℝ ∞ F := (hFsh_cd.comp htr_cd).sub contDiff_const
  have hX_cd : ContDiff ℝ ∞ X := (contDiff_birthGradVF ρ δ).comp htr_cd
  have hF_fderiv : ∀ y : Euc5, fderiv ℝ F y = fderiv ℝ F_sh (y + s_p2 • e2) := fun y => by
    have h1 : HasFDerivAt (fun z : Euc5 => z + s_p2 • e2) (ContinuousLinearMap.id ℝ Euc5) y := by
      simpa using (hasFDerivAt_id y).add_const (s_p2 • e2)
    have h2 := ((hFsh_cd.differentiable (by simp) _).hasFDerivAt.comp y h1).sub_const s_p2
    simpa using h2.fderiv
  have hp2_add : p₂ + s_p2 • e2 = localBirth23_p2 δ := sub_add_cancel _ _
  have hp3_add : p₃ + s_p2 • e2 = localBirth23_p3 δ := sub_add_cancel _ _
  have hp2_ne_p3 : p₂ ≠ p₃ := fun h => by
    have h1 := congrArg (fun z : Euc5 => (z + s_p2 • e2) 2) h
    rw [hp2_add, hp3_add] at h1; simp [localBirth23_p2, localBirth23_p3] at h1; linarith
  -- Transport Morse charts from `localBirth23Fun_morse_indices`!
  obtain ⟨⟨φ₂₀, hp2_src₀, hφ2_0, hφ2_sm, hφ2s_sm, hφ2_q⟩,
          ⟨φ₃₀, hp3_src₀, hφ3_0, hφ3_sm, hφ3s_sm, hφ3_q⟩⟩ :=
    localBirth23Fun_morse_indices hρ_pos hδ_pos
  -- Shrink `φ₂₀` onto open set `V₂` where `F_sh = localBirth23Fun`, and compose with translation `y ↦ y + s_p2 • e₂`.
  have hmorse2 : ∃ φ₂ : OpenPartialHomeomorph Euc5 Euc5,
      p₂ ∈ φ₂.source ∧ φ₂ p₂ = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₂ φ₂.source ∧
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₂.symm φ₂.target ∧
      ∀ z ∈ φ₂.target, F (φ₂.symm z) = F p₂ + morseQuad 2 5 z := by
    obtain ⟨V₂, hV2_sub, hV2_open, hp2_V2⟩ := _root_.eventually_nhds_iff.mp hFsh_ev_p2
    let trH : Homeomorph Euc5 Euc5 := Homeomorph.addRight (s_p2 • e2)
    let φ₂_restr := φ₂₀.restr (φ₂₀.source ∩ V₂)
    let φ₂ : OpenPartialHomeomorph Euc5 Euc5 := trH.transOpenPartialHomeomorph φ₂_restr
    have hsrc2 : φ₂_restr.source = φ₂₀.source ∩ V₂ := by
      rw [OpenPartialHomeomorph.restr_source, (φ₂₀.open_source.inter hV2_open).interior_eq]
      exact Set.inter_eq_right.mpr Set.inter_subset_left
    have hp2_in_r : localBirth23_p2 δ ∈ φ₂_restr.source := by
      rw [hsrc2]; exact ⟨hp2_src₀, hp2_V2⟩
    have htgt2 : φ₂.target ⊆ φ₂₀.target := fun z hz => by
      have hz' : z ∈ φ₂_restr.target := by simpa [φ₂, trH] using hz
      exact hz'.1
    have htr_sm : ContMDiff (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ trH := htr_cd.contMDiff
    have htr_inv_sm : ContMDiff (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ trH.symm :=
      (contDiff_id.sub contDiff_const).contMDiff
    refine ⟨φ₂, by simpa [φ₂, trH, hp2_add] using hp2_in_r,
      by simp [φ₂, φ₂_restr, trH, hp2_add, hφ2_0],
      (hφ2_sm.mono (Set.inter_subset_left : φ₂₀.source ∩ V₂ ⊆ φ₂₀.source)).comp htr_sm.contMDiffOn (fun x hx => by
        have hx' : trH x ∈ φ₂_restr.source := by simpa [φ₂, trH] using hx
        rw [hsrc2] at hx'; exact hx'),
      (htr_inv_sm.contMDiffOn (s := Set.univ)).comp (hφ2s_sm.mono htgt2) (fun _ _ => Set.mem_univ _),
      fun z hz => ?_⟩
    have hz_r : z ∈ φ₂_restr.target := by simpa [φ₂, trH] using hz
    have hz_src : φ₂_restr.symm z ∈ φ₂_restr.source := φ₂_restr.map_target hz_r
    have hz_V2 : φ₂₀.symm z ∈ V₂ := by rw [hsrc2] at hz_src; exact hz_src.2
    have hz_tgt0 : z ∈ φ₂₀.target := htgt2 hz
    have hsymm_eq : φ₂.symm z + s_p2 • e2 = φ₂₀.symm z := by
      change (φ₂₀.symm z - s_p2 • e2) + s_p2 • e2 = φ₂₀.symm z; exact sub_add_cancel _ _
    change F_sh (φ₂.symm z + s_p2 • e2) - s_p2 = (F_sh (p₂ + s_p2 • e2) - s_p2) + morseQuad 2 5 z
    rw [hsymm_eq, hp2_add, hFsh_p2, hV2_sub _ hz_V2, hφ2_q z hz_tgt0]
    dsimp [s_p2]; ring
  have hmorse3 : ∃ φ₃ : OpenPartialHomeomorph Euc5 Euc5,
      p₃ ∈ φ₃.source ∧ φ₃ p₃ = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₃ φ₃.source ∧
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₃.symm φ₃.target ∧
      ∀ z ∈ φ₃.target, F (φ₃.symm z) = F p₃ + morseQuad 3 5 z := by
    obtain ⟨V₃, hV3_sub, hV3_open, hp3_V3⟩ := _root_.eventually_nhds_iff.mp hFsh_ev_p3
    let trH : Homeomorph Euc5 Euc5 := Homeomorph.addRight (s_p2 • e2)
    let φ₃_restr := φ₃₀.restr (φ₃₀.source ∩ V₃)
    let φ₃ : OpenPartialHomeomorph Euc5 Euc5 := trH.transOpenPartialHomeomorph φ₃_restr
    have hsrc3 : φ₃_restr.source = φ₃₀.source ∩ V₃ := by
      rw [OpenPartialHomeomorph.restr_source, (φ₃₀.open_source.inter hV3_open).interior_eq]
      exact Set.inter_eq_right.mpr Set.inter_subset_left
    have hp3_in_r : localBirth23_p3 δ ∈ φ₃_restr.source := by
      rw [hsrc3]; exact ⟨hp3_src₀, hp3_V3⟩
    have htgt3 : φ₃.target ⊆ φ₃₀.target := fun z hz => by
      have hz' : z ∈ φ₃_restr.target := by simpa [φ₃, trH] using hz
      exact hz'.1
    have htr_sm : ContMDiff (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ trH := htr_cd.contMDiff
    have htr_inv_sm : ContMDiff (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ trH.symm :=
      (contDiff_id.sub contDiff_const).contMDiff
    refine ⟨φ₃, by simpa [φ₃, trH, hp3_add] using hp3_in_r,
      by simp [φ₃, φ₃_restr, trH, hp3_add, hφ3_0],
      (hφ3_sm.mono (Set.inter_subset_left : φ₃₀.source ∩ V₃ ⊆ φ₃₀.source)).comp htr_sm.contMDiffOn (fun x hx => by
        have hx' : trH x ∈ φ₃_restr.source := by simpa [φ₃, trH] using hx
        rw [hsrc3] at hx'; exact hx'),
      (htr_inv_sm.contMDiffOn (s := Set.univ)).comp (hφ3s_sm.mono htgt3) (fun _ _ => Set.mem_univ _),
      fun z hz => ?_⟩
    have hz_r : z ∈ φ₃_restr.target := by simpa [φ₃, trH] using hz
    have hz_src : φ₃_restr.symm z ∈ φ₃_restr.source := φ₃_restr.map_target hz_r
    have hz_V3 : φ₃₀.symm z ∈ V₃ := by rw [hsrc3] at hz_src; exact hz_src.2
    have hz_tgt0 : z ∈ φ₃₀.target := htgt3 hz
    have hsymm_eq : φ₃.symm z + s_p2 • e2 = φ₃₀.symm z := by
      change (φ₃₀.symm z - s_p2 • e2) + s_p2 • e2 = φ₃₀.symm z; exact sub_add_cancel _ _
    change F_sh (φ₃.symm z + s_p2 • e2) - s_p2 = (F_sh (p₃ + s_p2 • e2) - s_p2) + morseQuad 3 5 z
    rw [hsymm_eq, hp3_add, hFsh_p3, hV3_sub _ hz_V3]
    dsimp only
    rw [hφ3_q z hz_tgt0]
    ring
  -- Extend bottom stable rays from `-(ρ² + 7δ) - s_p2` down to `-ε` by vertical segments!
  let c_bot_sh : ℝ := -(ρ ^ 2 + 7 * δ) - s_p2
  let d_in : ℝ := c_bot_sh - (-ε)
  have hd_in_pos : 0 < d_in := by
    have := abs_le.mp hsp2_abs; dsimp [d_in, c_bot_sh]; linarith
  have hmk_in_ray : ∀ (θ : ℝ), ∃ γ : ℝ → Euc5,
      γ 0 = mkEuc5 (r_bot * Real.cos θ) (r_bot * Real.sin θ) (-ε) 0 0 ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivAt γ (X (γ t)) t) ∧
      Tendsto γ atTop (𝓝 p₂) := by
    intro θ
    obtain ⟨γ₀, hγ0_0, hγ0_d, hγ0_tend⟩ := hbot θ
    let γ : ℝ → Euc5 := fun t =>
      if t ≤ d_in then mkEuc5 (r_bot * Real.cos θ) (r_bot * Real.sin θ) (-ε + t) 0 0
      else γ₀ (t - d_in) - s_p2 • e2
    have hjoin : γ₀ 0 - s_p2 • e2 = mkEuc5 (r_bot * Real.cos θ) (r_bot * Real.sin θ) (-ε + d_in) 0 0 := by
      rw [hγ0_0]; apply euc5_ext <;> simp [e2, d_in, c_bot_sh]
    -- Near `t = d_in`, `γ₀ (t - d_in)` moves vertically along `e₂` since `(γ₀ 0) 2 = -(ρ² + 7δ) < -(ρ² + 2δ)`!
    have hγ0_near0 : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ s ∈ Set.Icc 0 η₀,
        γ₀ s = γ₀ 0 + s • e2 := by
      have hcont0 : ContinuousOn γ₀ (Set.Ici 0) := fun s hs => (hγ0_d s hs).continuousAt.continuousWithinAt
      have h0_lt : (γ₀ 0) 2 < -(ρ ^ 2 + 3 * δ) := by rw [hγ0_0]; simp; linarith
      have hopen : IsOpen {z : Euc5 | z 2 < -(ρ ^ 2 + 3 * δ)} :=
        isOpen_lt (EuclideanSpace.proj (2 : Fin 5) : Euc5 →L[ℝ] ℝ).continuous continuous_const
      have hev0 := (hcont0 0 (Set.mem_Ici.mpr le_rfl)).eventually (hopen.mem_nhds h0_lt)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev0
      obtain ⟨η₀, hη₀_pos, hη₀_ball⟩ := hev0
      refine ⟨η₀ / 2, half_pos hη₀_pos, fun s hs => ?_⟩
      have hd_const : ∀ u ∈ Set.Icc 0 s, HasDerivAt (fun τ => γ₀ τ - τ • e2) 0 u := fun u hu => by
        have hu_mem : dist u (0 : ℝ) < η₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; linarith [hu.2, hs.2]
        have hu_lt : (γ₀ u) 2 < -(ρ ^ 2 + 3 * δ) := hη₀_ball hu_mem hu.1
        have hX_e2 : birthGradVF ρ δ (γ₀ u) = e2 :=
          birthGradVF_eq_e2_of_out hρ_pos hδ_pos (Or.inr (by
            rw [abs_of_neg (by linarith [sq_pos_of_pos hρ_pos, hδ_pos])]; linarith))
        have h1 := hγ0_d u hu.1; rw [hX_e2] at h1
        have h2 : HasDerivAt (fun τ : ℝ => τ • e2) e2 u := by simpa using (hasDerivAt_id' u).smul_const e2
        have hsub := h1.fun_sub h2; rwa [sub_self] at hsub
      have hEq := const_on_Icc_of_hasDerivAt_zero hd_const ⟨hs.1, le_rfl⟩ ⟨le_rfl, hs.1⟩
      simp only [zero_smul, sub_zero] at hEq
      exact eq_add_of_sub_eq hEq
    obtain ⟨η₀, hη₀_pos, hγ0_lin⟩ := hγ0_near0
    refine ⟨γ, by simp [γ, hd_in_pos.le], fun t ht => ?_, ?_⟩
    · by_cases hlt : t < d_in
      · have hev : γ =ᶠ[𝓝 t] fun s => mkEuc5 (r_bot * Real.cos θ) (r_bot * Real.sin θ) (-ε + s) 0 0 := by
          filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs; simp [γ, (Set.mem_Iio.mp hs).le]
        have hX_e2 : X (γ t) = e2 := by
          dsimp [X]; apply birthGradVF_eq_e2_of_out hρ_pos hδ_pos; right
          have h2 : (γ t + s_p2 • e2) 2 = -ε + t + s_p2 := by simp [γ, hlt.le, e2]
          rw [h2, abs_of_neg (by dsimp [d_in, c_bot_sh] at hlt; linarith [sq_pos_of_pos hρ_pos, hδ_pos])]
          dsimp [d_in, c_bot_sh] at hlt; linarith
        rw [hX_e2]
        have hlin : HasDerivAt (fun s : ℝ => mkEuc5 (r_bot * Real.cos θ) (r_bot * Real.sin θ) (-ε + 0) 0 0 + s • e2) e2 t := by
          simpa using ((hasDerivAt_id' t).smul_const e2).const_add (mkEuc5 (r_bot * Real.cos θ) (r_bot * Real.sin θ) (-ε + 0) 0 0)
        exact hlin.congr_of_eventuallyEq (hev.mono fun s hs => by rw [hs]; apply euc5_ext <;> simp [e2])
      · by_cases hgt : d_in < t
        · have hev : γ =ᶠ[𝓝 t] fun s => γ₀ (s - d_in) - s_p2 • e2 := by
            filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs; simp [γ, not_le.mpr (Set.mem_Ioi.mp hs)]
          have h1 := (hγ0_d (t - d_in) (by linarith)).scomp t ((hasDerivAt_id' t).sub_const d_in)
          simp only [one_smul] at h1
          have h2 := h1.sub_const (s_p2 • e2)
          have hXt : X (γ t) = birthGradVF ρ δ (γ₀ (t - d_in)) := by
            simp [X, γ, not_le.mpr hgt, sub_add_cancel]
          rw [hXt]; exact h2.congr_of_eventuallyEq hev
        · have ht_eq : t = d_in := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
          subst ht_eq
          have hev : γ =ᶠ[𝓝 d_in] fun s => mkEuc5 (r_bot * Real.cos θ) (r_bot * Real.sin θ) (-ε + s) 0 0 := by
            filter_upwards [Ioo_mem_nhds (by linarith : d_in - η₀ < d_in) (by linarith : d_in < d_in + η₀)] with s hs
            by_cases hle : s ≤ d_in
            · simp [γ, hle]
            · push Not at hle
              simp only [γ, not_le.mpr hle, ↓reduceIte]
              rw [hγ0_lin (s - d_in) ⟨by linarith, by linarith [hs.1, hs.2]⟩, add_sub_right_comm, hjoin]
              apply euc5_ext <;> simp [e2]
          have hX_e2 : X (γ d_in) = e2 := by
            dsimp [X]; apply birthGradVF_eq_e2_of_out hρ_pos hδ_pos; right
            have h2 : (γ d_in + s_p2 • e2) 2 = -(ρ ^ 2 + 7 * δ) := by simp [γ, e2, d_in, c_bot_sh]
            rw [h2, abs_of_neg (by linarith [sq_pos_of_pos hρ_pos, hδ_pos])]; linarith
          rw [hX_e2]
          have hlin : HasDerivAt (fun s : ℝ => mkEuc5 (r_bot * Real.cos θ) (r_bot * Real.sin θ) (-ε + 0) 0 0 + s • e2) e2 d_in := by
            simpa using ((hasDerivAt_id' d_in).smul_const e2).const_add (mkEuc5 (r_bot * Real.cos θ) (r_bot * Real.sin θ) (-ε + 0) 0 0)
          exact hlin.congr_of_eventuallyEq (hev.mono fun s hs => by rw [hs]; apply euc5_ext <;> simp [e2])
    · have h1 : Tendsto (fun t : ℝ => γ₀ (t - d_in) - s_p2 • e2) atTop (𝓝 p₂) :=
        (hγ0_tend.comp (by rw [Filter.tendsto_atTop_atTop]; intro b; exact ⟨b + d_in, fun t ht => by linarith⟩)).sub tendsto_const_nhds
      exact h1.congr' (Filter.eventually_gt_atTop d_in |>.mono fun t ht => by simp [γ, not_le.mpr ht])
  -- Extend top unstable rays from `(ρ² + 7δ) - s_p2` up to `+ε` by vertical segments!
  let c_top_sh : ℝ := (ρ ^ 2 + 7 * δ) - s_p2
  let d_out : ℝ := ε - c_top_sh
  have hd_out_pos : 0 < d_out := by
    have := abs_le.mp hsp2_abs; dsimp [d_out, c_top_sh]; linarith
  obtain ⟨γp₀, γn₀, hγp0_0, hγp0_d, hγp0_tend, hγn0_0, hγn0_d, hγn0_tend⟩ := hout
  have hextend_top : ∀ (r_val : ℝ) (γ₀ : ℝ → Euc5),
      γ₀ 0 = mkEuc5 0 0 (ρ ^ 2 + 7 * δ) r_val 0 →
      (∀ t : ℝ, t ≤ 0 → HasDerivAt γ₀ (birthGradVF ρ δ (γ₀ t)) t) →
      Tendsto γ₀ atBot (𝓝 (localBirth23_p2 δ)) →
      ∃ γ : ℝ → Euc5,
        γ 0 = mkEuc5 0 0 ε r_val 0 ∧
        (∀ t : ℝ, t ≤ 0 → HasDerivAt γ (X (γ t)) t) ∧
        Tendsto γ atBot (𝓝 p₂) := by
    intro r_val γ₀ hγ0_0 hγ0_d hγ0_tend
    let γ : ℝ → Euc5 := fun t =>
      if -d_out ≤ t then mkEuc5 0 0 (ε + t) r_val 0
      else γ₀ (t + d_out) - s_p2 • e2
    have hjoin : γ₀ 0 - s_p2 • e2 = mkEuc5 0 0 (ε + (-d_out)) r_val 0 := by
      rw [hγ0_0]; apply euc5_ext <;> simp [e2, d_out, c_top_sh]
    have hγ0_near0 : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ s ∈ Set.Icc (-η₀) 0, γ₀ s = γ₀ 0 + s • e2 := by
      have hcont0 : ContinuousOn γ₀ (Set.Iic 0) := fun s hs => (hγ0_d s hs).continuousAt.continuousWithinAt
      have h0_gt : ρ ^ 2 + 3 * δ < (γ₀ 0) 2 := by rw [hγ0_0]; simp; linarith
      have hopen : IsOpen {z : Euc5 | ρ ^ 2 + 3 * δ < z 2} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 5) : Euc5 →L[ℝ] ℝ).continuous
      have hev0 := (hcont0 0 (Set.mem_Iic.mpr le_rfl)).eventually (hopen.mem_nhds h0_gt)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev0
      obtain ⟨η₀, hη₀_pos, hη₀_ball⟩ := hev0
      refine ⟨η₀ / 2, half_pos hη₀_pos, fun s hs => ?_⟩
      have hd_const : ∀ u ∈ Set.Icc s 0, HasDerivAt (fun τ => γ₀ τ - τ • e2) 0 u := fun u hu => by
        have hu_mem : dist u (0 : ℝ) < η₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonpos hu.2]; linarith [hu.1, hs.1]
        have hu_gt : ρ ^ 2 + 3 * δ < (γ₀ u) 2 := hη₀_ball hu_mem hu.2
        have hX_e2 : birthGradVF ρ δ (γ₀ u) = e2 :=
          birthGradVF_eq_e2_of_out hρ_pos hδ_pos (Or.inr (by
            rw [abs_of_pos (by linarith [sq_pos_of_pos hρ_pos, hδ_pos])]; linarith))
        have h1 := hγ0_d u hu.2; rw [hX_e2] at h1
        have h2 : HasDerivAt (fun τ : ℝ => τ • e2) e2 u := by simpa using (hasDerivAt_id' u).smul_const e2
        have hsub := h1.fun_sub h2; rwa [sub_self] at hsub
      have hEq := const_on_Icc_of_hasDerivAt_zero hd_const ⟨le_rfl, hs.2⟩ ⟨hs.2, le_rfl⟩
      simp only [zero_smul, sub_zero] at hEq
      exact eq_add_of_sub_eq hEq
    obtain ⟨η₀, hη₀_pos, hγ0_lin⟩ := hγ0_near0
    refine ⟨γ, by simp [γ, hd_out_pos.le], fun t ht => ?_, ?_⟩
    · by_cases hgt : -d_out < t
      · have hev : γ =ᶠ[𝓝 t] fun s => mkEuc5 0 0 (ε + s) r_val 0 := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs; simp [γ, (Set.mem_Ioi.mp hs).le]
        have hX_e2 : X (γ t) = e2 := by
          dsimp [X]; apply birthGradVF_eq_e2_of_out hρ_pos hδ_pos; right
          have h2 : (γ t + s_p2 • e2) 2 = ε + t + s_p2 := by simp [γ, hgt.le, e2]
          rw [h2, abs_of_pos (by dsimp [d_out, c_top_sh] at hgt; linarith [sq_pos_of_pos hρ_pos, hδ_pos])]
          dsimp [d_out, c_top_sh] at hgt; linarith
        rw [hX_e2]
        have hlin : HasDerivAt (fun s : ℝ => mkEuc5 0 0 ε r_val 0 + s • e2) e2 t := by
          simpa using ((hasDerivAt_id' t).smul_const e2).const_add (mkEuc5 0 0 ε r_val 0)
        exact hlin.congr_of_eventuallyEq (hev.mono fun s hs => by rw [hs]; apply euc5_ext <;> simp [e2])
      · by_cases hlt : t < -d_out
        · have hev : γ =ᶠ[𝓝 t] fun s => γ₀ (s + d_out) - s_p2 • e2 := by
            filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs; simp [γ, not_le.mpr (Set.mem_Iio.mp hs)]
          have h1 := (hγ0_d (t + d_out) (by linarith)).scomp t ((hasDerivAt_id' t).add_const d_out)
          simp only [one_smul] at h1
          have h2 := h1.sub_const (s_p2 • e2)
          have hXt : X (γ t) = birthGradVF ρ δ (γ₀ (t + d_out)) := by
            simp [X, γ, not_le.mpr hlt, sub_add_cancel]
          rw [hXt]; exact h2.congr_of_eventuallyEq hev
        · have ht_eq : t = -d_out := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
          subst ht_eq
          have hev : γ =ᶠ[𝓝 (-d_out)] fun s => mkEuc5 0 0 (ε + s) r_val 0 := by
            filter_upwards [Ioo_mem_nhds (by linarith : -d_out - η₀ < -d_out) (by linarith : -d_out < -d_out + η₀)] with s hs
            by_cases hge : -d_out ≤ s
            · simp [γ, hge]
            · push Not at hge
              simp only [γ, not_le.mpr hge, ↓reduceIte]
              rw [hγ0_lin (s + d_out) ⟨by linarith [hs.1, hs.2], by linarith⟩, add_sub_right_comm, hjoin]
              apply euc5_ext <;> simp [e2]; ring
          have hX_e2 : X (γ (-d_out)) = e2 := by
            dsimp [X]; apply birthGradVF_eq_e2_of_out hρ_pos hδ_pos; right
            have h2 : (γ (-d_out) + s_p2 • e2) 2 = ρ ^ 2 + 7 * δ := by simp [γ, e2, d_out, c_top_sh]
            rw [h2, abs_of_pos (by linarith [sq_pos_of_pos hρ_pos, hδ_pos])]; linarith
          rw [hX_e2]
          have hlin : HasDerivAt (fun s : ℝ => mkEuc5 0 0 ε r_val 0 + s • e2) e2 (-d_out) := by
            simpa using ((hasDerivAt_id' (-d_out)).smul_const e2).const_add (mkEuc5 0 0 ε r_val 0)
          exact hlin.congr_of_eventuallyEq (hev.mono fun s hs => by rw [hs]; apply euc5_ext <;> simp [e2])
    · have h1 : Tendsto (fun t : ℝ => γ₀ (t + d_out) - s_p2 • e2) atBot (𝓝 p₂) :=
        (hγ0_tend.comp (by rw [Filter.tendsto_atBot_atBot]; intro b; exact ⟨b - d_out, fun t ht => by linarith⟩)).sub tendsto_const_nhds
      exact h1.congr' (Filter.eventually_lt_atBot (-d_out) |>.mono fun t ht => by simp [γ, not_le.mpr ht])
  obtain ⟨γ_in_pos, hginp_0, hginp_d, hginp_tend⟩ := hmk_in_ray 0
  obtain ⟨γ_in_neg, hginn_0, hginn_d, hginn_tend⟩ := hmk_in_ray Real.pi
  obtain ⟨γ_out_pos, hgoutp_0, hgoutp_d, hgoutp_tend⟩ := hextend_top r_out γp₀ hγp0_0 hγp0_d hγp0_tend
  obtain ⟨γ_out_neg, hgoutn_0, hgoutn_d, hgoutn_tend⟩ := hextend_top (-r_out) γn₀ hγn0_0 hγn0_d hγn0_tend
  refine ⟨F, X, p₂, p₃, r_bot, r_out, r_sep,
    hr_bot_pos, hr_bot_lt.trans (by linarith),
    hr_out_pos, hr_out_lt, hr_sep_lt.trans (by linarith),
    hF_cd, hX_cd, hp2_ne_p3,
    by simp [birthRPerpSq, p₂, localBirth23_p2, e2],
    by have := abs_le.mp hsp2_abs; simp [p₂, localBirth23_p2, e2, abs_lt]; constructor <;> linarith,
    by simp [birthRPerpSq, p₃, localBirth23_p3, e2],
    by have := abs_le.mp hsp2_abs; simp [p₃, localBirth23_p3, e2, abs_lt]; constructor <;> linarith,
    by dsimp [F, s_p2]; rw [hp2_add, hFsh_p2]; ring,
    by dsimp [F, s_p2]; rw [hp3_add, hFsh_p3]; ring,
    ?_, ?_, ?_, ?_, hmorse2, hmorse3,
    ⟨γ_in_pos, γ_in_neg, by simpa using hginp_0, hginp_d, hginp_tend, by simpa using hginn_0, hginn_d, hginn_tend⟩,
    ⟨γ_out_pos, γ_out_neg, hgoutp_0, hgoutp_d, hgoutp_tend, hgoutn_0, hgoutn_d, hgoutn_tend⟩⟩
  · -- `X y = e₂` outside `{birthRPerpSq < (1/32)², |y 2| < ε}`
    intro y hy
    dsimp [X]; apply birthGradVF_eq_e2_of_out hρ_pos hδ_pos
    rcases hy with hrp | hy2
    · left; have : birthRPerpSq (y + s_p2 • e2) = birthRPerpSq y := by simp [birthRPerpSq, e2]
      rw [this]; linarith
    · right; have h2 : (y + s_p2 • e2) 2 = y 2 + s_p2 := by simp [e2]
      rw [h2]; have := abs_le.mp hsp2_abs
      rcases le_or_gt 0 (y 2) with hnn | hneg
      · rw [abs_of_nonneg hnn] at hy2
        rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg hneg] at hy2
        rw [abs_of_neg (by linarith)]; linarith
  · -- `F y = y 2` outside / on clearance slab
    intro y hy
    have hFsh_eq : F_sh (y + s_p2 • e2) = (y + s_p2 • e2) 2 := by
      apply hFsh_out
      rcases hy with hrp | hy2_lo | hy2_hi | ⟨hy2_hi, h34_le⟩
      · left; have : birthRPerpSq (y + s_p2 • e2) = birthRPerpSq y := by simp [birthRPerpSq, e2]
        rw [this]; linarith
      · right; left; have := abs_le.mp hsp2_abs; simp [e2]; linarith
      · right; right; left; simp [e2]; linarith
      · right; right; right
        have := abs_le.mp hsp2_abs
        exact ⟨by simp [e2]; linarith, by simpa [e2] using h34_le⟩
    dsimp [F]; rw [hFsh_eq]; simp [e2]
  · -- Strict ascent of `X` on `F`
    intro y
    rw [hF_fderiv y]
    have h1 := hFsh_asc (y + s_p2 • e2)
    refine ⟨h1.1, h1.2.trans ?_⟩
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨fun h => h2 (by rw [h, hp2_add]), fun h => h3 (by rw [h, hp3_add])⟩
    · rintro ⟨h2, h3⟩
      exact ⟨fun h => h2 (by rw [← hp2_add] at h; exact add_right_cancel h),
             fun h => h3 (by rw [← hp3_add] at h; exact add_right_cancel h)⟩
  · -- Exact critical set `{p₂, p₃}`
    intro y
    rw [hF_fderiv y, hFsh_crit (y + s_p2 • e2)]
    constructor
    · rintro (h | h)
      · left; rw [← hp2_add] at h; exact add_right_cancel h
      · right; rw [← hp3_add] at h; exact add_right_cancel h
    · rintro (rfl | rfl)
      · exact Or.inl hp2_add
      · exact Or.inr hp3_add

#print axioms exists_single_23_pair_box_A1

end BirthPairModelA1

end Poincare4DModern.Outer
