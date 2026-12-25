import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingManifoldBirth5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCancelFull5D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 1B Swarm Trade 02A — `morseGrad2`-Adapted Simultaneous 5D `(2, 3)` Birth

Upgrades the local `(2, 3)` birth model `(localBirth23Fun, birthGradVF)` from
`HandleTradingBirthLift5D` / `HandleTradingManifoldBirth5D` with an explicit compactly supported
`e₂`-only tweak near both `p₂` and `p₃` so that:
1. `V_adapt` is globally `C^∞`, globally Lipschitz, agrees with `birthGradVF` outside two tiny
   disjoint balls around `p₂` and `p₃` (and everywhere on `{f ≤ -4δ} ∪ {f ≥ 4δ}`), and is strictly
   gradient-like for `localBirth23Fun` everywhere off `{p₂, p₃}`.
2. In explicit Morse charts `φ₂, φ₃`, `V_adapt` is **identically** `morseGrad2 2` on
   `closedBall 0 r_m2` around `p₂` and **identically** `morseGrad2 3` on `closedBall 0 r_m3`
   around `p₃`.
3. `p₂` retains BOTH forward existence AND converse uniqueness of the exact bottom round attaching
   circle `{(r_bot cos θ, r_bot sin θ, -(ρ² + 7δ), 0, 0)}` (connecting directly to the local
   `φ₂`-attaching circle), and `p₃` connects its local `φ₃`-unstable circle directly to the exact
   top round circle `{(0, 0, ρ² + 7δ, r_top cos θ, r_top sin θ)}`.
4. `w2_swarm_simultaneous_adapted_23_birth_5d` lifts this to any locally finite pairwise-disjoint
   family of regular neighborhoods in a smooth Hausdorff 5-manifold, and
   `w2_swarm_reverse_morseGrad2_3_to_2_5d` converts a reversed `morseGrad2 3` chart into a forward
   `morseGrad2 2` chart.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

open private exists_localBirth23_1d_morseChart from
  Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingLocalModels5D

/-! ## Part 1 — Euclidean `morseGrad2`-Adapted `(2, 3)` Birth Vector Field -/

section Part1AdaptedBirthEuc

private lemma contDiff_mkEuc5' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f0 f1 f2 f3 f4 : E → ℝ}
    (h0 : ContDiff ℝ ∞ f0) (h1 : ContDiff ℝ ∞ f1) (h2 : ContDiff ℝ ∞ f2)
    (h3 : ContDiff ℝ ∞ f3) (h4 : ContDiff ℝ ∞ f4) :
    ContDiff ℝ ∞ (fun x => mkEuc5 (f0 x) (f1 x) (f2 x) (f3 x) (f4 x)) := by
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : ContDiff ℝ ∞ (fun x => ![f0 x, f1 x, f2 x, f3 x, f4 x]) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  exact toEuc.contDiff.comp hpi

private lemma contDiffOn_mkEuc5' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f0 f1 f2 f3 f4 : E → ℝ}
    (h0 : ContDiffOn ℝ ∞ f0 s) (h1 : ContDiffOn ℝ ∞ f1 s) (h2 : ContDiffOn ℝ ∞ f2 s)
    (h3 : ContDiffOn ℝ ∞ f3 s) (h4 : ContDiffOn ℝ ∞ f4 s) :
    ContDiffOn ℝ ∞ (fun x => mkEuc5 (f0 x) (f1 x) (f2 x) (f3 x) (f4 x)) s := by
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : ContDiffOn ℝ ∞ (fun x => ![f0 x, f1 x, f2 x, f3 x, f4 x]) s := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  exact toEuc.contDiff.comp_contDiffOn hpi

private lemma hasDerivAt_mkEuc5' {f0 f1 f2 f3 f4 : ℝ → ℝ} {d0 d1 d2 d3 d4 t : ℝ}
    (h0 : HasDerivAt f0 d0 t) (h1 : HasDerivAt f1 d1 t) (h2 : HasDerivAt f2 d2 t)
    (h3 : HasDerivAt f3 d3 t) (h4 : HasDerivAt f4 d4 t) :
    HasDerivAt (fun s => mkEuc5 (f0 s) (f1 s) (f2 s) (f3 s) (f4 s))
      (mkEuc5 d0 d1 d2 d3 d4) t := by
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : HasDerivAt (fun s => ![f0 s, f1 s, f2 s, f3 s, f4 s]) ![d0, d1, d2, d3, d4] t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  exact toEuc.hasFDerivAt.comp_hasDerivAt t hpi

/-- `SO(2)` rotation in the `(y₃, y₄)` plane. -/
def rot34 (θ : ℝ) (y : Euc5) : Euc5 :=
  mkEuc5 (y 0) (y 1) (y 2)
    (Real.cos θ * y 3 - Real.sin θ * y 4)
    (Real.sin θ * y 3 + Real.cos θ * y 4)

/-- Reflection `(y₃, y₄) ↦ (y₃, -y₄)` in `ℝ⁵`. -/
private def refl4 (y : Euc5) : Euc5 :=
  mkEuc5 (y 0) (y 1) (y 2) (y 3) (-y 4)

/-- Reflection `(y₀, y₁) ↦ (-y₀, -y₁)` in `ℝ⁵`. -/
private def refl01 (y : Euc5) : Euc5 :=
  mkEuc5 (-y 0) (-y 1) (y 2) (y 3) (y 4)

lemma norm_rot34 (θ : ℝ) (y : Euc5) : ‖rot34 θ y‖ = ‖y‖ := by
  have hsq : ‖rot34 θ y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_euc5, norm_sq_euc5]
    simp only [rot34, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
    have hcs := Real.sin_sq_add_cos_sq θ
    nlinarith
  nlinarith [norm_nonneg (rot34 θ y), norm_nonneg y]

private lemma norm_refl4 (y : Euc5) : ‖refl4 y‖ = ‖y‖ := by
  have hsq : ‖refl4 y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_euc5, norm_sq_euc5]
    simp only [refl4, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]; ring
  nlinarith [norm_nonneg (refl4 y), norm_nonneg y]

private lemma norm_refl01 (y : Euc5) : ‖refl01 y‖ = ‖y‖ := by
  have hsq : ‖refl01 y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_euc5, norm_sq_euc5]
    simp only [refl01, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]; ring
  nlinarith [norm_nonneg (refl01 y), norm_nonneg y]

lemma birthRPerpSq_rot34 (θ : ℝ) (y : Euc5) : birthRPerpSq (rot34 θ y) = birthRPerpSq y := by
  simp only [birthRPerpSq, rot34, mkEuc5_zero, mkEuc5_one, mkEuc5_three, mkEuc5_four]
  have hcs := Real.sin_sq_add_cos_sq θ
  nlinarith

lemma birthXShift_rot34 (θ : ℝ) (y : Euc5) : birthXShift (rot34 θ y) = birthXShift y := by
  simp only [birthXShift, rot34, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
  have hcs := Real.sin_sq_add_cos_sq θ
  nlinarith

lemma localBirth23Fun_rot34 (ρ δ θ : ℝ) (y : Euc5) :
    localBirth23Fun ρ δ (rot34 θ y) = localBirth23Fun ρ δ y := by
  unfold localBirth23Fun; rw [birthRPerpSq_rot34, birthXShift_rot34]; rfl

/-- `rot34` commutes with this shape of vector field. Stated for arbitrary coefficients, so that the kernel never
unfolds the explicit formulas. -/
private lemma rot34_form (θ : ℝ) (a c d : ℝ) (y : Euc5) :
    mkEuc5 (a * rot34 θ y 0) (a * rot34 θ y 1) c (d * rot34 θ y 3) (d * rot34 θ y 4) =
      rot34 θ (mkEuc5 (a * y 0) (a * y 1) c (d * y 3) (d * y 4)) := by
  apply euc5_ext <;> simp [rot34] <;> ring

/-- `rot34` is linear. Stated for arbitrary vectors, so that the kernel never unfolds explicit coordinates. -/
private lemma rot34_comb (θ : ℝ) (a b : ℝ) (u v : Euc5) :
    a • rot34 θ u + b • rot34 θ v = rot34 θ (a • u + b • v) := by
  apply euc5_ext <;> simp [rot34] <;> ring

lemma birthGradVF_rot34 (ρ δ θ : ℝ) (y : Euc5) :
    birthGradVF ρ δ (rot34 θ y) = rot34 θ (birthGradVF ρ δ y) := by
  have hcut : birthInnerCut ρ δ (rot34 θ y) = birthInnerCut ρ δ y := by
    unfold birthInnerCut; rw [birthRPerpSq_rot34]; rfl
  have hinner : birthInnerVF δ (rot34 θ y) = rot34 θ (birthInnerVF δ y) := by
    unfold birthInnerVF; rw [birthXShift_rot34, birthRPerpSq_rot34]
    exact rot34_form _ _ _ _ _
  have hgrad : gradLocalBirth23Fun ρ δ (rot34 θ y) = rot34 θ (gradLocalBirth23Fun ρ δ y) := by
    unfold gradLocalBirth23Fun; rw [birthRPerpSq_rot34, birthXShift_rot34]
    exact rot34_form _ _ _ _ _
  unfold birthGradVF; rw [hcut, hinner, hgrad]
  exact rot34_comb _ _ _ _ _

/-- `refl4` commutes with this shape of vector field. Stated for arbitrary coefficients, so that the kernel never
unfolds the explicit formulas. -/
private lemma refl4_form (a c d : ℝ) (y : Euc5) :
    mkEuc5 (a * refl4 y 0) (a * refl4 y 1) c (d * refl4 y 3) (d * refl4 y 4) =
      refl4 (mkEuc5 (a * y 0) (a * y 1) c (d * y 3) (d * y 4)) := by
  apply euc5_ext <;> simp [refl4] <;> ring

/-- `refl4` is linear. Stated for arbitrary vectors, so that the kernel never unfolds explicit coordinates. -/
private lemma refl4_comb (a b : ℝ) (u v : Euc5) :
    a • refl4 u + b • refl4 v = refl4 (a • u + b • v) := by
  apply euc5_ext <;> simp [refl4] <;> ring

private lemma birthGradVF_refl4 (ρ δ : ℝ) (y : Euc5) :
    birthGradVF ρ δ (refl4 y) = refl4 (birthGradVF ρ δ y) := by
  have hrp : birthRPerpSq (refl4 y) = birthRPerpSq y := by simp [birthRPerpSq, refl4]
  have hxs : birthXShift (refl4 y) = birthXShift y := by simp [birthXShift, refl4]
  have hcut : birthInnerCut ρ δ (refl4 y) = birthInnerCut ρ δ y := by
    unfold birthInnerCut; rw [hrp]; rfl
  have hinner : birthInnerVF δ (refl4 y) = refl4 (birthInnerVF δ y) := by
    unfold birthInnerVF; rw [hxs, hrp]
    exact refl4_form _ _ _ _
  have hgrad : gradLocalBirth23Fun ρ δ (refl4 y) = refl4 (gradLocalBirth23Fun ρ δ y) := by
    unfold gradLocalBirth23Fun; rw [hrp, hxs]
    exact refl4_form _ _ _ _
  unfold birthGradVF; rw [hcut, hinner, hgrad]
  exact refl4_comb _ _ _ _

/-- `refl01` commutes with this shape of vector field. Stated for arbitrary coefficients, so that the kernel never
unfolds the explicit formulas. -/
private lemma refl01_form (a c d : ℝ) (y : Euc5) :
    mkEuc5 (a * refl01 y 0) (a * refl01 y 1) c (d * refl01 y 3) (d * refl01 y 4) =
      refl01 (mkEuc5 (a * y 0) (a * y 1) c (d * y 3) (d * y 4)) := by
  apply euc5_ext <;> simp [refl01] <;> ring

/-- `refl01` is linear. Stated for arbitrary vectors, so that the kernel never unfolds explicit coordinates. -/
private lemma refl01_comb (a b : ℝ) (u v : Euc5) :
    a • refl01 u + b • refl01 v = refl01 (a • u + b • v) := by
  apply euc5_ext <;> simp [refl01] <;> ring

private lemma birthGradVF_refl01 (ρ δ : ℝ) (y : Euc5) :
    birthGradVF ρ δ (refl01 y) = refl01 (birthGradVF ρ δ y) := by
  have hrp : birthRPerpSq (refl01 y) = birthRPerpSq y := by simp [birthRPerpSq, refl01]
  have hxs : birthXShift (refl01 y) = birthXShift y := by simp [birthXShift, refl01]
  have hcut : birthInnerCut ρ δ (refl01 y) = birthInnerCut ρ δ y := by
    unfold birthInnerCut; rw [hrp]; rfl
  have hinner : birthInnerVF δ (refl01 y) = refl01 (birthInnerVF δ y) := by
    unfold birthInnerVF; rw [hxs, hrp]
    exact refl01_form _ _ _ _
  have hgrad : gradLocalBirth23Fun ρ δ (refl01 y) = refl01 (gradLocalBirth23Fun ρ δ y) := by
    unfold gradLocalBirth23Fun; rw [hrp, hxs]
    exact refl01_form _ _ _ _
  unfold birthGradVF; rw [hcut, hinner, hgrad]
  exact refl01_comb _ _ _ _

private def rot01CLM (θ : ℝ) : Euc5 →L[ℝ] Euc5 :=
  LinearMap.toContinuousLinearMap
    { toFun := rot01 θ
      map_add' := fun u v => by apply euc5_ext <;> simp [rot01] <;> ring
      map_smul' := fun r v => by apply euc5_ext <;> simp [rot01] <;> ring }

private def rot34CLM (θ : ℝ) : Euc5 →L[ℝ] Euc5 :=
  LinearMap.toContinuousLinearMap
    { toFun := rot34 θ
      map_add' := fun u v => by apply euc5_ext <;> simp [rot34] <;> ring
      map_smul' := fun r v => by apply euc5_ext <;> simp [rot34] <;> ring }

private lemma exists_polar_angle' {a b r : ℝ} (hr : 0 < r) (hsq : a ^ 2 + b ^ 2 = r ^ 2) :
    ∃ θ : ℝ, a = r * Real.cos θ ∧ b = r * Real.sin θ := by
  have hle1 : -1 ≤ a / r := by rw [le_div_iff₀ hr]; nlinarith [sq_nonneg b]
  have hge1 : a / r ≤ 1 := by rw [div_le_iff₀ hr]; nlinarith [sq_nonneg b]
  have hcos_arc : Real.cos (Real.arccos (a / r)) = a / r := Real.cos_arccos hle1 hge1
  have hsin_arc : Real.sin (Real.arccos (a / r)) = |b| / r := by
    rw [Real.sin_arccos]
    have h1 : 1 - (a / r) ^ 2 = (b / r) ^ 2 := by field_simp [hr.ne']; linarith
    rw [h1, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hr]
  by_cases hb : 0 ≤ b
  · refine ⟨Real.arccos (a / r), ?_, ?_⟩
    · rw [hcos_arc, mul_div_cancel₀ _ hr.ne']
    · rw [hsin_arc, abs_of_nonneg hb, mul_div_cancel₀ _ hr.ne']
  · refine ⟨-Real.arccos (a / r), ?_, ?_⟩
    · rw [Real.cos_neg, hcos_arc, mul_div_cancel₀ _ hr.ne']
    · rw [Real.sin_neg, hsin_arc, abs_of_neg (lt_of_not_ge hb)]; field_simp [hr.ne']

private lemma abs_localBirth23Fun_sub_proj2_le' {ρ δ : ℝ} (hδ : 0 < δ) (y : Euc5) :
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

private def swarmRadCut (R : ℝ) (y : Euc5) : ℝ :=
  Real.smoothTransition (((R + 1) ^ 2 - ‖y‖ ^ 2) / ((R + 1) ^ 2 - R ^ 2))

private lemma contDiff_swarmRadCut (R : ℝ) : ContDiff ℝ ∞ (swarmRadCut R) := by
  have hnsq : ContDiff ℝ ∞ (fun y : Euc5 => ‖y‖ ^ 2) := by
    have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun y : Euc5 => y i) := fun i =>
      (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff
    have heq : (fun y : Euc5 => ‖y‖ ^ 2) =
        fun y => y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 := funext norm_sq_euc5
    rw [heq]
    exact (((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hnsq).div_const _)

private lemma swarmRadCut_one {R : ℝ} (hR : 0 < R) {y : Euc5} (hy : ‖y‖ ≤ R) :
    swarmRadCut R y = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by nlinarith)]; nlinarith [norm_nonneg y]

private lemma swarmRadCut_zero {R : ℝ} (hR : 0 < R) {y : Euc5} (hy : R + 1 ≤ ‖y‖) :
    swarmRadCut R y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg y]) (by nlinarith)

private lemma sq_sqrt_mul_cos_add_sin {η : ℝ} (hη : 0 ≤ η) (θ : ℝ) :
    (Real.sqrt η * Real.cos θ) ^ 2 + (Real.sqrt η * Real.sin θ) ^ 2 = η := by
  calc (Real.sqrt η * Real.cos θ) ^ 2 + (Real.sqrt η * Real.sin θ) ^ 2
      = (Real.sqrt η) ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = η * 1 := by rw [Real.sq_sqrt hη, Real.sin_sq_add_cos_sq]
    _ = η := mul_one η

private lemma eq_of_sq_eq_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith

private lemma le_of_sq_le_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

private lemma eq_zero_of_sq_add_sq_le_zero {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 0) : a = 0 ∧ b = 0 :=
  ⟨sq_eq_zero_iff.mp (by linarith [sq_nonneg a, sq_nonneg b]),
   sq_eq_zero_iff.mp (by linarith [sq_nonneg a, sq_nonneg b])⟩

private lemma hasDerivAt_shift_add {f : ℝ → Euc5} {v : Euc5} {t c : ℝ}
    (hf : HasDerivAt f v (t + c)) :
    HasDerivAt (fun s => f (s + c)) v t := by
  have h1 : HasDerivAt (fun s : ℝ => s + c) 1 t := by simpa using (hasDerivAt_id' t).add_const c
  simpa [Function.comp_def] using hf.scomp t h1

private lemma hasDerivAt_sub_rev {f : ℝ → Euc5} {v : Euc5} {t c : ℝ}
    (hf : HasDerivAt f v (c - t)) :
    HasDerivAt (fun s => f (c - s)) (-v) t := by
  have h1 : HasDerivAt (fun s : ℝ => c - s) (-1) t := by simpa using (hasDerivAt_id' t).const_sub c
  simpa [Function.comp_def] using hf.scomp t h1

private lemma hasDerivAt_neg_rev {f : ℝ → Euc5} {v : Euc5} {t : ℝ}
    (hf : HasDerivAt f v (-t)) :
    HasDerivAt (fun s => f (-s)) (-v) t := by
  simpa [Function.comp_def] using hf.scomp t (hasDerivAt_neg t)

private lemma morseQuad_2_5 (z : Euc5) :
    morseQuad 2 5 z = -(z 0 ^ 2 + z 1 ^ 2) + (z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2) := by
  unfold morseQuad
  simp only [Finset.sum_filter, Fin.sum_univ_five]
  norm_num

private lemma morseQuad_3_5 (z : Euc5) :
    morseQuad 3 5 z = -(z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) + (z 3 ^ 2 + z 4 ^ 2) := by
  unfold morseQuad
  simp only [Finset.sum_filter, Fin.sum_univ_five]
  norm_num

set_option maxHeartbeats 600000 in
/-- Helper: build the local 5D Morse chart `φ` + `e₂`-only tweak term for either `p₂` (`k = 2,
s₀ = 3/4, sgn = 1`) or `p₃` (`k = 3, s₀ = -3/4, sgn = -1`), supported in a tiny compact ball
`K_m ⊆ {birthRPerpSq < ρ²/4, |y₂| < ρ²/2 + 2δ, sgn * birthXShift > 0, -4δ < f < 4δ, ‖y‖ < R/2}`. -/
private lemma exists_local_morseGrad2_tweak_one_crit {ρ δ R : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hδρ : 60 * δ < ρ ^ 2)
    (hbox_in : ρ + ρ ^ 2 + 12 * δ < R / 2)
    {k : ℕ} {s₀ sgn : ℝ}
    (hk : (k = 2 ∧ s₀ = 3 / 4 ∧ sgn = 1) ∨ (k = 3 ∧ s₀ = -(3 / 4) ∧ sgn = -1)) :
    let p_c : Euc5 := mkEuc5 0 0 (s₀ * δ) 0 0
    ∃ (φ : OpenPartialHomeomorph Euc5 Euc5) (r_m : ℝ) (β_m Δ₂ : Euc5 → ℝ),
      0 < r_m ∧
      p_c ∈ φ.source ∧ φ p_c = 0 ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      Metric.closedBall (0 : Euc5) (2 * r_m) ⊆ φ.target ∧
      (∀ y ∈ φ.source, birthRPerpSq y < ρ ^ 2 / 4 ∧ |y 2| < ρ ^ 2 / 2 + 2 * δ ∧
        0 < sgn * birthXShift y ∧ -4 * δ < localBirth23Fun ρ δ y ∧
        localBirth23Fun ρ δ y < 4 * δ ∧ ‖y‖ < R / 2) ∧
      (∀ z ∈ φ.target, localBirth23Fun ρ δ (φ.symm z) = localBirth23Fun ρ δ p_c + morseQuad k 5 z) ∧
      (∀ z ∈ φ.target, birthXShift (φ.symm z) = s₀ * δ ↔ z 2 = 0) ∧
      (∀ z ∈ φ.target, (φ.symm z) 0 = z 0 ∧ (φ.symm z) 1 = z 1 ∧
        (φ.symm z) 3 = z 3 ∧ (φ.symm z) 4 = z 4) ∧
      ContDiff ℝ ∞ β_m ∧ ContDiff ℝ ∞ Δ₂ ∧
      (∀ y, β_m y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y ∉ φ.symm '' Metric.closedBall (0 : Euc5) (3 * r_m / 2), β_m y = 0 ∧ Δ₂ y = 0) ∧
      (∀ z ∈ Metric.closedBall (0 : Euc5) r_m, β_m (φ.symm z) = 1) ∧
      (∀ y, birthXShift y = s₀ * δ → Δ₂ y = 0) ∧
      (∀ θ y, Δ₂ (rot01 θ y) = Δ₂ y ∧ Δ₂ (rot34 θ y) = Δ₂ y) ∧
      (∀ z ∈ Metric.closedBall (0 : Euc5) r_m,
        fderiv ℝ φ (φ.symm z) (birthGradVF ρ δ (φ.symm z) + Δ₂ (φ.symm z) • mkEuc5 0 0 1 0 0) =
          morseGrad2 k z) ∧
      (∀ y ∈ φ.source,
        0 ≤ fderiv ℝ (localBirth23Fun ρ δ) y (birthGradVF ρ δ y + Δ₂ y • mkEuc5 0 0 1 0 0) ∧
        (0 < fderiv ℝ (localBirth23Fun ρ δ) y (birthGradVF ρ δ y + Δ₂ y • mkEuc5 0 0 1 0 0) ↔
          y ≠ p_c)) := by
  intro p_c
  have hcase : (s₀ = 3 / 4 ∧ sgn = 1) ∨ (s₀ = -(3 / 4) ∧ sgn = -1) := by
    rcases hk with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  obtain ⟨ψ, hx₀_src, hψ_x₀, hψ_sm, hψs_sm, hψ_quad⟩ := exists_localBirth23_1d_morseChart hδ hcase
  -- Key 1D derivative identities on `ψ.source`:
  have hψ_deriv_ne : ∀ w ∈ ψ.source, deriv ψ w ≠ 0 := fun w hw => by
    have hd_ψ : HasDerivAt ψ (deriv ψ w) w :=
      ((hψ_sm.contDiffAt (ψ.open_source.mem_nhds hw)).differentiableAt (by simp)).hasDerivAt
    have hd_s : HasDerivAt ψ.symm (deriv ψ.symm (ψ w)) (ψ w) :=
      ((hψs_sm.contDiffAt (ψ.open_target.mem_nhds (ψ.map_source hw))).differentiableAt (by simp)).hasDerivAt
    have hcomp := hd_s.comp w hd_ψ
    have hev : (ψ.symm ∘ ψ) =ᶠ[𝓝 w] id :=
      Filter.eventually_of_mem (ψ.open_source.mem_nhds hw) fun z hz => ψ.left_inv hz
    have hid : HasDerivAt (ψ.symm ∘ ψ) 1 w := (hasDerivAt_id w).congr_of_eventuallyEq hev
    have hmul : deriv ψ.symm (ψ w) * deriv ψ w = 1 := hcomp.unique hid
    intro h0; rw [h0, mul_zero] at hmul; norm_num at hmul
  have hψ_g_deriv : ∀ w ∈ ψ.source,
      1 + birthDerivShift (w / δ) = 2 * sgn * ψ w * deriv ψ w := fun w hw => by
    let g : ℝ → ℝ := fun x => x + δ * birthDelta (x / δ)
    have hg_d : HasDerivAt g (1 + birthDerivShift (w / δ)) w := by
      have h1 : HasDerivAt (fun r : ℝ => r / δ) (1 / δ) w := by simpa using (hasDerivAt_id' w).div_const δ
      have h2 := ((hasDerivAt_birthDelta (w / δ)).comp w h1).const_mul δ
      have hsum := (hasDerivAt_id' w).add h2
      have hval : 1 + δ * (birthDerivShift (w / δ) * (1 / δ)) = 1 + birthDerivShift (w / δ) := by
        field_simp [hδ.ne']
      rwa [hval] at hsum
    have hev : g =ᶠ[𝓝 w] fun x => (s₀ * δ + δ * birthDelta s₀) + sgn * (ψ x) ^ 2 :=
      Filter.eventually_of_mem (ψ.open_source.mem_nhds hw) fun x hx => by
        have hq := hψ_quad (ψ x) (ψ.map_source hx)
        rwa [ψ.left_inv hx] at hq
    have hd_ψ : HasDerivAt ψ (deriv ψ w) w :=
      ((hψ_sm.contDiffAt (ψ.open_source.mem_nhds hw)).differentiableAt (by simp)).hasDerivAt
    have hrhs : HasDerivAt (fun x => (s₀ * δ + δ * birthDelta s₀) + sgn * (ψ x) ^ 2)
        (2 * sgn * ψ w * deriv ψ w) w := by
      have hsq := (hd_ψ.pow 2).const_mul sgn
      have hadd := hsq.const_add (s₀ * δ + δ * birthDelta s₀)
      have hval : sgn * (((2 : ℕ) : ℝ) * ψ w ^ (2 - 1) * deriv ψ w) = 2 * sgn * ψ w * deriv ψ w := by
        norm_num; ring
      rwa [hval] at hadd
    exact (hg_d.congr_of_eventuallyEq hev.symm).unique hrhs
  -- Build base 5D Morse chart `φ₀` and restrict to the open safe domain `src`:
  have hc_cont : ∀ i : Fin 5, Continuous (fun z : Euc5 => z i) := fun i =>
    (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
  have hc_cd : ∀ i : Fin 5, ContDiff ℝ ∞ (fun z : Euc5 => z i) := fun i =>
    (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff
  have hrp_cont : Continuous birthRPerpSq :=
    ((((hc_cont 0).pow 2).add ((hc_cont 1).pow 2)).add ((hc_cont 3).pow 2)).add ((hc_cont 4).pow 2)
  have hxs_cont : Continuous birthXShift :=
    ((hc_cont 2).add (((hc_cont 0).pow 2).add ((hc_cont 1).pow 2))).sub
      (((hc_cont 3).pow 2).add ((hc_cont 4).pow 2))
  have hxs_cd : ContDiff ℝ ∞ birthXShift :=
    ((hc_cd 2).add (((hc_cd 0).pow 2).add ((hc_cd 1).pow 2))).sub (((hc_cd 3).pow 2).add ((hc_cd 4).pow 2))
  let src0 : Set Euc5 := {y : Euc5 | birthRPerpSq y < ρ ^ 2 / 4 ∧ birthXShift y ∈ ψ.source}
  let tgt0 : Set Euc5 := {z : Euc5 | birthRPerpSq z < ρ ^ 2 / 4 ∧ z 2 ∈ ψ.target}
  let fwd : Euc5 → Euc5 := fun y => mkEuc5 (y 0) (y 1) (ψ (birthXShift y)) (y 3) (y 4)
  let bwd : Euc5 → Euc5 := fun z =>
    mkEuc5 (z 0) (z 1) (ψ.symm (z 2) - (z 0 ^ 2 + z 1 ^ 2) + (z 3 ^ 2 + z 4 ^ 2)) (z 3) (z 4)
  have hfwd_rp : ∀ y, birthRPerpSq (fwd y) = birthRPerpSq y := fun y => by simp [fwd, birthRPerpSq]
  have hbwd_rp : ∀ z, birthRPerpSq (bwd z) = birthRPerpSq z := fun z => by simp [bwd, birthRPerpSq]
  have hbwd_xs : ∀ z, birthXShift (bwd z) = ψ.symm (z 2) := fun z => by simp [bwd, birthXShift]; ring
  have hfwd_cd : ContDiffOn ℝ ∞ fwd src0 :=
    contDiffOn_mkEuc5' (hc_cd 0).contDiffOn (hc_cd 1).contDiffOn
      (hψ_sm.comp hxs_cd.contDiffOn fun _ hy => hy.2) (hc_cd 3).contDiffOn (hc_cd 4).contDiffOn
  have hbwd_cd : ContDiffOn ℝ ∞ bwd tgt0 :=
    contDiffOn_mkEuc5' (hc_cd 0).contDiffOn (hc_cd 1).contDiffOn
      (((hψs_sm.comp (hc_cd 2).contDiffOn fun _ hz => (by exact hz.2)).sub
        (((hc_cd 0).pow 2).add ((hc_cd 1).pow 2)).contDiffOn).add
        (((hc_cd 3).pow 2).add ((hc_cd 4).pow 2)).contDiffOn)
      (hc_cd 3).contDiffOn (hc_cd 4).contDiffOn
  let φ0 : OpenPartialHomeomorph Euc5 Euc5 :=
    { toFun := fwd
      invFun := bwd
      source := src0
      target := tgt0
      map_source' := fun y hy => ⟨by rw [hfwd_rp]; exact hy.1, ψ.map_source hy.2⟩
      map_target' := fun z hz => ⟨by rw [hbwd_rp]; exact hz.1, by rw [hbwd_xs]; exact ψ.map_target hz.2⟩
      left_inv' := fun y hy => by
        apply euc5_ext <;> simp [fwd, bwd]
        rw [ψ.left_inv hy.2]; unfold birthXShift; ring
      right_inv' := fun z hz => by
        apply euc5_ext
        · simp [fwd, bwd]
        · simp [fwd, bwd]
        · change ψ (birthXShift (bwd z)) = z 2; rw [hbwd_xs, ψ.right_inv hz.2]
        · simp [fwd, bwd]
        · simp [fwd, bwd]
      open_source := (isOpen_lt hrp_cont continuous_const).inter (ψ.open_source.preimage hxs_cont)
      open_target := (isOpen_lt hrp_cont continuous_const).inter (ψ.open_target.preimage (hc_cont 2))
      continuousOn_toFun := hfwd_cd.continuousOn
      continuousOn_invFun := hbwd_cd.continuousOn }
  let U_safe : Set Euc5 :=
    {y : Euc5 | |y 2| < ρ ^ 2 / 2 + 2 * δ ∧ 0 < sgn * birthXShift y ∧
      -4 * δ < localBirth23Fun ρ δ y ∧ localBirth23Fun ρ δ y < 4 * δ ∧ ‖y‖ < R / 2}
  have hUsafe_open : IsOpen U_safe :=
    (isOpen_lt (continuous_abs.comp (hc_cont 2)) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_const.mul hxs_cont)).inter
        ((isOpen_lt continuous_const (contDiff_localBirth23Fun ρ δ).continuous).inter
          ((isOpen_lt (contDiff_localBirth23Fun ρ δ).continuous continuous_const).inter
            (isOpen_lt continuous_norm continuous_const))))
  let φ : OpenPartialHomeomorph Euc5 Euc5 := φ0.restrOpen U_safe hUsafe_open
  have hcb := localBirth23Fun_crit_bounds hρ hδ
  have hp_in_src0 : p_c ∈ φ0.source := ⟨by simp [p_c, birthRPerpSq]; positivity,
    by simpa [p_c, birthXShift] using hx₀_src⟩
  have hp_in_safe : p_c ∈ U_safe := by
    have hpc_eq : p_c = localBirth23_p2 δ ∨ p_c = localBirth23_p3 δ := by
      rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · left; apply euc5_ext <;> simp [p_c, localBirth23_p2]; ring
      · right; apply euc5_ext <;> simp [p_c, localBirth23_p3]; ring
    have hf_bounds : -4 * δ < localBirth23Fun ρ δ p_c ∧ localBirth23Fun ρ δ p_c < 4 * δ := by
      rcases hpc_eq with h2 | h3 <;> [rw [h2]; rw [h3]] <;>
        exact ⟨by linarith [hcb.1, hcb.2.1], by linarith [hcb.2.1, hcb.2.2]⟩
    have hy2 : |p_c 2| < ρ ^ 2 / 2 + 2 * δ := by
      simp only [p_c, mkEuc5_two]
      rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rw [abs_of_pos (by positivity)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    have hsgn_xs : 0 < sgn * birthXShift p_c := by
      simp only [p_c, birthXShift, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
    have hnorm : ‖p_c‖ < R / 2 := by
      have hsq : ‖p_c‖ ^ 2 = (3 * δ / 4) ^ 2 := by
        rw [norm_sq_euc5]; rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [p_c] <;> ring
      nlinarith [norm_nonneg p_c, sq_nonneg ρ]
    exact ⟨hy2, hsgn_xs, hf_bounds.1, hf_bounds.2, hnorm⟩
  have hp_src : p_c ∈ φ.source := ⟨hp_in_src0, hp_in_safe⟩
  have hφ_p : φ p_c = 0 := by apply euc5_ext <;> simp [φ, φ0, fwd, p_c, birthXShift, hψ_x₀]
  have hφ_sm : ContDiffOn ℝ ∞ φ φ.source := hfwd_cd.mono (by exact fun _ hy => hy.1)
  have hφs_sm : ContDiffOn ℝ ∞ φ.symm φ.target := hbwd_cd.mono (by exact fun _ hz => hz.1)
  have h0_tgt : (0 : Euc5) ∈ φ.target := by rw [← hφ_p]; exact φ.map_source hp_src
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp φ.open_target 0 h0_tgt
  let r_m : ℝ := r₀ / 3
  have hrm_pos : 0 < r_m := by dsimp [r_m]; positivity
  have hcb_2rm : Metric.closedBall (0 : Euc5) (2 * r_m) ⊆ φ.target :=
    (Metric.closedBall_subset_ball (by dsimp [r_m]; linarith)).trans hr₀_sub
  -- `K_m` compact and contained in `φ.source`:
  let K_m : Set Euc5 := φ.symm '' Metric.closedBall (0 : Euc5) (3 * r_m / 2)
  have hKm_cpt : IsCompact K_m :=
    (isCompact_closedBall (0 : Euc5) (3 * r_m / 2)).image_of_continuousOn
      (φ.continuousOn_symm.mono ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb_2rm))
  have hKm_sub : K_m ⊆ φ.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact φ.map_target (hcb_2rm (Metric.closedBall_subset_closedBall (by linarith) hz))
  -- Bump `β_m` and `e₂`-perturbation `Δ₂`:
  let β_m : Euc5 → ℝ := fun y =>
    if y ∈ φ.source then
      Real.smoothTransition (((3 * r_m / 2) ^ 2 - ‖φ y‖ ^ 2) / ((3 * r_m / 2) ^ 2 - r_m ^ 2))
    else 0
  let Δ₂ : Euc5 → ℝ := fun y =>
    if y ∈ φ.source then
      β_m y * (2 * sgn * ψ (birthXShift y) / deriv ψ (birthXShift y) -
        (1 + birthDerivShift (birthXShift y / δ)))
    else 0
  have hβ_Icc : ∀ y, β_m y ∈ Set.Icc (0 : ℝ) 1 := fun y => by
    dsimp only [β_m]; split_ifs
    · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hβ_out : ∀ y ∉ K_m, β_m y = 0 := fun y hy => by
    dsimp only [β_m]; split_ifs with hys
    · apply Real.smoothTransition.zero_of_nonpos
      have hgt : 3 * r_m / 2 < ‖φ y‖ := by
        by_contra hle; push Not at hle
        exact hy ⟨φ y, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, φ.left_inv hys⟩
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (φ y)]) (by nlinarith)
    · rfl
  have hΔ_out : ∀ y ∉ K_m, Δ₂ y = 0 := fun y hy => by
    dsimp only [Δ₂]; split_ifs
    · rw [hβ_out y hy, zero_mul]
    · rfl
  have hβ_one : ∀ z ∈ Metric.closedBall (0 : Euc5) r_m, β_m (φ.symm z) = 1 := fun z hz => by
    have hzt : z ∈ φ.target := hcb_2rm (Metric.closedBall_subset_closedBall (by linarith) hz)
    have hys : φ.symm z ∈ φ.source := φ.map_target hzt
    dsimp only [β_m]; simp only [hys, ↓reduceIte, φ.right_inv hzt]
    apply Real.smoothTransition.one_of_one_le
    have hzn : ‖z‖ ≤ r_m := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    rw [le_div_iff₀ (by nlinarith)]; nlinarith [norm_nonneg z]
  have hβ_cd : ContDiff ℝ ∞ β_m := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hys : y ∈ φ.source
    · have hnsq_cd : ContDiff ℝ ∞ (fun z : Euc5 => ‖z‖ ^ 2) := by
        have heq : (fun z : Euc5 => ‖z‖ ^ 2) = fun z => z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2 :=
          funext norm_sq_euc5
        rw [heq]; exact (((((hc_cd 0).pow 2).add ((hc_cd 1).pow 2)).add ((hc_cd 2).pow 2)).add ((hc_cd 3).pow 2)).add ((hc_cd 4).pow 2)
      have hcd_in : ContDiffAt ℝ ∞ (fun x => Real.smoothTransition
          (((3 * r_m / 2) ^ 2 - ‖φ x‖ ^ 2) / ((3 * r_m / 2) ^ 2 - r_m ^ 2))) y :=
        (Real.smoothTransition.contDiff.comp ((contDiff_const.sub hnsq_cd).div_const _)).contDiffAt.comp y
          (hφ_sm.contDiffAt (φ.open_source.mem_nhds hys))
      exact hcd_in.congr_of_eventuallyEq
        (Filter.eventually_of_mem (φ.open_source.mem_nhds hys) fun x hx => by simp [β_m, hx])
    · have hyK : y ∉ K_m := fun h => hys (hKm_sub h)
      exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hKm_cpt.isClosed.isOpen_compl.mem_nhds hyK) fun x hx => hβ_out x hx)
  have hΔ_cd : ContDiff ℝ ∞ Δ₂ := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hys : y ∈ φ.source
    · have hxs_mem : birthXShift y ∈ ψ.source := hys.1.2
      have hψ_at : ContDiffAt ℝ ∞ (fun x => ψ (birthXShift x)) y :=
        (hψ_sm.contDiffAt (ψ.open_source.mem_nhds hxs_mem)).comp y hxs_cd.contDiffAt
      have hdψ_at : ContDiffAt ℝ ∞ (fun x => deriv ψ (birthXShift x)) y :=
        ((hψ_sm.deriv_of_isOpen ψ.open_source (m := ∞) (by simp)).contDiffAt
          (ψ.open_source.mem_nhds hxs_mem)).comp y hxs_cd.contDiffAt
      have hne : deriv ψ (birthXShift y) ≠ 0 := hψ_deriv_ne _ hxs_mem
      have hcd_in : ContDiffAt ℝ ∞ (fun x => β_m x *
          (2 * sgn * ψ (birthXShift x) / deriv ψ (birthXShift x) -
            (1 + birthDerivShift (birthXShift x / δ)))) y :=
        hβ_cd.contDiffAt.mul (((contDiffAt_const.mul hψ_at).div hdψ_at hne).sub
          (contDiffAt_const.add (contDiff_birthDerivShift.contDiffAt.comp y (hxs_cd.div_const δ).contDiffAt)))
      exact hcd_in.congr_of_eventuallyEq
        (Filter.eventually_of_mem (φ.open_source.mem_nhds hys) fun x hx => by simp [Δ₂, hx])
    · have hyK : y ∉ K_m := fun h => hys (hKm_sub h)
      exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hKm_cpt.isClosed.isOpen_compl.mem_nhds hyK) fun x hx => hΔ_out x hx)
  -- `Δ₂ y = 0` whenever `birthXShift y = s₀ * δ`:
  have hΔ_xs0 : ∀ y, birthXShift y = s₀ * δ → Δ₂ y = 0 := fun y hxs => by
    dsimp only [Δ₂]; split_ifs
    · have hdiv : birthXShift y / δ = s₀ := by rw [hxs]; field_simp [hδ.ne']
      have hd0 : 1 + birthDerivShift s₀ = 0 := by
        rw [one_add_birthDerivShift_eq_zero_iff]; rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      rw [hdiv, hxs, hψ_x₀, hd0]; ring
    · rfl
  -- Rotation invariance of `φ.source`, `‖φ y‖`, `β_m`, `Δ₂` under `rot01` and `rot34`:
  have hsrc_rot01 : ∀ θ y, rot01 θ y ∈ φ.source ↔ y ∈ φ.source := fun θ y => by
    change (birthRPerpSq (rot01 θ y) < ρ ^ 2 / 4 ∧ birthXShift (rot01 θ y) ∈ ψ.source) ∧
      (|rot01 θ y 2| < ρ ^ 2 / 2 + 2 * δ ∧ 0 < sgn * birthXShift (rot01 θ y) ∧
        -4 * δ < localBirth23Fun ρ δ (rot01 θ y) ∧ localBirth23Fun ρ δ (rot01 θ y) < 4 * δ ∧
        ‖rot01 θ y‖ < R / 2) ↔ _
    rw [birthRPerpSq_rot01, birthXShift_rot01, localBirth23Fun_rot01, norm_rot01]; rfl
  have hsrc_rot34 : ∀ θ y, rot34 θ y ∈ φ.source ↔ y ∈ φ.source := fun θ y => by
    change (birthRPerpSq (rot34 θ y) < ρ ^ 2 / 4 ∧ birthXShift (rot34 θ y) ∈ ψ.source) ∧
      (|rot34 θ y 2| < ρ ^ 2 / 2 + 2 * δ ∧ 0 < sgn * birthXShift (rot34 θ y) ∧
        -4 * δ < localBirth23Fun ρ δ (rot34 θ y) ∧ localBirth23Fun ρ δ (rot34 θ y) < 4 * δ ∧
        ‖rot34 θ y‖ < R / 2) ↔ _
    rw [birthRPerpSq_rot34, birthXShift_rot34, localBirth23Fun_rot34, norm_rot34]; rfl
  have hφ_rot01 : ∀ θ y, φ (rot01 θ y) = rot01 θ (φ y) := fun θ y => by
    change fwd (rot01 θ y) = rot01 θ (fwd y)
    apply euc5_ext
    · simp [fwd, rot01]
    · simp [fwd, rot01]
    · change ψ (birthXShift (rot01 θ y)) = ψ (birthXShift y); rw [birthXShift_rot01]
    · simp [fwd, rot01]
    · simp [fwd, rot01]
  have hφ_rot34 : ∀ θ y, φ (rot34 θ y) = rot34 θ (φ y) := fun θ y => by
    change fwd (rot34 θ y) = rot34 θ (fwd y)
    apply euc5_ext
    · simp [fwd, rot34]
    · simp [fwd, rot34]
    · change ψ (birthXShift (rot34 θ y)) = ψ (birthXShift y); rw [birthXShift_rot34]
    · simp [fwd, rot34]
    · simp [fwd, rot34]
  have hΔ_rot : ∀ θ y, Δ₂ (rot01 θ y) = Δ₂ y ∧ Δ₂ (rot34 θ y) = Δ₂ y := fun θ y => by
    constructor
    · dsimp only [Δ₂, β_m]
      by_cases hy : y ∈ φ.source
      · have hy' : rot01 θ y ∈ φ.source := (hsrc_rot01 θ y).mpr hy
        simp only [hy, hy', ↓reduceIte, hφ_rot01, norm_rot01, birthXShift_rot01]
      · have hy' : rot01 θ y ∉ φ.source := fun h => hy ((hsrc_rot01 θ y).mp h)
        simp only [hy, hy', ↓reduceIte]
    · dsimp only [Δ₂, β_m]
      by_cases hy : y ∈ φ.source
      · have hy' : rot34 θ y ∈ φ.source := (hsrc_rot34 θ y).mpr hy
        simp only [hy, hy', ↓reduceIte, hφ_rot34, norm_rot34, birthXShift_rot34]
      · have hy' : rot34 θ y ∉ φ.source := fun h => hy ((hsrc_rot34 θ y).mp h)
        simp only [hy, hy', ↓reduceIte]
  -- Quadratic form identity on `φ.target`:
  have hφ_quad : ∀ z ∈ φ.target,
      localBirth23Fun ρ δ (φ.symm z) = localBirth23Fun ρ δ p_c + morseQuad k 5 z := fun z hz => by
    have hrb : birthRadBump ρ (birthRPerpSq (bwd z)) = 1 :=
      birthRadBump_one_of_le hρ (by linarith [hbwd_rp z, hz.1.1, sq_nonneg ρ])
    have hp_val : localBirth23Fun ρ δ p_c = s₀ * δ + δ * birthDelta s₀ := by
      unfold localBirth23Fun
      have hr0 : birthRPerpSq p_c = 0 := by simp [birthRPerpSq, p_c]
      have hx0 : birthXShift p_c / δ = s₀ := by simp [birthXShift, p_c]; field_simp [hδ.ne']
      rw [hr0, birthRadBump_one_of_le hρ (by positivity), one_mul, hx0]; simp [p_c]
    change localBirth23Fun ρ δ (bwd z) = _
    rw [hp_val]; unfold localBirth23Fun; rw [hrb, one_mul, hbwd_xs]
    have hq := hψ_quad (z 2) hz.1.2
    have hmk : bwd z 2 = ψ.symm (z 2) - (z 0 ^ 2 + z 1 ^ 2) + (z 3 ^ 2 + z 4 ^ 2) := rfl
    rw [hmk]
    have hmorse : morseQuad k 5 z = -(z 0 ^ 2) - z 1 ^ 2 + sgn * z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2 := by
      unfold morseQuad
      rcases hk with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;>
        simp [Finset.sum_filter, Fin.sum_univ_five] <;> ring
    rw [hmorse]; linarith
  -- Exact `fderiv ℝ φ` formula on `closedBall 0 r_m`:
  have hφ_morseGrad2 : ∀ z ∈ Metric.closedBall (0 : Euc5) r_m,
      fderiv ℝ φ (φ.symm z) (birthGradVF ρ δ (φ.symm z) + Δ₂ (φ.symm z) • mkEuc5 0 0 1 0 0) =
        morseGrad2 k z := fun z hz => by
    have hzt : z ∈ φ.target := hcb_2rm (Metric.closedBall_subset_closedBall (by linarith) hz)
    have hy_src : φ.symm z ∈ φ.source := φ.map_target hzt
    set y := φ.symm z
    have hβ1 : β_m y = 1 := hβ_one z hz
    have hcut1 : birthInnerCut ρ δ y = 1 :=
      birthInnerCut_one_of_mem hρ hy_src.1.1.le hy_src.2.1.le
    have hbg_eq : birthGradVF ρ δ y = birthInnerVF δ y := by
      rw [birthGradVF, hcut1, one_smul, sub_self, zero_smul, add_zero]
    have hΔ_eq : Δ₂ y = 2 * sgn * ψ (birthXShift y) / deriv ψ (birthXShift y) -
        (1 + birthDerivShift (birthXShift y / δ)) := by
      simp only [Δ₂, hy_src, ↓reduceIte, hβ1, one_mul]
    set v := birthGradVF ρ δ y + Δ₂ y • mkEuc5 0 0 1 0 0
    have hv_coords : v 0 = -2 * y 0 ∧ v 1 = -2 * y 1 ∧
        v 2 = 2 * sgn * ψ (birthXShift y) / deriv ψ (birthXShift y) + 4 * birthRPerpSq y ∧
        v 3 = 2 * y 3 ∧ v 4 = 2 * y 4 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [v, hbg_eq, hΔ_eq, birthInnerVF] <;> ring
    have hxs_y : birthXShift y ∈ ψ.source := hy_src.1.2
    have hfd_xs : HasFDerivAt birthXShift
        ((EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ) +
         ((2 * y 0) • (EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ) +
          (2 * y 1) • (EuclideanSpace.proj 1 : Euc5 →L[ℝ] ℝ)) -
         ((2 * y 3) • (EuclideanSpace.proj 3 : Euc5 →L[ℝ] ℝ) +
          (2 * y 4) • (EuclideanSpace.proj 4 : Euc5 →L[ℝ] ℝ))) y := by
      have hp : ∀ i : Fin 5, HasFDerivAt (fun w : Euc5 => w i) (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ) y :=
        fun i => (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).hasFDerivAt
      have hsq : ∀ i : Fin 5, HasFDerivAt (fun w : Euc5 => w i ^ 2)
          ((2 * y i) • (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ)) y := fun i => by
        have h := (hp i).pow 2
        have hle : ((2 : ℕ) • y i ^ (2 - 1)) • (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ) =
            (2 * y i) • (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ) := by simp [nsmul_eq_mul, pow_one]
        rwa [hle] at h
      exact ((hp 2).add ((hsq 0).add (hsq 1))).sub ((hsq 3).add (hsq 4))
    have hd_ψ : HasDerivAt ψ (deriv ψ (birthXShift y)) (birthXShift y) :=
      ((hψ_sm.contDiffAt (ψ.open_source.mem_nhds hxs_y)).differentiableAt (by simp)).hasDerivAt
    have hfd_c2 := hd_ψ.comp_hasFDerivAt y hfd_xs
    let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
      (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
    have hfd_fwd : HasFDerivAt fwd
        (toEuc.toContinuousLinearMap.comp (ContinuousLinearMap.pi
          ![(EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ),
            (EuclideanSpace.proj 1 : Euc5 →L[ℝ] ℝ),
            deriv ψ (birthXShift y) • ((EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ) +
              ((2 * y 0) • (EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ) +
               (2 * y 1) • (EuclideanSpace.proj 1 : Euc5 →L[ℝ] ℝ)) -
              ((2 * y 3) • (EuclideanSpace.proj 3 : Euc5 →L[ℝ] ℝ) +
               (2 * y 4) • (EuclideanSpace.proj 4 : Euc5 →L[ℝ] ℝ))),
            (EuclideanSpace.proj 3 : Euc5 →L[ℝ] ℝ),
            (EuclideanSpace.proj 4 : Euc5 →L[ℝ] ℝ)])) y := by
      refine toEuc.hasFDerivAt.comp y (hasFDerivAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ).hasFDerivAt
      · exact (EuclideanSpace.proj 1 : Euc5 →L[ℝ] ℝ).hasFDerivAt
      · exact hfd_c2
      · exact (EuclideanSpace.proj 3 : Euc5 →L[ℝ] ℝ).hasFDerivAt
      · exact (EuclideanSpace.proj 4 : Euc5 →L[ℝ] ℝ).hasFDerivAt
    have hfd_eq : fderiv ℝ φ y = fderiv ℝ fwd y := rfl
    rw [hfd_eq, hfd_fwd.fderiv]
    have hy_z : y 0 = z 0 ∧ y 1 = z 1 ∧ ψ (birthXShift y) = z 2 ∧ y 3 = z 3 ∧ y 4 = z 4 := by
      have hφy : fwd y = z := φ.right_inv hzt
      exact ⟨by simpa [fwd] using congrArg (fun u : Euc5 => u 0) hφy,
        by simpa [fwd] using congrArg (fun u : Euc5 => u 1) hφy,
        by simpa [fwd] using congrArg (fun u : Euc5 => u 2) hφy,
        by simpa [fwd] using congrArg (fun u : Euc5 => u 3) hφy,
        by simpa [fwd] using congrArg (fun u : Euc5 => u 4) hφy⟩
    have hd_ne : deriv ψ (birthXShift y) ≠ 0 := hψ_deriv_ne _ hxs_y
    apply euc5_ext
    · change v 0 = morseGrad2 k z 0
      rw [hv_coords.1, hy_z.1]
      rcases hk with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> simp [morseGrad2, morseGradVec]
    · change v 1 = morseGrad2 k z 1
      rw [hv_coords.2.1, hy_z.2.1]
      rcases hk with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> simp [morseGrad2, morseGradVec]
    · change deriv ψ (birthXShift y) * (v 2 + (2 * y 0 * v 0 + 2 * y 1 * v 1) -
        (2 * y 3 * v 3 + 2 * y 4 * v 4)) = morseGrad2 k z 2
      have hlin : v 2 + (2 * y 0 * v 0 + 2 * y 1 * v 1) - (2 * y 3 * v 3 + 2 * y 4 * v 4) =
          2 * sgn * ψ (birthXShift y) / deriv ψ (birthXShift y) := by
        rw [hv_coords.1, hv_coords.2.1, hv_coords.2.2.1, hv_coords.2.2.2.1, hv_coords.2.2.2.2]
        unfold birthRPerpSq; ring
      rw [hlin, mul_div_cancel₀ _ hd_ne, hy_z.2.2.1]
      rcases hk with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;> simp [morseGrad2, morseGradVec] <;> ring
    · change v 3 = morseGrad2 k z 3
      rw [hv_coords.2.2.2.1, hy_z.2.2.2.1]
      rcases hk with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> simp [morseGrad2, morseGradVec]
    · change v 4 = morseGrad2 k z 4
      rw [hv_coords.2.2.2.2, hy_z.2.2.2.2]
      rcases hk with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> simp [morseGrad2, morseGradVec]
  -- Strict gradient-likeness on `φ.source`:
  have hgrad_pos : ∀ y ∈ φ.source,
      0 ≤ fderiv ℝ (localBirth23Fun ρ δ) y (birthGradVF ρ δ y + Δ₂ y • mkEuc5 0 0 1 0 0) ∧
      (0 < fderiv ℝ (localBirth23Fun ρ δ) y (birthGradVF ρ δ y + Δ₂ y • mkEuc5 0 0 1 0 0) ↔
        y ≠ p_c) := fun y hys => by
    rw [(hasFDerivAt_localBirth23Fun ρ hδ y).fderiv, innerSL_apply_apply]
    have hcut1 : birthInnerCut ρ δ y = 1 := birthInnerCut_one_of_mem hρ hys.1.1.le hys.2.1.le
    have hb1 : birthRadBump ρ (birthRPerpSq y) = 1 :=
      birthRadBump_one_of_le hρ (by linarith [hys.1.1, sq_nonneg ρ])
    have hb'0 : deriv (birthRadBump ρ) (birthRPerpSq y) = 0 := by
      have hev : birthRadBump ρ =ᶠ[𝓝 (birthRPerpSq y)] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds (by linarith [hys.1.1, sq_nonneg ρ] : birthRPerpSq y < ρ ^ 2 / 2))
          fun t ht => birthRadBump_one_of_le hρ (le_of_lt ht)
      rw [hev.deriv_eq, deriv_const]
    have hbg_eq : birthGradVF ρ δ y = birthInnerVF δ y := by
      rw [birthGradVF, hcut1, one_smul, sub_self, zero_smul, add_zero]
    have hΔ_eq : Δ₂ y = β_m y * (2 * sgn * ψ (birthXShift y) / deriv ψ (birthXShift y) -
        (1 + birthDerivShift (birthXShift y / δ))) := by simp only [Δ₂, hys, ↓reduceIte]
    have hd_id := hψ_g_deriv (birthXShift y) hys.1.2
    have hd_ne : deriv ψ (birthXShift y) ≠ 0 := hψ_deriv_ne _ hys.1.2
    have hsgn_sq : sgn ^ 2 = 1 := by rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
    have hinner : inner ℝ (gradLocalBirth23Fun ρ δ y) (birthGradVF ρ δ y + Δ₂ y • mkEuc5 0 0 1 0 0) =
        4 * birthRPerpSq y + 4 * (ψ (birthXShift y)) ^ 2 *
          ((1 - β_m y) * (deriv ψ (birthXShift y)) ^ 2 + β_m y) := by
      rw [hbg_eq, hΔ_eq, inner_add_right, inner_smul_right, inner_euc5, inner_euc5]
      dsimp only [gradLocalBirth23Fun, birthInnerVF]
      have hbd' : birthDerivShift (birthXShift y / δ) = 2 * sgn * ψ (birthXShift y) * deriv ψ (birthXShift y) - 1 := by
        linarith
      rw [hb1, hb'0, hbd']
      simp only [birthRPerpSq, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
      field_simp [hd_ne]
      rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> ring
    rw [hinner]
    have hβb := hβ_Icc y
    have hfac_pos : 0 < (1 - β_m y) * (deriv ψ (birthXShift y)) ^ 2 + β_m y := by
      have hsq_pos : 0 < (deriv ψ (birthXShift y)) ^ 2 := sq_pos_of_ne_zero hd_ne
      by_cases hβ0 : β_m y = 0
      · rw [hβ0]; linarith
      · have hβ_pos : 0 < β_m y := lt_of_le_of_ne hβb.1 (Ne.symm hβ0)
        have h1 : 0 ≤ (1 - β_m y) * (deriv ψ (birthXShift y)) ^ 2 := mul_nonneg (by linarith [hβb.2]) hsq_pos.le
        linarith
    have hrp_nn : 0 ≤ birthRPerpSq y := by unfold birthRPerpSq; positivity
    have hnn : 0 ≤ 4 * birthRPerpSq y + 4 * (ψ (birthXShift y)) ^ 2 *
        ((1 - β_m y) * (deriv ψ (birthXShift y)) ^ 2 + β_m y) := by positivity
    refine ⟨hnn, ?_⟩
    constructor
    · intro hpos hEq; subst hEq
      have hrp0 : birthRPerpSq p_c = 0 := by simp [birthRPerpSq, p_c]
      have hxs0 : birthXShift p_c = s₀ * δ := by simp [birthXShift, p_c]
      rw [hrp0, hxs0, hψ_x₀] at hpos; linarith
    · intro hne
      by_contra hle; push Not at hle
      have h0 : 4 * birthRPerpSq y + 4 * (ψ (birthXShift y)) ^ 2 *
          ((1 - β_m y) * (deriv ψ (birthXShift y)) ^ 2 + β_m y) = 0 := le_antisymm hle hnn
      have hterm2_nn : 0 ≤ 4 * (ψ (birthXShift y)) ^ 2 *
          ((1 - β_m y) * (deriv ψ (birthXShift y)) ^ 2 + β_m y) :=
        mul_nonneg (by positivity) hfac_pos.le
      have hrp0 : birthRPerpSq y = 0 := by linarith
      have hterm2_0 : 4 * (ψ (birthXShift y)) ^ 2 *
          ((1 - β_m y) * (deriv ψ (birthXShift y)) ^ 2 + β_m y) = 0 := by linarith
      have hψ0 : ψ (birthXShift y) = 0 := by
        have h1 : 4 * (ψ (birthXShift y)) ^ 2 = 0 := (mul_eq_zero.mp hterm2_0).resolve_right hfac_pos.ne'
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))
      have hy0 : y 0 = 0 := by
        have hsq : y 0 ^ 2 = 0 := by unfold birthRPerpSq at hrp0; linarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 3), sq_nonneg (y 4)]
        exact sq_eq_zero_iff.mp hsq
      have hy1 : y 1 = 0 := by
        have hsq : y 1 ^ 2 = 0 := by unfold birthRPerpSq at hrp0; linarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 3), sq_nonneg (y 4)]
        exact sq_eq_zero_iff.mp hsq
      have hy3 : y 3 = 0 := by
        have hsq : y 3 ^ 2 = 0 := by unfold birthRPerpSq at hrp0; linarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 3), sq_nonneg (y 4)]
        exact sq_eq_zero_iff.mp hsq
      have hy4 : y 4 = 0 := by
        have hsq : y 4 ^ 2 = 0 := by unfold birthRPerpSq at hrp0; linarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 3), sq_nonneg (y 4)]
        exact sq_eq_zero_iff.mp hsq
      have hxs_eq : birthXShift y = s₀ * δ :=
        ψ.injOn hys.1.2 hx₀_src (by rw [hψ0, hψ_x₀])
      have hy2 : y 2 = s₀ * δ := by
        have := hxs_eq; simp [birthXShift, hy0, hy1, hy3, hy4] at this; exact this
      exact hne (euc5_ext hy0 hy1 hy2 hy3 hy4)
  refine ⟨φ, r_m, β_m, Δ₂, hrm_pos, hp_src, hφ_p, hφ_sm, hφs_sm, hcb_2rm,
    fun y hy => ⟨hy.1.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2⟩,
    hφ_quad,
    fun z hz => by
      change birthXShift (bwd z) = s₀ * δ ↔ z 2 = 0
      rw [hbwd_xs]
      constructor
      · intro h; rw [← hψ_x₀, ← h, ψ.right_inv hz.1.2]
      · intro h; rw [h, ← hψ_x₀, ψ.left_inv hx₀_src],
    fun z _ => ⟨rfl, rfl, rfl, rfl⟩,
    hβ_cd, hΔ_cd, hβ_Icc, fun y hy => ⟨hβ_out y hy, hΔ_out y hy⟩, hβ_one, hΔ_xs0, hΔ_rot,
    hφ_morseGrad2, hgrad_pos⟩

set_option maxHeartbeats 2400000 in
/-- **Euclidean Double-Adapted `(2, 3)` Birth Vector Field (`w2_swarm_birth23_morseGrad2_euc`)**:
Produces `V_adapt` agreeing with `birthGradVF ρ δ` outside two disjoint tiny balls around
`p₂, p₃` (and outside `ball 0 (R/2)`, and on `{f ≤ -4δ} ∪ {f ≥ 4δ}`), exact `morseGrad2 2` in
`φ₂` on `closedBall 0 r_m2` and exact `morseGrad2 3` in `φ₃` on `closedBall 0 r_m3`, preserving
BOTH forward existence and converse uniqueness of the bottom attaching round circle of `p₂` AND
producing the exact top attaching round circle of `p₃`! -/
theorem w2_swarm_birth23_morseGrad2_euc {ρ δ M R : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ)
    (hM : ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ M)
    (hsmall : 8 * M * δ < ρ ^ 2) (hδρ : 60 * δ < ρ ^ 2)
    (hbox_in : ρ + ρ ^ 2 + 12 * δ < R / 2) :
    let c_below : ℝ := -(ρ ^ 2 + 7 * δ)
    let c_above : ℝ := ρ ^ 2 + 7 * δ
    ∃ (V_adapt : Euc5 → Euc5)
      (φ₂ φ₃ : OpenPartialHomeomorph Euc5 Euc5)
      (r_m2 r_m3 r_bot r_top : ℝ),
      0 < r_m2 ∧ 0 < r_m3 ∧ 0 < r_bot ∧ r_bot < ρ ∧ 0 < r_top ∧ r_top < ρ ∧
      ContDiff ℝ ∞ V_adapt ∧
      (∀ y : Euc5, R / 2 ≤ ‖y‖ → V_adapt y = birthGradVF ρ δ y) ∧
      (∃ K : ℝ≥0, LipschitzWith K V_adapt) ∧
      (∀ y : Euc5,
        0 ≤ fderiv ℝ (localBirth23Fun ρ δ) y (V_adapt y) ∧
        (0 < fderiv ℝ (localBirth23Fun ρ δ) y (V_adapt y) ↔
          y ≠ localBirth23_p2 δ ∧ y ≠ localBirth23_p3 δ)) ∧
      (localBirth23_p2 δ ∈ φ₂.source ∧ φ₂ (localBirth23_p2 δ) = 0 ∧
        ContDiffOn ℝ ∞ φ₂ φ₂.source ∧ ContDiffOn ℝ ∞ φ₂.symm φ₂.target ∧
        Metric.closedBall (0 : Euc5) r_m2 ⊆ φ₂.target ∧
        φ₂.symm '' Metric.closedBall (0 : Euc5) r_m2 ⊆ Metric.ball (0 : Euc5) (R / 2) ∧
        (∀ z ∈ Metric.closedBall (0 : Euc5) r_m2,
          localBirth23Fun ρ δ (φ₂.symm z) = localBirth23Fun ρ δ (localBirth23_p2 δ) + morseQuad 2 5 z) ∧
        (∀ z ∈ Metric.closedBall (0 : Euc5) r_m2,
          fderiv ℝ φ₂ (φ₂.symm z) (V_adapt (φ₂.symm z)) = morseGrad2 2 z)) ∧
      (localBirth23_p3 δ ∈ φ₃.source ∧ φ₃ (localBirth23_p3 δ) = 0 ∧
        ContDiffOn ℝ ∞ φ₃ φ₃.source ∧ ContDiffOn ℝ ∞ φ₃.symm φ₃.target ∧
        Metric.closedBall (0 : Euc5) r_m3 ⊆ φ₃.target ∧
        φ₃.symm '' Metric.closedBall (0 : Euc5) r_m3 ⊆ Metric.ball (0 : Euc5) (R / 2) ∧
        (∀ z ∈ Metric.closedBall (0 : Euc5) r_m3,
          localBirth23Fun ρ δ (φ₃.symm z) = localBirth23Fun ρ δ (localBirth23_p3 δ) + morseQuad 3 5 z) ∧
        (∀ z ∈ Metric.closedBall (0 : Euc5) r_m3,
          fderiv ℝ φ₃ (φ₃.symm z) (V_adapt (φ₃.symm z)) = morseGrad2 3 z)) ∧
      (∀ θ : ℝ, ∃ γ : ℝ → Euc5,
        γ 0 = mkEuc5 (r_bot * Real.cos θ) (r_bot * Real.sin θ) c_below 0 0 ∧
        (∀ t : ℝ, 0 ≤ t → HasDerivAt γ (V_adapt (γ t)) t) ∧
        (∀ t : ℝ, 0 ≤ t → γ t ∈ Metric.ball (0 : Euc5) (R / 2)) ∧
        Tendsto γ atTop (𝓝 (localBirth23_p2 δ)) ∧
        (∀ η ∈ Set.Ioo (0 : ℝ) (r_m2 ^ 2 / 4), ∃ T > 0,
          γ T = φ₂.symm (mkEuc5 (Real.sqrt η * Real.cos θ) (Real.sqrt η * Real.sin θ) 0 0 0))) ∧
      (∀ α : ℝ → Euc5,
        (∀ t : ℝ, 0 ≤ t → HasDerivAt α (V_adapt (α t)) t) →
        localBirth23Fun ρ δ (α 0) = c_below →
        Tendsto α atTop (𝓝 (localBirth23_p2 δ)) →
        α 0 2 = c_below ∧ α 0 3 = 0 ∧ α 0 4 = 0 ∧ α 0 0 ^ 2 + α 0 1 ^ 2 = r_bot ^ 2) ∧
      (∀ θ : ℝ, ∀ η ∈ Set.Ioo (0 : ℝ) (r_m3 ^ 2 / 4), ∃ (γ : ℝ → Euc5) (T : ℝ),
        0 < T ∧
        γ 0 = φ₃.symm (mkEuc5 0 0 0 (Real.sqrt η * Real.cos θ) (Real.sqrt η * Real.sin θ)) ∧
        γ T = mkEuc5 0 0 c_above (r_top * Real.cos θ) (r_top * Real.sin θ) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          HasDerivAt γ (V_adapt (γ t)) t ∧ γ t ∈ Metric.ball (0 : Euc5) (R / 2) ∧
          γ t ≠ localBirth23_p2 δ ∧ γ t ≠ localBirth23_p3 δ)) := by
  intro c_below c_above
  have hp2_eq : mkEuc5 0 0 (3 / 4 * δ) 0 0 = localBirth23_p2 δ := by
    apply euc5_ext <;> simp [localBirth23_p2]; ring
  have hp3_eq : mkEuc5 0 0 (-(3 / 4) * δ) 0 0 = localBirth23_p3 δ := by
    apply euc5_ext <;> simp [localBirth23_p3]; ring
  obtain ⟨φ₂, r_m2, β₂, Δ₂, hrm2_pos, hp2_src, hφ2_p, hφ2_sm, hφ2s_sm, hcb2_2r, hφ2_safe,
      hφ2_quad, hφ2_xs, hφ2_coords, hβ2_cd, hΔ2_cd, _, hΔ2_out, _, hΔ2_xs0, hΔ2_rot,
      hφ2_mg, hφ2_pos⟩ :=
    exists_local_morseGrad2_tweak_one_crit hρ hδ hδρ hbox_in (Or.inl ⟨rfl, rfl, rfl⟩)
  obtain ⟨φ₃, r_m3, β₃, Δ₃, hrm3_pos, hp3_src, hφ3_p, hφ3_sm, hφ3s_sm, hcb3_2r, hφ3_safe,
      hφ3_quad, hφ3_xs, hφ3_coords, hβ3_cd, hΔ3_cd, _, hΔ3_out, _, hΔ3_xs0, hΔ3_rot,
      hφ3_mg, hφ3_pos⟩ :=
    exists_local_morseGrad2_tweak_one_crit hρ hδ hδρ hbox_in (Or.inr ⟨rfl, rfl, rfl⟩)
  rw [hp2_eq] at hp2_src hφ2_p hφ2_quad hφ2_pos
  rw [hp3_eq] at hp3_src hφ3_p hφ3_quad hφ3_pos
  -- Disjointness of `φ₂.source` and `φ₃.source` (`birthXShift > 0` vs `< 0`):
  have hdisj23 : Disjoint φ₂.source φ₃.source := Set.disjoint_left.mpr fun y h2 h3 => by
    have hpos := (hφ2_safe y h2).2.2.1
    have hneg := (hφ3_safe y h3).2.2.1
    linarith
  have hK2_sub : φ₂.symm '' Metric.closedBall (0 : Euc5) (3 * r_m2 / 2) ⊆ φ₂.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact φ₂.map_target (hcb2_2r (Metric.closedBall_subset_closedBall (by linarith) hz))
  have hK3_sub : φ₃.symm '' Metric.closedBall (0 : Euc5) (3 * r_m3 / 2) ⊆ φ₃.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact φ₃.map_target (hcb3_2r (Metric.closedBall_subset_closedBall (by linarith) hz))
  let V_adapt : Euc5 → Euc5 := fun y =>
    birthGradVF ρ δ y + (Δ₂ y + Δ₃ y) • mkEuc5 0 0 1 0 0
  have hV_cd : ContDiff ℝ ∞ V_adapt :=
    (contDiff_birthGradVF ρ δ).add ((hΔ2_cd.add hΔ3_cd).smul contDiff_const)
  have hV_on_φ2 : ∀ y ∈ φ₂.source, V_adapt y = birthGradVF ρ δ y + Δ₂ y • mkEuc5 0 0 1 0 0 := fun y hy => by
    have h3 : y ∉ φ₃.symm '' Metric.closedBall (0 : Euc5) (3 * r_m3 / 2) := fun h =>
      Set.disjoint_left.mp hdisj23 hy (hK3_sub h)
    simp [V_adapt, (hΔ3_out y h3).2]
  have hV_on_φ3 : ∀ y ∈ φ₃.source, V_adapt y = birthGradVF ρ δ y + Δ₃ y • mkEuc5 0 0 1 0 0 := fun y hy => by
    have h2 : y ∉ φ₂.symm '' Metric.closedBall (0 : Euc5) (3 * r_m2 / 2) := fun h =>
      Set.disjoint_left.mp hdisj23 (hK2_sub h) hy
    simp [V_adapt, (hΔ2_out y h2).2]
  have hV_eq_bg_of_not : ∀ y, y ∉ φ₂.source → y ∉ φ₃.source → V_adapt y = birthGradVF ρ δ y :=
    fun y h2 h3 => by
      have h2' := (hΔ2_out y fun h => h2 (hK2_sub h)).2
      have h3' := (hΔ3_out y fun h => h3 (hK3_sub h)).2
      simp [V_adapt, h2', h3']
  have hV_out_R : ∀ y : Euc5, R / 2 ≤ ‖y‖ → V_adapt y = birthGradVF ρ δ y := fun y hy =>
    hV_eq_bg_of_not y (fun h => by linarith [(hφ2_safe y h).2.2.2.2.2])
      (fun h => by linarith [(hφ3_safe y h).2.2.2.2.2])
  have hV_out_f : ∀ y : Euc5, localBirth23Fun ρ δ y ≤ -4 * δ ∨ 4 * δ ≤ localBirth23Fun ρ δ y →
      V_adapt y = birthGradVF ρ δ y := fun y hy =>
    hV_eq_bg_of_not y
      (fun h => by rcases hy with hlo | hhi <;> [linarith [(hφ2_safe y h).2.2.2.1]; linarith [(hφ2_safe y h).2.2.2.2.1]])
      (fun h => by rcases hy with hlo | hhi <;> [linarith [(hφ3_safe y h).2.2.2.1]; linarith [(hφ3_safe y h).2.2.2.2.1]])
  have hV_xs_p2 : ∀ y : Euc5, birthXShift y = 3 * δ / 4 → V_adapt y = birthGradVF ρ δ y := fun y hy => by
    have h2 : Δ₂ y = 0 := hΔ2_xs0 y (by linarith)
    have h3 : Δ₃ y = 0 := (hΔ3_out y fun h => by
      have hneg := (hφ3_safe y (hK3_sub h)).2.2.1; linarith).2
    simp [V_adapt, h2, h3]
  have hV_xs_p3 : ∀ y : Euc5, birthXShift y = -(3 * δ / 4) → V_adapt y = birthGradVF ρ δ y := fun y hy => by
    have h3 : Δ₃ y = 0 := hΔ3_xs0 y (by linarith)
    have h2 : Δ₂ y = 0 := (hΔ2_out y fun h => by
      have hpos := (hφ2_safe y (hK2_sub h)).2.2.1; linarith).2
    simp [V_adapt, h2, h3]
  have hV_rot01 : ∀ θ y, V_adapt (rot01 θ y) = rot01 θ (V_adapt y) := fun θ y => by
    dsimp only [V_adapt]
    rw [birthGradVF_rot01, (hΔ2_rot θ y).1, (hΔ3_rot θ y).1]
    apply euc5_ext <;> simp [rot01] <;> ring
  have hV_rot34 : ∀ θ y, V_adapt (rot34 θ y) = rot34 θ (V_adapt y) := fun θ y => by
    dsimp only [V_adapt]
    rw [birthGradVF_rot34, (hΔ2_rot θ y).2, (hΔ3_rot θ y).2]
    apply euc5_ext <;> simp [rot34] <;> ring
  -- Global Lipschitz constant of `V_adapt`:
  have hV_lip : ∃ K : ℝ≥0, LipschitzWith K V_adapt := by
    obtain ⟨K_bg, hK_bg⟩ := exists_lipschitzWith_birthGradVF hρ hδ
    let diff : Euc5 → Euc5 := fun y => (Δ₂ y + Δ₃ y) • mkEuc5 0 0 1 0 0
    have hdiff_cd : ContDiff ℝ 1 diff := ((hΔ2_cd.add hΔ3_cd).smul contDiff_const).of_le (by simp)
    have hdiff_van : ∀ y ∉ Metric.closedBall (0 : Euc5) (R / 2), diff y = 0 := fun y hy => by
      have hge : R / 2 ≤ ‖y‖ := by simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hy; exact hy.le
      have heq := hV_out_R y hge
      dsimp only [V_adapt] at heq
      exact add_left_cancel (heq.trans (add_zero _).symm)
    obtain ⟨K_d, hK_d⟩ := exists_lipschitzWith_of_contDiff_vanish_outside hdiff_cd
      (isCompact_closedBall (0 : Euc5) (R / 2)) hdiff_van
    refine ⟨K_bg + K_d, hK_bg.add hK_d⟩
  -- Strict gradient-likeness of `V_adapt`:
  have hV_grad : ∀ y : Euc5,
      0 ≤ fderiv ℝ (localBirth23Fun ρ δ) y (V_adapt y) ∧
      (0 < fderiv ℝ (localBirth23Fun ρ δ) y (V_adapt y) ↔
        y ≠ localBirth23_p2 δ ∧ y ≠ localBirth23_p3 δ) := fun y => by
    by_cases h2 : y ∈ φ₂.source
    · rw [hV_on_φ2 y h2]
      have hg := hφ2_pos y h2
      have hne3 : y ≠ localBirth23_p3 δ := fun h => Set.disjoint_left.mp hdisj23 h2 (h ▸ hp3_src)
      exact ⟨hg.1, hg.2.trans ⟨fun h => ⟨h, hne3⟩, fun h => h.1⟩⟩
    · by_cases h3 : y ∈ φ₃.source
      · rw [hV_on_φ3 y h3]
        have hg := hφ3_pos y h3
        have hne2 : y ≠ localBirth23_p2 δ := fun h => Set.disjoint_left.mp hdisj23 (h ▸ hp2_src) h3
        exact ⟨hg.1, hg.2.trans ⟨fun h => ⟨hne2, h⟩, fun h => h.2⟩⟩
      · rw [hV_eq_bg_of_not y h2 h3]
        exact fderiv_localBirth23Fun_birthGradVF_nonneg_and_pos_iff hρ hδ hM hsmall y
  -- Compactified `birthGradVF` flow on `R_big` for constructing both bottom and top attaching circles:
  let R_big : ℝ := 2 * (ρ + ρ ^ 2 + 12 * δ) + 2
  have hRbig_pos : 0 < R_big := by dsimp [R_big]; positivity
  let W_b : SmoothCompactVF 5 :=
    { V := fun y => swarmRadCut R_big y • birthGradVF ρ δ y
      supp := Metric.closedBall (0 : Euc5) (R_big + 1)
      isCompact_supp := isCompact_closedBall 0 (R_big + 1)
      contDiff_V := (contDiff_swarmRadCut R_big).smul (contDiff_birthGradVF ρ δ)
      vanish_outside := fun y hy => by
        have hge : R_big + 1 ≤ ‖y‖ := by simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hy; exact hy.le
        rw [swarmRadCut_zero hRbig_pos hge, zero_smul] }
  have hWb_eq : ∀ y : Euc5, ‖y‖ ≤ R_big → W_b.V y = birthGradVF ρ δ y := fun y hy => by
    change swarmRadCut R_big y • birthGradVF ρ δ y = birthGradVF ρ δ y
    rw [swarmRadCut_one hRbig_pos hy, one_smul]
  have hWb_rot01 : ∀ t θ y, W_b.flow t (rot01 θ y) = rot01 θ (W_b.flow t y) := fun t θ y => by
    have hV_r : ∀ z, W_b.V (rot01 θ z) = rot01 θ (W_b.V z) := fun z => by
      have hb : swarmRadCut R_big (rot01 θ z) = swarmRadCut R_big z := by simp only [swarmRadCut, norm_rot01]
      change swarmRadCut R_big (rot01 θ z) • birthGradVF ρ δ (rot01 θ z) =
        rot01 θ (swarmRadCut R_big z • birthGradVF ρ δ z)
      rw [hb, birthGradVF_rot01]; apply euc5_ext <;> simp [rot01] <;> ring
    have hfun : (fun τ => rot01 θ (W_b.flow τ y)) = fun τ => W_b.flow τ (rot01 θ y) :=
      W_b.flow_unique (by simp [W_b.flow_zero]) fun s => by
        have h1 := (rot01CLM θ).hasFDerivAt.comp_hasDerivAt s (W_b.flow_hasDerivAt s y)
        change HasDerivAt (fun τ => rot01 θ (W_b.flow τ y)) (rot01 θ (W_b.V (W_b.flow s y))) s at h1
        rwa [← hV_r] at h1
    exact (congrFun hfun t).symm
  have hWb_rot34 : ∀ t θ y, W_b.flow t (rot34 θ y) = rot34 θ (W_b.flow t y) := fun t θ y => by
    have hV_r : ∀ z, W_b.V (rot34 θ z) = rot34 θ (W_b.V z) := fun z => by
      have hb : swarmRadCut R_big (rot34 θ z) = swarmRadCut R_big z := by simp only [swarmRadCut, norm_rot34]
      change swarmRadCut R_big (rot34 θ z) • birthGradVF ρ δ (rot34 θ z) =
        rot34 θ (swarmRadCut R_big z • birthGradVF ρ δ z)
      rw [hb, birthGradVF_rot34]; apply euc5_ext <;> simp [rot34] <;> ring
    have hfun : (fun τ => rot34 θ (W_b.flow τ y)) = fun τ => W_b.flow τ (rot34 θ y) :=
      W_b.flow_unique (by simp [W_b.flow_zero]) fun s => by
        have h1 := (rot34CLM θ).hasFDerivAt.comp_hasDerivAt s (W_b.flow_hasDerivAt s y)
        change HasDerivAt (fun τ => rot34 θ (W_b.flow τ y)) (rot34 θ (W_b.V (W_b.flow s y))) s at h1
        rwa [← hV_r] at h1
    exact (congrFun hfun t).symm
  have hWb_refl4 : ∀ t y, W_b.flow t (refl4 y) = refl4 (W_b.flow t y) := fun t y => by
    let L4 : Euc5 →L[ℝ] Euc5 := LinearMap.toContinuousLinearMap
      { toFun := refl4, map_add' := fun u v => by apply euc5_ext <;> simp [refl4]; ring,
        map_smul' := fun r v => by apply euc5_ext <;> simp [refl4] }
    have hV_r : ∀ z, W_b.V (refl4 z) = refl4 (W_b.V z) := fun z => by
      have hb : swarmRadCut R_big (refl4 z) = swarmRadCut R_big z := by simp only [swarmRadCut, norm_refl4]
      change swarmRadCut R_big (refl4 z) • birthGradVF ρ δ (refl4 z) = refl4 (swarmRadCut R_big z • birthGradVF ρ δ z)
      rw [hb, birthGradVF_refl4]; apply euc5_ext <;> simp [refl4]
    have hfun : (fun τ => refl4 (W_b.flow τ y)) = fun τ => W_b.flow τ (refl4 y) :=
      W_b.flow_unique (by simp [W_b.flow_zero]) fun s => by
        have h1 := L4.hasFDerivAt.comp_hasDerivAt s (W_b.flow_hasDerivAt s y)
        change HasDerivAt (fun τ => refl4 (W_b.flow τ y)) (refl4 (W_b.V (W_b.flow s y))) s at h1
        rwa [← hV_r] at h1
    exact (congrFun hfun t).symm
  have hWb_refl01 : ∀ t y, W_b.flow t (refl01 y) = refl01 (W_b.flow t y) := fun t y => by
    let L01 : Euc5 →L[ℝ] Euc5 := LinearMap.toContinuousLinearMap
      { toFun := refl01, map_add' := fun u v => by apply euc5_ext <;> simp [refl01] <;> ring,
        map_smul' := fun r v => by apply euc5_ext <;> simp [refl01] }
    have hV_r : ∀ z, W_b.V (refl01 z) = refl01 (W_b.V z) := fun z => by
      have hb : swarmRadCut R_big (refl01 z) = swarmRadCut R_big z := by simp only [swarmRadCut, norm_refl01]
      change swarmRadCut R_big (refl01 z) • birthGradVF ρ δ (refl01 z) = refl01 (swarmRadCut R_big z • birthGradVF ρ δ z)
      rw [hb, birthGradVF_refl01]; apply euc5_ext <;> simp [refl01]
    have hfun : (fun τ => refl01 (W_b.flow τ y)) = fun τ => W_b.flow τ (refl01 y) :=
      W_b.flow_unique (by simp [W_b.flow_zero]) fun s => by
        have h1 := L01.hasFDerivAt.comp_hasDerivAt s (W_b.flow_hasDerivAt s y)
        change HasDerivAt (fun τ => refl01 (W_b.flow τ y)) (refl01 (W_b.V (W_b.flow s y))) s at h1
        rwa [← hV_r] at h1
    exact (congrFun hfun t).symm
  -- Helper: any `W_b` flowline starting with `birthRPerpSq < ρ²` stays in `birthRPerpSq < ρ²`:
  have hWb_rp_lt : ∀ w₀ : Euc5, birthRPerpSq w₀ < ρ ^ 2 → ∀ t : ℝ, birthRPerpSq (W_b.flow t w₀) < ρ ^ 2 := by
    intro w₀ hw₀ t
    have hne : ∀ s : ℝ, birthRPerpSq (W_b.flow s w₀) ≠ ρ ^ 2 := fun s hs => by
      let w₁ := W_b.flow s w₀
      let W_e2 : SmoothCompactVF 5 :=
        { V := fun y => swarmRadCut R_big y • mkEuc5 0 0 1 0 0
          supp := Metric.closedBall (0 : Euc5) (R_big + 1)
          isCompact_supp := isCompact_closedBall 0 (R_big + 1)
          contDiff_V := (contDiff_swarmRadCut R_big).smul contDiff_const
          vanish_outside := fun y hy => by
            have hge : R_big + 1 ≤ ‖y‖ := by simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hy; exact hy.le
            rw [swarmRadCut_zero hRbig_pos hge, zero_smul] }
      have hconst_perp : ∀ r : ℝ, birthRPerpSq (W_e2.flow r w₁) = birthRPerpSq w₁ := fun r => by
        have hd : ∀ u : ℝ, HasDerivAt (fun x => birthRPerpSq (W_e2.flow x w₁)) 0 u := fun u => by
          have hc : ∀ i : Fin 5, HasDerivAt (fun x => W_e2.flow x w₁ i) (W_e2.V (W_e2.flow u w₁) i) u :=
            fun i => (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u (W_e2.flow_hasDerivAt u w₁)
          have hsq : ∀ i : Fin 5, i ≠ 2 → HasDerivAt (fun x => W_e2.flow x w₁ i ^ 2) 0 u := fun i hi => by
            have h2 := (hc i).pow 2
            have hzi : W_e2.V (W_e2.flow u w₁) i = 0 := by fin_cases i <;> simp [W_e2] at hi ⊢
            rw [hzi, mul_zero] at h2; exact h2
          have htot := (((hsq 0 (by decide)).add (hsq 1 (by decide))).add
            (hsq 3 (by decide))).add (hsq 4 (by decide))
          rw [zero_add, zero_add, zero_add] at htot; exact htot
        simpa [W_e2.flow_zero] using is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) r 0
      have hfun : (fun r => W_e2.flow r w₁) = fun r => W_b.flow r w₁ :=
        W_b.flow_unique (W_e2.flow_zero w₁) fun r => by
          have h1 := W_e2.flow_hasDerivAt r w₁
          have hge : ρ ^ 2 ≤ birthRPerpSq (W_e2.flow r w₁) := by rw [hconst_perp r, hs]
          have hveq : W_e2.V (W_e2.flow r w₁) = W_b.V (W_e2.flow r w₁) := by
            change swarmRadCut R_big _ • mkEuc5 0 0 1 0 0 = swarmRadCut R_big _ • birthGradVF ρ δ _
            rw [birthGradVF_eq_e2_of_out hρ hδ (Or.inl hge)]
          rwa [hveq] at h1
      have h0 : birthRPerpSq (W_b.flow (-s) w₁) = ρ ^ 2 := by
        rw [← congrFun hfun (-s), hconst_perp (-s), hs]
      rw [show w₁ = W_b.flow s w₀ from rfl, W_b.flow_add, neg_add_cancel, W_b.flow_zero] at h0
      linarith
    have hcont : Continuous (fun s => birthRPerpSq (W_b.flow s w₀)) := by
      have hc : ∀ i : Fin 5, Continuous (fun s => W_b.flow s w₀ i) := fun i =>
        (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous.comp
          (W_b.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const))
      exact ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)
    by_contra hge; push Not at hge
    have hmem : ρ ^ 2 ∈ Set.Icc (birthRPerpSq (W_b.flow 0 w₀)) (birthRPerpSq (W_b.flow t w₀)) :=
      ⟨by simpa [W_b.flow_zero] using hw₀.le, hge⟩
    rcases le_or_gt 0 t with ht0 | ht0
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc ht0 hcont.continuousOn hmem; exact hne s hs
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' ht0.le hcont.continuousOn hmem; exact hne s hs
  have hf_deriv_Wb : ∀ y t, HasDerivAt (fun s => localBirth23Fun ρ δ (W_b.flow s y))
      (swarmRadCut R_big (W_b.flow t y) *
        fderiv ℝ (localBirth23Fun ρ δ) (W_b.flow t y) (birthGradVF ρ δ (W_b.flow t y))) t := fun y t => by
    have h1 := ((contDiff_localBirth23Fun ρ δ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (W_b.flow_hasDerivAt t y)
    have hval : fderiv ℝ (localBirth23Fun ρ δ) (W_b.flow t y) (W_b.V (W_b.flow t y)) =
        swarmRadCut R_big (W_b.flow t y) *
          fderiv ℝ (localBirth23Fun ρ δ) (W_b.flow t y) (birthGradVF ρ δ (W_b.flow t y)) := by
      change fderiv ℝ (localBirth23Fun ρ δ) (W_b.flow t y)
        (swarmRadCut R_big (W_b.flow t y) • birthGradVF ρ δ (W_b.flow t y)) = _
      rw [map_smul, smul_eq_mul]
    rwa [hval] at h1
  have hf_mono_Wb : ∀ y, Monotone (fun s => localBirth23Fun ρ δ (W_b.flow s y)) := fun y =>
    monotone_of_deriv_nonneg (fun t => (hf_deriv_Wb y t).differentiableAt) fun t => by
      rw [(hf_deriv_Wb y t).deriv]
      exact mul_nonneg (Real.smoothTransition.nonneg _)
        (fderiv_localBirth23Fun_birthGradVF_nonneg_and_pos_iff hρ hδ hM hsmall _).1
  have hslab_norm : ∀ y : Euc5, birthRPerpSq y ≤ ρ ^ 2 →
      c_below ≤ localBirth23Fun ρ δ y → localBirth23Fun ρ δ y ≤ c_above →
      ‖y‖ < R / 2 ∧ ‖y‖ ≤ R_big := fun y hr hlo hhi => by
    have hbd := abs_localBirth23Fun_sub_proj2_le' (ρ := ρ) hδ y
    have hy2 : |y 2| ≤ ρ ^ 2 + 11 * δ := by
      have := abs_le.mp hbd; rw [abs_le]; constructor <;> linarith
    have hsq : ‖y‖ ^ 2 = birthRPerpSq y + y 2 ^ 2 := by rw [norm_sq_euc5]; unfold birthRPerpSq; ring
    have h2sq : y 2 ^ 2 ≤ (ρ ^ 2 + 11 * δ) ^ 2 := by have := abs_le.mp hy2; nlinarith
    have hsum : ‖y‖ ^ 2 ≤ (ρ + (ρ ^ 2 + 11 * δ)) ^ 2 := by
      nlinarith [mul_pos hρ (by positivity : 0 < ρ ^ 2 + 11 * δ)]
    have hle1 : ‖y‖ ≤ ρ + ρ ^ 2 + 11 * δ := by nlinarith [norm_nonneg y]
    exact ⟨by linarith, by dsimp [R_big]; linarith⟩
  have hcb := localBirth23Fun_crit_bounds hρ hδ
  have hspeed_cont : Continuous (fun y : Euc5 => fderiv ℝ (localBirth23Fun ρ δ) y (birthGradVF ρ δ y)) := by
    have heq : (fun y : Euc5 => fderiv ℝ (localBirth23Fun ρ δ) y (birthGradVF ρ δ y)) =
        fun y => inner ℝ (gradLocalBirth23Fun ρ δ y) (birthGradVF ρ δ y) :=
      funext fun y => by rw [(hasFDerivAt_localBirth23Fun ρ hδ y).fderiv, innerSL_apply_apply]
    rw [heq]; exact (contDiff_gradLocalBirth23Fun ρ δ).continuous.inner (contDiff_birthGradVF ρ δ).continuous
  -- === BOTTOM ATTACHING CIRCLE FOR `p₂` ===
  obtain ⟨r_bot, hrbot_pos, hrbot_lt, _, hcirc_conv_bg⟩ :=
    exists_birthGradVF_bottom_round_circle hρ hδ hM hsmall (by linarith)
  let c_p2 : ℝ := localBirth23Fun ρ δ (localBirth23_p2 δ)
  let ε_mid : ℝ := c_p2 - (-4 * δ)
  have hε_pos : 0 < ε_mid := by dsimp [ε_mid, c_p2]; linarith [hcb.1]
  have hε_small : ε_mid < ρ ^ 2 / 8 := by dsimp [ε_mid, c_p2]; linarith [hcb.2.1, hcb.2.2]
  let z_mid : Euc5 := mkEuc5 (Real.sqrt ε_mid) 0 (3 * δ / 4 - ε_mid) 0 0
  let γ_fwd : ℝ → Euc5 := fun t =>
    mkEuc5 (Real.sqrt ε_mid * Real.exp (-2 * t)) 0 (3 * δ / 4 - ε_mid * Real.exp (-4 * t)) 0 0
  have hγ_fwd_xs : ∀ t : ℝ, birthXShift (γ_fwd t) = 3 * δ / 4 := fun t => by
    simp only [birthXShift, γ_fwd, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
    rw [mul_pow, Real.sq_sqrt hε_pos.le, ← Real.exp_nat_mul]
    have h4 : (2 : ℕ) * (-2 * t) = -4 * t := by ring
    rw [h4]; ring
  have hγ_fwd_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt γ_fwd (W_b.V (γ_fwd t)) t := fun t ht => by
    have hexp4 : Real.exp (-4 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hrp : birthRPerpSq (γ_fwd t) = ε_mid * Real.exp (-4 * t) := by
      simp only [birthRPerpSq, γ_fwd, mkEuc5_zero, mkEuc5_one, mkEuc5_three, mkEuc5_four]
      rw [mul_pow, Real.sq_sqrt hε_pos.le, ← Real.exp_nat_mul]; ring_nf
    have hrp_le : birthRPerpSq (γ_fwd t) ≤ ρ ^ 2 / 4 := by rw [hrp]; nlinarith [Real.exp_pos (-4 * t)]
    have hy2_le : |γ_fwd t 2| ≤ ρ ^ 2 / 2 + 2 * δ := by
      simp only [γ_fwd, mkEuc5_two]; rw [abs_le]; constructor <;> nlinarith [Real.exp_pos (-4 * t)]
    have hnorm : ‖γ_fwd t‖ ≤ R_big := by
      have hsq : ‖γ_fwd t‖ ^ 2 = birthRPerpSq (γ_fwd t) + γ_fwd t 2 ^ 2 := by rw [norm_sq_euc5]; unfold birthRPerpSq; ring
      have h2sq : γ_fwd t 2 ^ 2 ≤ (ρ ^ 2 / 2 + 2 * δ) ^ 2 := by have := abs_le.mp hy2_le; nlinarith
      nlinarith [norm_nonneg (γ_fwd t), sq_nonneg ρ, hRbig_pos]
    rw [hWb_eq _ hnorm, birthGradVF, birthInnerCut_one_of_mem hρ hrp_le hy2_le, one_smul, sub_self, zero_smul, add_zero]
    have hxs_d : birthXShift (γ_fwd t) / δ = 3 / 4 := by rw [hγ_fwd_xs]; field_simp [hδ.ne']
    have hd'_0 : 1 + birthDerivShift (birthXShift (γ_fwd t) / δ) = 0 := by
      rw [hxs_d]; exact (one_add_birthDerivShift_eq_zero_iff (3 / 4)).mpr (Or.inr rfl)
    have hd0 : HasDerivAt (fun s : ℝ => Real.sqrt ε_mid * Real.exp (-2 * s))
        (-2 * (Real.sqrt ε_mid * Real.exp (-2 * t))) t := by
      have h1 : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
      have h2 := ((Real.hasDerivAt_exp (-2 * t)).comp t h1).const_mul (Real.sqrt ε_mid)
      have hval : Real.sqrt ε_mid * (Real.exp (-2 * t) * -2) = -2 * (Real.sqrt ε_mid * Real.exp (-2 * t)) := by ring
      rwa [hval] at h2
    have hd2 : HasDerivAt (fun s : ℝ => 3 * δ / 4 - ε_mid * Real.exp (-4 * s))
        (4 * (ε_mid * Real.exp (-4 * t))) t := by
      have h1 : HasDerivAt (fun s : ℝ => -4 * s) (-4) t := by simpa using (hasDerivAt_id' t).const_mul (-4 : ℝ)
      have h2 := (((Real.hasDerivAt_exp (-4 * t)).comp t h1).const_mul ε_mid).const_sub (3 * δ / 4)
      have hval : -(ε_mid * (Real.exp (-4 * t) * -4)) = 4 * (ε_mid * Real.exp (-4 * t)) := by ring
      rwa [hval] at h2
    have htot := hasDerivAt_mkEuc5' hd0 (hasDerivAt_const t 0) hd2 (hasDerivAt_const t 0) (hasDerivAt_const t 0)
    have hveq : mkEuc5 (-2 * (Real.sqrt ε_mid * Real.exp (-2 * t))) 0 (4 * (ε_mid * Real.exp (-4 * t))) 0 0 =
        birthInnerVF δ (γ_fwd t) := by
      dsimp only [birthInnerVF]; rw [hd'_0, hrp]; apply euc5_ext <;> simp [γ_fwd]
    rwa [hveq] at htot
  have hflow_fwd : ∀ t : ℝ, 0 ≤ t → W_b.flow t z_mid = γ_fwd t := fun t ht =>
    ODE_solution_unique_of_mem_Icc_right
      (v := fun _ z => W_b.V z) (s := fun _ => Set.univ) (K := W_b.lipConst)
      (fun _ _ => W_b.lipschitzWith.lipschitzOnWith)
      (fun s _ => (W_b.flow_hasDerivAt s z_mid).continuousAt.continuousWithinAt)
      (fun s _ => (W_b.flow_hasDerivAt s z_mid).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
      (fun s hs => (hγ_fwd_deriv s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hγ_fwd_deriv s hs.1).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
      (by simp [W_b.flow_zero, γ_fwd, z_mid]) ⟨ht, le_rfl⟩
  have hflow_fwd_lim : Tendsto (fun t => W_b.flow t z_mid) atTop (𝓝 (localBirth23_p2 δ)) := by
    have hγ_lim : Tendsto γ_fwd atTop (𝓝 (localBirth23_p2 δ)) := by
      have hexp2 : Tendsto (fun t : ℝ => Real.sqrt ε_mid * Real.exp (-2 * t)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul
          (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id))
      have hexp4 : Tendsto (fun t : ℝ => 3 * δ / 4 - ε_mid * Real.exp (-4 * t)) atTop (𝓝 (3 * δ / 4)) := by
        have h2 : Tendsto (fun t : ℝ => ε_mid * Real.exp (-4 * t)) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul
            (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num : (-4 : ℝ) < 0) tendsto_id))
        simpa using tendsto_const_nhds.sub h2
      let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
        (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
      have hpi : Tendsto (fun t : ℝ =>
          ![Real.sqrt ε_mid * Real.exp (-2 * t), 0, 3 * δ / 4 - ε_mid * Real.exp (-4 * t), 0, 0])
          atTop (𝓝 ![0, 0, 3 * δ / 4, 0, 0]) := by
        rw [tendsto_pi_nhds]; intro i; fin_cases i
        · exact hexp2
        · exact tendsto_const_nhds
        · exact hexp4
        · exact tendsto_const_nhds
        · exact tendsto_const_nhds
      exact toEuc.continuous.continuousAt.tendsto.comp hpi
    exact hγ_lim.congr' (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht => (hflow_fwd t ht).symm)
  have hf_zmid : localBirth23Fun ρ δ z_mid = -4 * δ := by
    unfold localBirth23Fun
    have hrp : birthRPerpSq z_mid = ε_mid := by simp [birthRPerpSq, z_mid, Real.sq_sqrt hε_pos.le]
    have hxs : birthXShift z_mid = 3 * δ / 4 := by simp [birthXShift, z_mid, Real.sq_sqrt hε_pos.le]
    rw [hrp, birthRadBump_one_of_le hρ (by linarith), one_mul, hxs]
    have hp2 : c_p2 = 3 * δ / 4 + δ * birthDelta (3 / 4) := by
      unfold c_p2 localBirth23Fun
      have hr0 : birthRPerpSq (localBirth23_p2 δ) = 0 := by simp [birthRPerpSq, localBirth23_p2]
      have hx0 : birthXShift (localBirth23_p2 δ) / δ = 3 / 4 := by
        simp [birthXShift, localBirth23_p2]; field_simp [hδ.ne']
      rw [hr0, birthRadBump_one_of_le hρ (by positivity), one_mul, hx0]; rfl
    rw [show (3 * δ / 4) / δ = 3 / 4 by field_simp [hδ.ne']]; simp only [z_mid, mkEuc5_two]; dsimp [ε_mid]; linarith
  have hzmid_rp : birthRPerpSq z_mid < ρ ^ 2 := by
    simp [birthRPerpSq, z_mid, Real.sq_sqrt hε_pos.le]; linarith
  -- Flow `z_mid` backward to `c_below`:
  let K_bot : Set Euc5 := {y : Euc5 | birthRPerpSq y ≤ ρ ^ 2 ∧
    c_below ≤ localBirth23Fun ρ δ y ∧ localBirth23Fun ρ δ y ≤ -4 * δ}
  have hKbot_cpt : IsCompact K_bot := by
    have hc : ∀ i : Fin 5, Continuous (fun z : Euc5 => z i) := fun i => (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
    have hrp_c : Continuous birthRPerpSq := ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)
    have hcl : IsClosed K_bot := (isClosed_le hrp_c continuous_const).inter
      ((isClosed_le continuous_const (contDiff_localBirth23Fun ρ δ).continuous).inter
        (isClosed_le (contDiff_localBirth23Fun ρ δ).continuous continuous_const))
    exact (isCompact_closedBall (0 : Euc5) R_big).of_isClosed_subset hcl fun y hy => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hslab_norm y hy.1 hy.2.1 (by linarith [hy.2.2])).2
  obtain ⟨yb_min, hyb_K, hyb_le⟩ := hKbot_cpt.exists_isMinOn
    ⟨z_mid, hzmid_rp.le, by rw [hf_zmid]; linarith, by rw [hf_zmid]⟩ hspeed_cont.continuousOn
  let m_bot : ℝ := fderiv ℝ (localBirth23Fun ρ δ) yb_min (birthGradVF ρ δ yb_min)
  have hmbot_pos : 0 < m_bot := by
    rw [(fderiv_localBirth23Fun_birthGradVF_nonneg_and_pos_iff hρ hδ hM hsmall yb_min).2]
    exact ⟨fun h => by rw [h] at hyb_K; linarith [hyb_K.2.2, hcb.1],
           fun h => by rw [h] at hyb_K; linarith [hyb_K.2.2, hcb.1, hcb.2.1]⟩
  let T_lo : ℝ := -((-4 * δ - c_below) / m_bot + 1)
  have hTlo_neg : T_lo < 0 := by dsimp [T_lo]; have : 0 < (-4 * δ - c_below) / m_bot := div_pos (by linarith) hmbot_pos; linarith
  have hf_Tlo : localBirth23Fun ρ δ (W_b.flow T_lo z_mid) ≤ c_below := by
    by_contra hgt; push Not at hgt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ => localBirth23Fun ρ δ (W_b.flow τ z_mid))
      (fun τ => deriv (fun u => localBirth23Fun ρ δ (W_b.flow u z_mid)) τ) hTlo_neg
      (fun s _ => (hf_deriv_Wb z_mid s).continuousAt.continuousWithinAt)
      (fun s _ => (hf_deriv_Wb z_mid s).differentiableAt.hasDerivAt)
    have hKc : W_b.flow c z_mid ∈ K_bot := ⟨(hWb_rp_lt z_mid hzmid_rp c).le,
      le_trans hgt.le (hf_mono_Wb z_mid hc.1.le),
      by simpa [W_b.flow_zero, hf_zmid] using hf_mono_Wb z_mid hc.2.le⟩
    have hc_ge : m_bot ≤ deriv (fun u => localBirth23Fun ρ δ (W_b.flow u z_mid)) c := by
      rw [(hf_deriv_Wb z_mid c).deriv,
        swarmRadCut_one hRbig_pos (hslab_norm _ hKc.1 hKc.2.1 (by linarith [hKc.2.2])).2, one_mul]
      exact hyb_le hKc
    rw [W_b.flow_zero, hf_zmid, zero_sub] at hslope
    have hdiff_ge : m_bot * (-T_lo) ≤ -4 * δ - localBirth23Fun ρ δ (W_b.flow T_lo z_mid) :=
      (le_div_iff₀ (by linarith)).mp (by linarith)
    have hmul : m_bot * (-T_lo) = (-4 * δ - c_below) + m_bot := by dsimp [T_lo]; field_simp [hmbot_pos.ne']
    linarith
  have hf_cont_mid : Continuous (fun s => localBirth23Fun ρ δ (W_b.flow s z_mid)) :=
    (contDiff_localBirth23Fun ρ δ).continuous.comp
      (W_b.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨T_bot, hTbot_Icc, hTbot_eq⟩ := intermediate_value_Icc hTlo_neg.le hf_cont_mid.continuousOn
    ⟨hf_Tlo, by rw [W_b.flow_zero, hf_zmid]; linarith⟩
  have hTbot_neg : T_bot < 0 := lt_of_le_of_ne hTbot_Icc.2 fun h => by
    dsimp only at hTbot_eq; rw [h, W_b.flow_zero, hf_zmid] at hTbot_eq; linarith
  -- `β_base t := W_b.flow (t + T_bot) z_mid` solves BOTH `birthGradVF` AND `V_adapt` on `[0, ∞)`!
  let β_base : ℝ → Euc5 := fun t => W_b.flow (t + T_bot) z_mid
  have hf_β_bounds : ∀ t : ℝ, 0 ≤ t → c_below ≤ localBirth23Fun ρ δ (β_base t) ∧
      localBirth23Fun ρ δ (β_base t) ≤ c_p2 := fun t ht => by
    constructor
    · rw [← hTbot_eq]; exact hf_mono_Wb z_mid (by linarith)
    · exact ge_of_tendsto ((contDiff_localBirth23Fun ρ δ).continuous.continuousAt.tendsto.comp hflow_fwd_lim)
        (Filter.eventually_ge_atTop (t + T_bot) |>.mono fun u hu => hf_mono_Wb z_mid hu)
  have hβ_ball : ∀ t : ℝ, 0 ≤ t → β_base t ∈ Metric.ball (0 : Euc5) (R / 2) ∧ ‖β_base t‖ ≤ R_big := fun t ht => by
    have hbd := hf_β_bounds t ht
    have hnorm := hslab_norm _ (hWb_rp_lt z_mid hzmid_rp (t + T_bot)).le hbd.1 (by linarith [hbd.2, hcb.2.1, hcb.2.2])
    exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hnorm.1, hnorm.2⟩
  have hβ_bg_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt β_base (birthGradVF ρ δ (β_base t)) t := fun t ht => by
    have h1 := hasDerivAt_shift_add (W_b.flow_hasDerivAt (t + T_bot) z_mid)
    rwa [hWb_eq _ (hβ_ball t ht).2] at h1
  have hβ_lim : Tendsto β_base atTop (𝓝 (localBirth23_p2 δ)) :=
    hflow_fwd_lim.comp (tendsto_atTop_add_const_right atTop T_bot tendsto_id)
  have hβ_V_eq : ∀ t : ℝ, 0 ≤ t → V_adapt (β_base t) = birthGradVF ρ δ (β_base t) := fun t ht => by
    rcases le_or_gt (t + T_bot) 0 with hle | hgt
    · apply hV_out_f; left
      calc localBirth23Fun ρ δ (W_b.flow (t + T_bot) z_mid)
          ≤ localBirth23Fun ρ δ (W_b.flow 0 z_mid) := hf_mono_Wb z_mid hle
        _ = -4 * δ := by rw [W_b.flow_zero, hf_zmid]
    · apply hV_xs_p2; dsimp only [β_base]; rw [hflow_fwd _ hgt.le]; exact hγ_fwd_xs _
  have hβ_V_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt β_base (V_adapt (β_base t)) t := fun t ht => by
    rw [hβ_V_eq t ht]; exact hβ_bg_deriv t ht
  -- Apply `hcirc_conv_bg` to `β_base` to identify `β_base 0` on the exact round circle of radius `r_bot`!
  have hβ0_circ := hcirc_conv_bg β_base hβ_bg_deriv (by simpa only [β_base, zero_add] using hTbot_eq) hβ_lim
  have hWb_refl1 : ∀ t y, W_b.flow t (refl1 y) = refl1 (W_b.flow t y) := fun t y => by
    let L1 : Euc5 →L[ℝ] Euc5 := LinearMap.toContinuousLinearMap
      { toFun := refl1, map_add' := fun u v => by apply euc5_ext <;> simp [refl1]; ring,
        map_smul' := fun r v => by apply euc5_ext <;> simp [refl1] }
    have hV_r : ∀ z, W_b.V (refl1 z) = refl1 (W_b.V z) := fun z => by
      have hb : swarmRadCut R_big (refl1 z) = swarmRadCut R_big z := by simp only [swarmRadCut, norm_refl1]
      change swarmRadCut R_big (refl1 z) • birthGradVF ρ δ (refl1 z) = refl1 (swarmRadCut R_big z • birthGradVF ρ δ z)
      rw [hb, birthGradVF_refl1]; apply euc5_ext <;> simp [refl1]
    have hfun : (fun τ => refl1 (W_b.flow τ y)) = fun τ => W_b.flow τ (refl1 y) :=
      W_b.flow_unique (by simp [W_b.flow_zero]) fun s => by
        have h1 := L1.hasFDerivAt.comp_hasDerivAt s (W_b.flow_hasDerivAt s y)
        change HasDerivAt (fun τ => refl1 (W_b.flow τ y)) (refl1 (W_b.V (W_b.flow s y))) s at h1
        rwa [← hV_r] at h1
    exact (congrFun hfun t).symm
  have hβ_y1_0 : ∀ s : ℝ, W_b.flow s z_mid 1 = 0 := fun s => by
    have hfix : refl1 z_mid = z_mid := by apply euc5_ext <;> simp [refl1, z_mid]
    have h := hWb_refl1 s z_mid; rw [hfix] at h
    have h1 := congrArg (fun y : Euc5 => y 1) h; simp only [refl1, mkEuc5_one] at h1; linarith
  have hβ_y0_pos : ∀ s : ℝ, 0 < W_b.flow s z_mid 0 := fun s => by
    have hne : ∀ u : ℝ, W_b.flow u z_mid 0 ≠ 0 := fun u hu0 => by
      have hfix : rot01 Real.pi (W_b.flow u z_mid) = W_b.flow u z_mid := by
        apply euc5_ext <;> simp [rot01, hu0, hβ_y1_0 u]
      have hb := hWb_rot01 (-u) Real.pi (W_b.flow u z_mid)
      rw [hfix, W_b.flow_add, neg_add_cancel, W_b.flow_zero] at hb
      have h0 := congrArg (fun y : Euc5 => y 0) hb
      simp only [rot01, Real.cos_pi, Real.sin_pi, z_mid, mkEuc5_zero, mkEuc5_one] at h0
      linarith [Real.sqrt_pos.mpr hε_pos]
    have hcont : Continuous (fun u => W_b.flow u z_mid 0) :=
      (EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ).continuous.comp
        (W_b.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const))
    by_contra hle; push Not at hle
    have h0' : 0 < W_b.flow 0 z_mid 0 := by simp [W_b.flow_zero, z_mid, Real.sqrt_pos.mpr hε_pos]
    rcases le_or_gt s 0 with hs0 | hs0
    · obtain ⟨u, _, hu⟩ := intermediate_value_Icc hs0 hcont.continuousOn ⟨hle, h0'.le⟩; exact hne u hu
    · obtain ⟨u, _, hu⟩ := intermediate_value_Icc' hs0.le hcont.continuousOn ⟨hle, h0'.le⟩; exact hne u hu
  have hβ0_exact : β_base 0 = mkEuc5 r_bot 0 c_below 0 0 := by
    have h1 : β_base 0 1 = 0 := by simpa [β_base] using hβ_y1_0 T_bot
    have h0p : 0 < β_base 0 0 := by simpa [β_base] using hβ_y0_pos T_bot
    have hsq := hβ0_circ.2.2.2; rw [h1] at hsq
    have h0 : β_base 0 0 = r_bot := by nlinarith
    exact euc5_ext h0 h1 hβ0_circ.1 hβ0_circ.2.1 hβ0_circ.2.2.1
  -- === TOP ATTACHING CIRCLE FOR `p₃` ===
  let c_p3 : ℝ := localBirth23Fun ρ δ (localBirth23_p3 δ)
  let ε_top : ℝ := 4 * δ - c_p3
  have hεt_pos : 0 < ε_top := by dsimp [ε_top, c_p3]; linarith [hcb.2.2]
  have hεt_small : ε_top < ρ ^ 2 / 8 := by dsimp [ε_top, c_p3]; linarith [hcb.1, hcb.2.1]
  let z_top : Euc5 := mkEuc5 0 0 (-(3 * δ / 4) + ε_top) (Real.sqrt ε_top) 0
  let γ_bwd3 : ℝ → Euc5 := fun t =>
    mkEuc5 0 0 (-(3 * δ / 4) + ε_top * Real.exp (4 * t)) (Real.sqrt ε_top * Real.exp (2 * t)) 0
  have hγ3_xs : ∀ t : ℝ, birthXShift (γ_bwd3 t) = -(3 * δ / 4) := fun t => by
    simp only [birthXShift, γ_bwd3, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
    rw [mul_pow, Real.sq_sqrt hεt_pos.le, ← Real.exp_nat_mul]
    have h4 : (2 : ℕ) * (2 * t) = 4 * t := by ring
    rw [h4]; ring
  have hγ3_deriv : ∀ t : ℝ, t ≤ 0 → HasDerivAt γ_bwd3 (W_b.V (γ_bwd3 t)) t := fun t ht => by
    have hexp4 : Real.exp (4 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hrp : birthRPerpSq (γ_bwd3 t) = ε_top * Real.exp (4 * t) := by
      simp only [birthRPerpSq, γ_bwd3, mkEuc5_zero, mkEuc5_one, mkEuc5_three, mkEuc5_four]
      rw [mul_pow, Real.sq_sqrt hεt_pos.le, ← Real.exp_nat_mul]; ring_nf
    have hrp_le : birthRPerpSq (γ_bwd3 t) ≤ ρ ^ 2 / 4 := by rw [hrp]; nlinarith [Real.exp_pos (4 * t)]
    have hy2_le : |γ_bwd3 t 2| ≤ ρ ^ 2 / 2 + 2 * δ := by
      simp only [γ_bwd3, mkEuc5_two]; rw [abs_le]; constructor <;> nlinarith [Real.exp_pos (4 * t)]
    have hnorm : ‖γ_bwd3 t‖ ≤ R_big := by
      have hsq : ‖γ_bwd3 t‖ ^ 2 = birthRPerpSq (γ_bwd3 t) + γ_bwd3 t 2 ^ 2 := by rw [norm_sq_euc5]; unfold birthRPerpSq; ring
      have h2sq : γ_bwd3 t 2 ^ 2 ≤ (ρ ^ 2 / 2 + 2 * δ) ^ 2 := by have := abs_le.mp hy2_le; nlinarith
      nlinarith [norm_nonneg (γ_bwd3 t), sq_nonneg ρ, hRbig_pos]
    rw [hWb_eq _ hnorm, birthGradVF, birthInnerCut_one_of_mem hρ hrp_le hy2_le, one_smul, sub_self, zero_smul, add_zero]
    have hxs_d : birthXShift (γ_bwd3 t) / δ = -(3 / 4) := by rw [hγ3_xs]; field_simp [hδ.ne']
    have hd'_0 : 1 + birthDerivShift (birthXShift (γ_bwd3 t) / δ) = 0 := by
      rw [hxs_d]; exact (one_add_birthDerivShift_eq_zero_iff (-(3 / 4))).mpr (Or.inl rfl)
    have hd2 : HasDerivAt (fun s : ℝ => -(3 * δ / 4) + ε_top * Real.exp (4 * s))
        (4 * (ε_top * Real.exp (4 * t))) t := by
      have h1 : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by simpa using (hasDerivAt_id' t).const_mul (4 : ℝ)
      have h2 := (((Real.hasDerivAt_exp (4 * t)).comp t h1).const_mul ε_top).const_add (-(3 * δ / 4))
      have hval : ε_top * (Real.exp (4 * t) * 4) = 4 * (ε_top * Real.exp (4 * t)) := by ring
      rwa [hval] at h2
    have hd3 : HasDerivAt (fun s : ℝ => Real.sqrt ε_top * Real.exp (2 * s))
        (2 * (Real.sqrt ε_top * Real.exp (2 * t))) t := by
      have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
      have h2 := ((Real.hasDerivAt_exp (2 * t)).comp t h1).const_mul (Real.sqrt ε_top)
      have hval : Real.sqrt ε_top * (Real.exp (2 * t) * 2) = 2 * (Real.sqrt ε_top * Real.exp (2 * t)) := by ring
      rwa [hval] at h2
    have htot := hasDerivAt_mkEuc5' (hasDerivAt_const t 0) (hasDerivAt_const t 0) hd2 hd3 (hasDerivAt_const t 0)
    have hveq : mkEuc5 0 0 (4 * (ε_top * Real.exp (4 * t))) (2 * (Real.sqrt ε_top * Real.exp (2 * t))) 0 =
        birthInnerVF δ (γ_bwd3 t) := by
      dsimp only [birthInnerVF]; rw [hd'_0, hrp]; apply euc5_ext <;> simp [γ_bwd3]
    rwa [hveq] at htot
  have hflow_bwd3 : ∀ t : ℝ, t ≤ 0 → W_b.flow t z_top = γ_bwd3 t := fun t ht => by
    have hrev := ODE_solution_unique_of_mem_Icc_right
      (v := fun _ z => -(W_b.V z)) (s := fun _ => Set.univ) (K := W_b.lipConst)
      (fun _ _ => (W_b.lipschitzWith.neg).lipschitzOnWith)
      (f := fun s => W_b.flow (-s) z_top) (g := fun s => γ_bwd3 (-s))
      (fun s _ => (hasDerivAt_neg_rev (W_b.flow_hasDerivAt (-s) z_top)).continuousAt.continuousWithinAt)
      (fun s _ => (hasDerivAt_neg_rev (W_b.flow_hasDerivAt (-s) z_top)).hasDerivWithinAt)
      (fun _ _ => Set.mem_univ _)
      (fun s hs => (hasDerivAt_neg_rev (hγ3_deriv (-s) (by linarith [hs.1]))).continuousAt.continuousWithinAt)
      (fun s hs => (hasDerivAt_neg_rev (hγ3_deriv (-s) (by linarith [hs.1]))).hasDerivWithinAt)
      (fun _ _ => Set.mem_univ _)
      (by simp [W_b.flow_zero, γ_bwd3, z_top]) (a := 0) (b := -t) ⟨by linarith, le_rfl⟩
    simpa using hrev
  have hf_ztop : localBirth23Fun ρ δ z_top = 4 * δ := by
    unfold localBirth23Fun
    have hrp : birthRPerpSq z_top = ε_top := by simp [birthRPerpSq, z_top, Real.sq_sqrt hεt_pos.le]
    have hxs : birthXShift z_top = -(3 * δ / 4) := by simp [birthXShift, z_top, Real.sq_sqrt hεt_pos.le]
    rw [hrp, birthRadBump_one_of_le hρ (by linarith), one_mul, hxs]
    have hp3 : c_p3 = -(3 * δ / 4) + δ * birthDelta (-(3 / 4)) := by
      unfold c_p3 localBirth23Fun
      have hr0 : birthRPerpSq (localBirth23_p3 δ) = 0 := by simp [birthRPerpSq, localBirth23_p3]
      have hx0 : birthXShift (localBirth23_p3 δ) / δ = -(3 / 4) := by
        simp [birthXShift, localBirth23_p3]; field_simp [hδ.ne']
      rw [hr0, birthRadBump_one_of_le hρ (by positivity), one_mul, hx0]; rfl
    rw [show -(3 * δ / 4) / δ = -(3 / 4) by field_simp [hδ.ne']]; simp only [z_top, mkEuc5_two]; dsimp [ε_top]; linarith
  have hztop_rp : birthRPerpSq z_top < ρ ^ 2 := by
    simp [birthRPerpSq, z_top, Real.sq_sqrt hεt_pos.le]; linarith
  -- Flow `z_top` forward to `c_above`:
  let K_top : Set Euc5 := {y : Euc5 | birthRPerpSq y ≤ ρ ^ 2 ∧
    4 * δ ≤ localBirth23Fun ρ δ y ∧ localBirth23Fun ρ δ y ≤ c_above}
  have hKtop_cpt : IsCompact K_top := by
    have hc : ∀ i : Fin 5, Continuous (fun z : Euc5 => z i) := fun i => (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
    have hrp_c : Continuous birthRPerpSq := ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)
    have hcl : IsClosed K_top := (isClosed_le hrp_c continuous_const).inter
      ((isClosed_le continuous_const (contDiff_localBirth23Fun ρ δ).continuous).inter
        (isClosed_le (contDiff_localBirth23Fun ρ δ).continuous continuous_const))
    exact (isCompact_closedBall (0 : Euc5) R_big).of_isClosed_subset hcl fun y hy => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hslab_norm y hy.1 (by linarith [hy.2.1]) hy.2.2).2
  obtain ⟨yt_min, hyt_K, hyt_le⟩ := hKtop_cpt.exists_isMinOn
    ⟨z_top, hztop_rp.le, by rw [hf_ztop], by rw [hf_ztop]; linarith⟩ hspeed_cont.continuousOn
  let m_top : ℝ := fderiv ℝ (localBirth23Fun ρ δ) yt_min (birthGradVF ρ δ yt_min)
  have hmtop_pos : 0 < m_top := by
    rw [(fderiv_localBirth23Fun_birthGradVF_nonneg_and_pos_iff hρ hδ hM hsmall yt_min).2]
    exact ⟨fun h => by rw [h] at hyt_K; linarith [hyt_K.2.1, hcb.2.1, hcb.2.2],
           fun h => by rw [h] at hyt_K; linarith [hyt_K.2.1, hcb.2.2]⟩
  let T_hi : ℝ := (c_above - 4 * δ) / m_top + 1
  have hThi_pos : 0 < T_hi := by dsimp [T_hi]; have : 0 < (c_above - 4 * δ) / m_top := div_pos (by linarith) hmtop_pos; linarith
  have hf_Thi : c_above ≤ localBirth23Fun ρ δ (W_b.flow T_hi z_top) := by
    by_contra hlt; push Not at hlt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ => localBirth23Fun ρ δ (W_b.flow τ z_top))
      (fun τ => deriv (fun u => localBirth23Fun ρ δ (W_b.flow u z_top)) τ) hThi_pos
      (fun s _ => (hf_deriv_Wb z_top s).continuousAt.continuousWithinAt)
      (fun s _ => (hf_deriv_Wb z_top s).differentiableAt.hasDerivAt)
    have hKc : W_b.flow c z_top ∈ K_top := ⟨(hWb_rp_lt z_top hztop_rp c).le,
      by simpa [W_b.flow_zero, hf_ztop] using hf_mono_Wb z_top hc.1.le,
      le_trans (hf_mono_Wb z_top hc.2.le) hlt.le⟩
    have hc_ge : m_top ≤ deriv (fun u => localBirth23Fun ρ δ (W_b.flow u z_top)) c := by
      rw [(hf_deriv_Wb z_top c).deriv,
        swarmRadCut_one hRbig_pos (hslab_norm _ hKc.1 (by linarith [hKc.2.1]) hKc.2.2).2, one_mul]
      exact hyt_le hKc
    rw [W_b.flow_zero, hf_ztop, sub_zero] at hslope
    have hdiff_ge : m_top * T_hi ≤ localBirth23Fun ρ δ (W_b.flow T_hi z_top) - 4 * δ :=
      (le_div_iff₀ hThi_pos).mp (by linarith)
    have hmul : m_top * T_hi = (c_above - 4 * δ) + m_top := by dsimp [T_hi]; field_simp [hmtop_pos.ne']
    linarith
  have hf_cont_top : Continuous (fun s => localBirth23Fun ρ δ (W_b.flow s z_top)) :=
    (contDiff_localBirth23Fun ρ δ).continuous.comp
      (W_b.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨T_top, hTtop_Icc, hTtop_eq⟩ := intermediate_value_Icc hThi_pos.le hf_cont_top.continuousOn
    ⟨by rw [W_b.flow_zero, hf_ztop]; linarith, hf_Thi⟩
  have hTtop_pos : 0 < T_top := lt_of_le_of_ne hTtop_Icc.1 fun h => by
    dsimp only at hTtop_eq; rw [← h, W_b.flow_zero, hf_ztop] at hTtop_eq; linarith
  -- Symmetries of `W_b.flow s z_top`: `y 0 = y 1 = y 4 = 0`, `y 3 > 0`, `y 2 = c_above` at `T_top`:
  have htop_01 : ∀ s : ℝ, W_b.flow s z_top 0 = 0 ∧ W_b.flow s z_top 1 = 0 := fun s => by
    have hfix : refl01 z_top = z_top := by apply euc5_ext <;> simp [refl01, z_top]
    have h := hWb_refl01 s z_top; rw [hfix] at h
    have h0 := congrArg (fun y : Euc5 => y 0) h; have h1 := congrArg (fun y : Euc5 => y 1) h
    simp only [refl01, mkEuc5_zero, mkEuc5_one] at h0 h1; exact ⟨by linarith, by linarith⟩
  have htop_4 : ∀ s : ℝ, W_b.flow s z_top 4 = 0 := fun s => by
    have hfix : refl4 z_top = z_top := by apply euc5_ext <;> simp [refl4, z_top]
    have h := hWb_refl4 s z_top; rw [hfix] at h
    have h4 := congrArg (fun y : Euc5 => y 4) h; simp only [refl4, mkEuc5_four] at h4; linarith
  have htop_3_pos : ∀ s : ℝ, 0 < W_b.flow s z_top 3 := fun s => by
    have hne : ∀ u : ℝ, W_b.flow u z_top 3 ≠ 0 := fun u hu0 => by
      have hfix : rot34 Real.pi (W_b.flow u z_top) = W_b.flow u z_top := by
        apply euc5_ext <;> simp [rot34, hu0, htop_4 u]
      have hb := hWb_rot34 (-u) Real.pi (W_b.flow u z_top)
      rw [hfix, W_b.flow_add, neg_add_cancel, W_b.flow_zero] at hb
      have h3 := congrArg (fun y : Euc5 => y 3) hb
      simp only [rot34, Real.cos_pi, Real.sin_pi, z_top, mkEuc5_three, mkEuc5_four] at h3
      linarith [Real.sqrt_pos.mpr hεt_pos]
    have hcont : Continuous (fun u => W_b.flow u z_top 3) :=
      (EuclideanSpace.proj 3 : Euc5 →L[ℝ] ℝ).continuous.comp
        (W_b.contDiff_flow_joint.continuous.comp (continuous_id.prodMk continuous_const))
    by_contra hle; push Not at hle
    have h3' : 0 < W_b.flow 0 z_top 3 := by simp [W_b.flow_zero, z_top, Real.sqrt_pos.mpr hεt_pos]
    rcases le_or_gt s 0 with hs0 | hs0
    · obtain ⟨u, _, hu⟩ := intermediate_value_Icc hs0 hcont.continuousOn ⟨hle, h3'.le⟩; exact hne u hu
    · obtain ⟨u, _, hu⟩ := intermediate_value_Icc' hs0.le hcont.continuousOn ⟨hle, h3'.le⟩; exact hne u hu
  let r_top : ℝ := W_b.flow T_top z_top 3
  have hrtop_pos : 0 < r_top := htop_3_pos T_top
  have hrtop_lt : r_top < ρ := by
    have hrp := hWb_rp_lt z_top hztop_rp T_top
    have hsq : r_top ^ 2 < ρ ^ 2 := by
      dsimp [r_top]; unfold birthRPerpSq at hrp
      nlinarith [sq_nonneg (W_b.flow T_top z_top 0), sq_nonneg (W_b.flow T_top z_top 1),
        sq_nonneg (W_b.flow T_top z_top 4)]
    nlinarith
  have htop_end : W_b.flow T_top z_top = mkEuc5 0 0 c_above r_top 0 := by
    have hy2 : W_b.flow T_top z_top 2 = c_above := by
      have hbd := abs_localBirth23Fun_sub_proj2_le' (ρ := ρ) hδ (W_b.flow T_top z_top)
      have hTtop_val : localBirth23Fun ρ δ (W_b.flow T_top z_top) = c_above := hTtop_eq
      have hle_out : ρ ^ 2 + 2 * δ ≤ |W_b.flow T_top z_top 2| := by
        have := abs_le.mp hbd; rw [hTtop_val] at this
        rw [abs_of_pos (by linarith)]; linarith
      have heq := localBirth23Fun_eq_proj2_of_out hρ hδ (Or.inr hle_out)
      linarith
    exact euc5_ext (htop_01 T_top).1 (htop_01 T_top).2 hy2 rfl (htop_4 T_top)
  -- Assemble the final tuple!
  refine ⟨V_adapt, φ₂, φ₃, r_m2, r_m3, r_bot, r_top,
    hrm2_pos, hrm3_pos, hrbot_pos, hrbot_lt, hrtop_pos, hrtop_lt,
    hV_cd, hV_out_R, hV_lip, hV_grad,
    ⟨hp2_src, hφ2_p, hφ2_sm, hφ2s_sm,
      (Metric.closedBall_subset_closedBall (by linarith)).trans hcb2_2r,
      by rintro _ ⟨z, hz, rfl⟩
         have hys := φ₂.map_target (hcb2_2r (Metric.closedBall_subset_closedBall (by linarith) hz))
         simpa [Metric.mem_ball, dist_zero_right] using (hφ2_safe _ hys).2.2.2.2.2,
      fun z hz => hφ2_quad z (hcb2_2r (Metric.closedBall_subset_closedBall (by linarith) hz)),
      fun z hz => by
        have hys := φ₂.map_target (hcb2_2r (Metric.closedBall_subset_closedBall (by linarith) hz))
        rw [hV_on_φ2 _ hys]; exact hφ2_mg z hz⟩,
    ⟨hp3_src, hφ3_p, hφ3_sm, hφ3s_sm,
      (Metric.closedBall_subset_closedBall (by linarith)).trans hcb3_2r,
      by rintro _ ⟨z, hz, rfl⟩
         have hys := φ₃.map_target (hcb3_2r (Metric.closedBall_subset_closedBall (by linarith) hz))
         simpa [Metric.mem_ball, dist_zero_right] using (hφ3_safe _ hys).2.2.2.2.2,
      fun z hz => hφ3_quad z (hcb3_2r (Metric.closedBall_subset_closedBall (by linarith) hz)),
      fun z hz => by
        have hys := φ₃.map_target (hcb3_2r (Metric.closedBall_subset_closedBall (by linarith) hz))
        rw [hV_on_φ3 _ hys]; exact hφ3_mg z hz⟩,
    ?_, ?_, ?_⟩
  · -- Forward bottom attaching circle for `p₂`:
    intro θ
    refine ⟨fun t => rot01 θ (β_base t), ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [hβ0_exact]; apply euc5_ext <;> simp [rot01] <;> ring
    · intro t ht
      have h1 := (rot01CLM θ).hasFDerivAt.comp_hasDerivAt t (hβ_V_deriv t ht)
      change HasDerivAt (fun s => rot01 θ (β_base s)) (rot01 θ (V_adapt (β_base t))) t at h1
      rwa [← hV_rot01] at h1
    · intro t ht
      have hb := (hβ_ball t ht).1
      simpa [Metric.mem_ball, dist_zero_right, norm_rot01] using hb
    · have hfix : rot01 θ (localBirth23_p2 δ) = localBirth23_p2 δ := by
        apply euc5_ext <;> simp [rot01, localBirth23_p2]
      rw [← hfix]
      exact (rot01CLM θ).continuous.continuousAt.tendsto.comp hβ_lim
    · intro η hη
      let z_η : Euc5 := mkEuc5 (Real.sqrt η * Real.cos θ) (Real.sqrt η * Real.sin θ) 0 0 0
      have hzη_cb : z_η ∈ Metric.closedBall (0 : Euc5) r_m2 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖z_η‖ ^ 2 = η := by
          rw [norm_sq_euc5]; simp only [z_η, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
          exact sq_sqrt_mul_cos_add_sin hη.1.le θ
        exact le_of_sq_le_sq (norm_nonneg z_η) hrm2_pos.le (by rw [hsq]; linarith [hη.2, sq_nonneg r_m2])
      have hzη_tgt : z_η ∈ φ₂.target := hcb2_2r (Metric.closedBall_subset_closedBall (by linarith) hzη_cb)
      have hη_lt_ε : η < ε_mid := by
        have hsafe := hφ2_safe _ (φ₂.map_target hzη_tgt)
        have hq := hφ2_quad z_η hzη_tgt
        have hmq : morseQuad 2 5 z_η = -η := by
          rw [morseQuad_2_5]; simp only [z_η, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
          linarith [sq_sqrt_mul_cos_add_sin hη.1.le θ]
        rw [hmq] at hq; dsimp [ε_mid, c_p2]; linarith [hsafe.2.2.2.1]
      let t_η : ℝ := -(1 / 4) * Real.log (η / ε_mid)
      have htη_pos : 0 < t_η := by
        have hlog : Real.log (η / ε_mid) < 0 := Real.log_neg (div_pos hη.1 hε_pos) ((div_lt_one hε_pos).mpr hη_lt_ε)
        dsimp [t_η]; linarith
      have hexp4 : Real.exp (-4 * t_η) = η / ε_mid := by
        rw [show -4 * t_η = Real.log (η / ε_mid) by dsimp [t_η]; ring, Real.exp_log (div_pos hη.1 hε_pos)]
      have hexp2 : Real.exp (-2 * t_η) = Real.sqrt η / Real.sqrt ε_mid := by
        have hsq : (Real.exp (-2 * t_η)) ^ 2 = (Real.sqrt η / Real.sqrt ε_mid) ^ 2 := by
          rw [← Real.exp_nat_mul, show (2 : ℕ) * (-2 * t_η) = -4 * t_η by ring, hexp4,
            div_pow, Real.sq_sqrt hη.1.le, Real.sq_sqrt hε_pos.le]
        exact eq_of_sq_eq_sq (Real.exp_pos (-2 * t_η)).le
          (div_nonneg (Real.sqrt_nonneg η) (Real.sqrt_nonneg ε_mid)) hsq
      refine ⟨t_η - T_bot, by linarith, ?_⟩
      dsimp only [β_base]
      rw [show t_η - T_bot + T_bot = t_η by ring, hflow_fwd t_η htη_pos.le]
      have hy_coords := hφ2_coords z_η hzη_tgt
      have hy_xs : birthXShift (φ₂.symm z_η) = 3 * δ / 4 := by
        have h := (hφ2_xs z_η hzη_tgt).mpr (by simp [z_η]); linarith
      have hy2 : (φ₂.symm z_η) 2 = 3 * δ / 4 - η := by
        have := hy_xs; unfold birthXShift at this
        rw [hy_coords.1, hy_coords.2.1, hy_coords.2.2.1, hy_coords.2.2.2] at this
        have hsq01 := sq_sqrt_mul_cos_add_sin hη.1.le θ
        simp only [z_η, mkEuc5_zero, mkEuc5_one, mkEuc5_three, mkEuc5_four] at this
        linarith
      apply euc5_ext
      · simp only [rot01, γ_fwd, mkEuc5_zero, mkEuc5_one, hexp2, mul_zero, sub_zero]
        rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hε_pos).ne', hy_coords.1]; simp [z_η]; ring
      · simp only [rot01, γ_fwd, mkEuc5_zero, mkEuc5_one, hexp2, mul_zero, add_zero]
        rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hε_pos).ne', hy_coords.2.1]; simp [z_η]; ring
      · simp only [rot01, γ_fwd, mkEuc5_two, hexp4]
        rw [mul_div_cancel₀ _ hε_pos.ne', hy2]
      · simp [rot01, γ_fwd, hy_coords.2.2.1, z_η]
      · simp [rot01, γ_fwd, hy_coords.2.2.2, z_η]
  · -- Converse uniqueness of bottom attaching circle for `V_adapt`:
    intro α hα_d hα_0 hα_lim
    obtain ⟨K_V, hK_V⟩ := hV_lip
    -- `f ∘ α` is nondecreasing on `[0, ∞)`:
    have hfα_d : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s => localBirth23Fun ρ δ (α s))
        (fderiv ℝ (localBirth23Fun ρ δ) (α t) (V_adapt (α t))) t := fun t ht =>
      ((contDiff_localBirth23Fun ρ δ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hα_d t ht)
    have hfα_mono : MonotoneOn (fun s => localBirth23Fun ρ δ (α s)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht => (hfα_d t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hfα_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hfα_d t (interior_subset ht)).deriv]; exact (hV_grad _).1)
    -- Eventually `α t ∈ φ₂.symm '' ball 0 r_m2`:
    let U_m2 : Set Euc5 := φ₂.source ∩ φ₂ ⁻¹' Metric.ball (0 : Euc5) r_m2
    have hUm2_open : IsOpen U_m2 := φ₂.continuousOn.isOpen_inter_preimage φ₂.open_source Metric.isOpen_ball
    have hp2_Um2 : localBirth23_p2 δ ∈ U_m2 :=
      ⟨hp2_src, by rw [Set.mem_preimage, hφ2_p]; exact Metric.mem_ball_self hrm2_pos⟩
    obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp (hα_lim.eventually (hUm2_open.mem_nhds hp2_Um2))
    let T₂ : ℝ := max T₁ 0
    have hT₂_nn : 0 ≤ T₂ := le_max_right _ _
    have hα_in : ∀ t : ℝ, T₂ ≤ t → α t ∈ U_m2 := fun t ht => hT₁ t (le_trans (le_max_left _ _) ht)
    -- On `[T₂, ∞)`, `z t := φ₂ (α t)` solves `z' = morseGrad2 2 z` and `z → 0`:
    let z : ℝ → Euc5 := fun t => φ₂ (α t)
    have hz_d : ∀ t : ℝ, T₂ ≤ t → HasDerivAt z (morseGrad2 2 (z t)) t := fun t ht => by
      have hin := hα_in t ht
      have hfd := (hφ2_sm.contDiffAt (φ₂.open_source.mem_nhds hin.1)).differentiableAt (by simp) |>.hasFDerivAt
      have hcomp := hfd.comp_hasDerivAt t (hα_d t (le_trans hT₂_nn ht))
      have hcb : z t ∈ Metric.closedBall (0 : Euc5) r_m2 := Metric.ball_subset_closedBall hin.2
      have heq : fderiv ℝ φ₂ (α t) (V_adapt (α t)) = morseGrad2 2 (z t) := by
        have hleft := φ₂.left_inv hin.1
        have h1 := hφ2_mg (z t) hcb
        rw [hleft] at h1
        rw [hV_on_φ2 (α t) hin.1]
        exact h1
      rwa [hfd.fderiv, heq] at hcomp
    have hz_lim : Tendsto z atTop (𝓝 0) := by
      rw [← hφ2_p]
      exact (φ₂.continuousAt hp2_src).tendsto.comp hα_lim
    -- Repelling coordinates `i = 2, 3, 4` satisfy `(z t i * e^{-2t})' = 0` and tend to `0`, hence `z T₂ i = 0`:
    have hz_pos_zero : ∀ i : Fin 5, 2 ≤ i.1 → z T₂ i = 0 := fun i hi => by
      have hd : ∀ t : ℝ, T₂ ≤ t → HasDerivAt (fun s => z s i * Real.exp (-2 * s)) 0 t := fun t ht => by
        have hci : HasDerivAt (fun s => z s i) (morseGrad2 2 (z t) i) t :=
          (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hz_d t ht)
        have hvi : morseGrad2 2 (z t) i = 2 * z t i := by
          simp [morseGrad2, morseGradVec]
          intro hle; omega
        rw [hvi] at hci
        have hexp : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
          have h1 : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
          have h2 := (Real.hasDerivAt_exp (-2 * t)).comp t h1
          have hval : Real.exp (-2 * t) * -2 = -2 * Real.exp (-2 * t) := by ring
          rwa [hval] at h2
        have hmul := hci.mul hexp
        have hval : 2 * z t i * Real.exp (-2 * t) + z t i * (-2 * Real.exp (-2 * t)) = 0 := by ring
        rwa [hval] at hmul
      have hconst : ∀ t : ℝ, T₂ ≤ t → z t i * Real.exp (-2 * t) = z T₂ i * Real.exp (-2 * T₂) := fun t ht =>
        Convex.is_const_of_fderivWithin_eq_zero (convex_Ici T₂)
          (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hd s hs).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici T₂ s hs)]; ext; simp)
          (Set.mem_Ici.mpr ht) (Set.mem_Ici.mpr le_rfl)
      have hlim_i : Tendsto (fun t => z t i) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp hz_lim
      have hlim_prod : Tendsto (fun t => z t i * Real.exp (-2 * t)) atTop (𝓝 0) := by
        simpa using hlim_i.mul
          (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id))
      have hlim_c : Tendsto (fun t => z t i * Real.exp (-2 * t)) atTop (𝓝 (z T₂ i * Real.exp (-2 * T₂))) :=
        tendsto_const_nhds.congr' (Filter.eventually_ge_atTop T₂ |>.mono fun t ht => (hconst t ht).symm)
      exact (mul_eq_zero.mp (tendsto_nhds_unique hlim_c hlim_prod)).resolve_right (Real.exp_pos _).ne'
    have hT2_in := hα_in T₂ le_rfl
    have hT2_tgt : z T₂ ∈ φ₂.target := φ₂.map_source hT2_in.1
    have hT2_left : φ₂.symm (z T₂) = α T₂ := φ₂.left_inv hT2_in.1
    have hxs_T2 : birthXShift (α T₂) = 3 * δ / 4 := by
      have h := (hφ2_xs (z T₂) hT2_tgt).mpr (hz_pos_zero 2 (by decide))
      rw [hT2_left] at h; linarith
    have h34_T2 : α T₂ 3 = 0 ∧ α T₂ 4 = 0 := by
      have hc := hφ2_coords (z T₂) hT2_tgt; rw [hT2_left] at hc
      exact ⟨by rw [hc.2.2.1]; exact hz_pos_zero 3 (by decide),
             by rw [hc.2.2.2]; exact hz_pos_zero 4 (by decide)⟩
    let rT2_sq : ℝ := α T₂ 0 ^ 2 + α T₂ 1 ^ 2
    have hrT2_pos : 0 < rT2_sq := by
      by_contra hle; push Not at hle
      obtain ⟨h0, h1⟩ := eq_zero_of_sq_add_sq_le_zero hle
      have h2 : α T₂ 2 = 3 * δ / 4 := by
        have := hxs_T2; simp [birthXShift, h0, h1, h34_T2.1, h34_T2.2] at this; exact this
      have hαT2_p2 : α T₂ = localBirth23_p2 δ := by
        apply euc5_ext <;> simp [localBirth23_p2, h0, h1, h2, h34_T2.1, h34_T2.2]
      have hVp2 : V_adapt (localBirth23_p2 δ) = 0 := by
        rw [hV_xs_p2 _ (by simp [birthXShift, localBirth23_p2])]
        have hcut1 : birthInnerCut ρ δ (localBirth23_p2 δ) = 1 :=
          birthInnerCut_one_of_mem hρ (by simp [birthRPerpSq, localBirth23_p2]; positivity)
            (by simp only [localBirth23_p2, mkEuc5_two, abs_of_pos (by positivity : 0 < 3 * δ / 4)]; linarith)
        rw [birthGradVF, hcut1, one_smul, sub_self, zero_smul, add_zero]
        have hxs0 : birthXShift (localBirth23_p2 δ) / δ = 3 / 4 := by
          simp [birthXShift, localBirth23_p2]; field_simp [hδ.ne']
        have hdz : 1 + birthDerivShift (3 / 4) = 0 := (one_add_birthDerivShift_eq_zero_iff (3 / 4)).mpr (Or.inr rfl)
        dsimp only [birthInnerVF]; rw [hxs0, hdz]
        apply euc5_ext <;> simp [birthRPerpSq, localBirth23_p2]
      -- Backward uniqueness from `T₂` to `0` shows `α 0 = p₂`, contradicting `f(α 0) = c_below`!
      have hback := ODE_solution_unique_of_mem_Icc_right
        (v := fun _ w => -(V_adapt w)) (s := fun _ => Set.univ) (K := K_V)
        (fun _ _ => hK_V.neg.lipschitzOnWith)
        (f := fun s => α (T₂ - s)) (g := fun _ => localBirth23_p2 δ)
        (fun s hs => (hasDerivAt_sub_rev (hα_d (T₂ - s) (by linarith [hs.2]))).continuousAt.continuousWithinAt)
        (fun s hs => (hasDerivAt_sub_rev (hα_d (T₂ - s) (by linarith [hs.2]))).hasDerivWithinAt)
        (fun _ _ => Set.mem_univ _)
        (fun _ _ => continuousWithinAt_const)
        (fun s _ => by rw [hVp2, neg_zero]; exact hasDerivWithinAt_const _ _ _)
        (fun _ _ => Set.mem_univ _)
        (by simpa [sub_zero] using hαT2_p2) (a := 0) (b := T₂) ⟨hT₂_nn, le_rfl⟩
      simp only [sub_self] at hback; rw [hback] at hα_0; linarith [hcb.1]
    have hrT2_lt_ε : rT2_sq < ε_mid := by
      have hsafe := hφ2_safe (α T₂) hT2_in.1
      have hfT : localBirth23Fun ρ δ (α T₂) = c_p2 - rT2_sq := by
        have hq := hφ2_quad (z T₂) hT2_tgt; rw [hT2_left] at hq
        have hc := hφ2_coords (z T₂) hT2_tgt; rw [hT2_left] at hc
        have hmq : morseQuad 2 5 (z T₂) = -rT2_sq := by
          rw [morseQuad_2_5, ← hc.1, ← hc.2.1, hz_pos_zero 2 (by decide), hz_pos_zero 3 (by decide),
            hz_pos_zero 4 (by decide)]
          dsimp [rT2_sq]; ring
        rw [hmq] at hq; dsimp [c_p2]; linarith
      dsimp [ε_mid]; linarith [hsafe.2.2.2.1]
    obtain ⟨θ', hcos', hsin'⟩ := exists_polar_angle' (a := α T₂ 0) (b := α T₂ 1)
      (Real.sqrt_pos.mpr hrT2_pos) (by rw [Real.sq_sqrt hrT2_pos.le])
    let t₀ : ℝ := -(1 / 4) * Real.log (rT2_sq / ε_mid)
    have ht₀_pos : 0 < t₀ := by
      have hlog : Real.log (rT2_sq / ε_mid) < 0 := Real.log_neg (div_pos hrT2_pos hε_pos) ((div_lt_one hε_pos).mpr hrT2_lt_ε)
      dsimp [t₀]; linarith
    have hexp4 : Real.exp (-4 * t₀) = rT2_sq / ε_mid := by
      rw [show -4 * t₀ = Real.log (rT2_sq / ε_mid) by dsimp [t₀]; ring, Real.exp_log (div_pos hrT2_pos hε_pos)]
    have hexp2 : Real.exp (-2 * t₀) = Real.sqrt rT2_sq / Real.sqrt ε_mid := by
      have hsq : (Real.exp (-2 * t₀)) ^ 2 = (Real.sqrt rT2_sq / Real.sqrt ε_mid) ^ 2 := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (-2 * t₀) = -4 * t₀ by ring, hexp4,
          div_pow, Real.sq_sqrt hrT2_pos.le, Real.sq_sqrt hε_pos.le]
      exact eq_of_sq_eq_sq (Real.exp_pos (-2 * t₀)).le
        (div_nonneg (Real.sqrt_nonneg rT2_sq) (Real.sqrt_nonneg ε_mid)) hsq
    let T_match : ℝ := t₀ - T_bot
    have hTm_pos : 0 < T_match := by dsimp [T_match]; linarith
    have hαT2_eq : α T₂ = rot01 θ' (β_base T_match) := by
      dsimp only [β_base, T_match]
      rw [show t₀ - T_bot + T_bot = t₀ by ring, hflow_fwd t₀ ht₀_pos.le]
      have hy2 : α T₂ 2 = 3 * δ / 4 - rT2_sq := by
        have := hxs_T2; dsimp [rT2_sq, birthXShift] at this ⊢; rw [h34_T2.1, h34_T2.2] at this; linarith
      apply euc5_ext
      · simp only [rot01, γ_fwd, mkEuc5_zero, mkEuc5_one, hexp2, mul_zero, sub_zero]
        rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hε_pos).ne', mul_comm]; exact hcos'
      · simp only [rot01, γ_fwd, mkEuc5_zero, mkEuc5_one, hexp2, mul_zero, add_zero]
        rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hε_pos).ne', mul_comm]; exact hsin'
      · simp only [rot01, γ_fwd, mkEuc5_two, hexp4]
        rw [mul_div_cancel₀ _ hε_pos.ne']; exact hy2
      · simp [rot01, γ_fwd, h34_T2.1]
      · simp [rot01, γ_fwd, h34_T2.2]
    have hrotβ_d : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s => rot01 θ' (β_base s))
        (V_adapt (rot01 θ' (β_base t))) t := fun t ht => by
      have h1 := (rot01CLM θ').hasFDerivAt.comp_hasDerivAt t (hβ_V_deriv t ht)
      change HasDerivAt (fun s => rot01 θ' (β_base s)) (rot01 θ' (V_adapt (β_base t))) t at h1
      rwa [← hV_rot01] at h1
    have hα0_eq : α 0 = rot01 θ' (β_base 0) := by
      rcases le_total T_match T₂ with hle | hge
      · have heq := ODE_solution_unique_of_mem_Icc_right
          (v := fun _ w => -(V_adapt w)) (s := fun _ => Set.univ) (K := K_V)
          (fun _ _ => hK_V.neg.lipschitzOnWith)
          (f := fun s => α (T₂ - s)) (g := fun s => rot01 θ' (β_base (T_match - s)))
          (fun s hs => (hasDerivAt_sub_rev (hα_d (T₂ - s) (by linarith [hs.2]))).continuousAt.continuousWithinAt)
          (fun s hs => (hasDerivAt_sub_rev (hα_d (T₂ - s) (by linarith [hs.2]))).hasDerivWithinAt)
          (fun _ _ => Set.mem_univ _)
          (fun s hs => (hasDerivAt_sub_rev (hrotβ_d (T_match - s) (by linarith [hs.2]))).continuousAt.continuousWithinAt)
          (fun s hs => (hasDerivAt_sub_rev (hrotβ_d (T_match - s) (by linarith [hs.2]))).hasDerivWithinAt)
          (fun _ _ => Set.mem_univ _)
          (by simpa [sub_zero] using hαT2_eq) (a := 0) (b := T_match) ⟨hTm_pos.le, le_rfl⟩
        simp only [sub_self] at heq
        have hT_eq : T₂ - T_match = 0 := by
          by_contra hne
          have hpos : 0 < T₂ - T_match := lt_of_le_of_ne (by linarith) (Ne.symm hne)
          have hfeq : localBirth23Fun ρ δ (α (T₂ - T_match)) = c_below := by
            rw [heq, localBirth23Fun_rot01]; simpa only [β_base, zero_add] using hTbot_eq
          let mid := (T₂ - T_match) / 2
          have hconst_mid : ∀ u ∈ Set.Ioo (0 : ℝ) (T₂ - T_match), localBirth23Fun ρ δ (α u) = c_below :=
            fun u hu => le_antisymm
              (by rw [← hfeq]; exact hfα_mono (Set.mem_Ici.mpr hu.1.le) (Set.mem_Ici.mpr hpos.le) hu.2.le)
              (by rw [← hα_0]; exact hfα_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.1.le) hu.1.le)
          have hd0 : deriv (fun u => localBirth23Fun ρ δ (α u)) mid = 0 := by
            have hev : (fun u => localBirth23Fun ρ δ (α u)) =ᶠ[𝓝 mid] fun _ => c_below :=
              Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩) hconst_mid
            rw [hev.deriv_eq, deriv_const]
          have hdpos : 0 < deriv (fun u => localBirth23Fun ρ δ (α u)) mid := by
            rw [(hfα_d mid (by dsimp [mid]; linarith)).deriv, (hV_grad _).2]
            have hfmid := hconst_mid mid ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
            exact ⟨fun h => by rw [h] at hfmid; linarith [hcb.1],
                   fun h => by rw [h] at hfmid; linarith [hcb.1, hcb.2.1]⟩
          linarith
        rwa [hT_eq] at heq
      · have heq := ODE_solution_unique_of_mem_Icc_right
          (v := fun _ w => -(V_adapt w)) (s := fun _ => Set.univ) (K := K_V)
          (fun _ _ => hK_V.neg.lipschitzOnWith)
          (f := fun s => α (T₂ - s)) (g := fun s => rot01 θ' (β_base (T_match - s)))
          (fun s hs => (hasDerivAt_sub_rev (hα_d (T₂ - s) (by linarith [hs.2]))).continuousAt.continuousWithinAt)
          (fun s hs => (hasDerivAt_sub_rev (hα_d (T₂ - s) (by linarith [hs.2]))).hasDerivWithinAt)
          (fun _ _ => Set.mem_univ _)
          (fun s hs => (hasDerivAt_sub_rev (hrotβ_d (T_match - s) (by linarith [hs.2]))).continuousAt.continuousWithinAt)
          (fun s hs => (hasDerivAt_sub_rev (hrotβ_d (T_match - s) (by linarith [hs.2]))).hasDerivWithinAt)
          (fun _ _ => Set.mem_univ _)
          (by simpa [sub_zero] using hαT2_eq) (a := 0) (b := T₂) ⟨hT₂_nn, le_rfl⟩
        simp only [sub_self] at heq
        have hT_eq : T_match - T₂ = 0 := by
          by_contra hne
          have hpos : 0 < T_match - T₂ := lt_of_le_of_ne (by linarith) (Ne.symm hne)
          have hfeq : localBirth23Fun ρ δ (β_base (T_match - T₂)) = c_below := by
            rw [← localBirth23Fun_rot01 ρ δ θ', ← heq, hα_0]
          let mid := (T_match - T₂) / 2
          have hconst_mid : ∀ u ∈ Set.Ioo (0 : ℝ) (T_match - T₂), localBirth23Fun ρ δ (β_base u) = c_below :=
            fun u hu => le_antisymm (by rw [← hfeq]; exact hf_mono_Wb z_mid (by linarith [hu.2]))
              (by rw [← hTbot_eq]; exact hf_mono_Wb z_mid (by linarith [hu.1]))
          have hd0 : deriv (fun u => localBirth23Fun ρ δ (β_base u)) mid = 0 := by
            have hev : (fun u => localBirth23Fun ρ δ (β_base u)) =ᶠ[𝓝 mid] fun _ => c_below :=
              Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩) hconst_mid
            rw [hev.deriv_eq, deriv_const]
          have hdpos : 0 < deriv (fun u => localBirth23Fun ρ δ (β_base u)) mid := by
            have hd_β : HasDerivAt (fun u => localBirth23Fun ρ δ (β_base u))
                (fderiv ℝ (localBirth23Fun ρ δ) (β_base mid) (V_adapt (β_base mid))) mid :=
              ((contDiff_localBirth23Fun ρ δ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt mid
                (hβ_V_deriv mid (by dsimp [mid]; linarith))
            rw [hd_β.deriv, (hV_grad _).2]
            have hfmid := hconst_mid mid ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
            exact ⟨fun h => by rw [h] at hfmid; linarith [hcb.1],
                   fun h => by rw [h] at hfmid; linarith [hcb.1, hcb.2.1]⟩
          linarith
        rwa [hT_eq] at heq
    rw [hα0_eq, hβ0_exact]
    refine ⟨rfl, rfl, rfl, ?_⟩
    simp only [rot01, mkEuc5_zero, mkEuc5_one, mul_zero, sub_zero, add_zero]
    calc (Real.cos θ' * r_bot) ^ 2 + (Real.sin θ' * r_bot) ^ 2
        = r_bot ^ 2 * (Real.sin θ' ^ 2 + Real.cos θ' ^ 2) := by ring
      _ = r_bot ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq]
      _ = r_bot ^ 2 := mul_one _
  · -- Top attaching circle for `p₃`:
    intro θ η hη
    let z_η : Euc5 := mkEuc5 0 0 0 (Real.sqrt η * Real.cos θ) (Real.sqrt η * Real.sin θ)
    have hzη_cb : z_η ∈ Metric.closedBall (0 : Euc5) r_m3 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖z_η‖ ^ 2 = η := by
        rw [norm_sq_euc5]; simp only [z_η, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        exact sq_sqrt_mul_cos_add_sin hη.1.le θ
      exact le_of_sq_le_sq (norm_nonneg z_η) hrm3_pos.le (by rw [hsq]; linarith [hη.2, sq_nonneg r_m3])
    have hzη_tgt : z_η ∈ φ₃.target := hcb3_2r (Metric.closedBall_subset_closedBall (by linarith) hzη_cb)
    have hη_lt_ε : η < ε_top := by
      have hsafe := hφ3_safe _ (φ₃.map_target hzη_tgt)
      have hq := hφ3_quad z_η hzη_tgt
      have hmq : morseQuad 3 5 z_η = η := by
        rw [morseQuad_3_5]; simp only [z_η, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
        linarith [sq_sqrt_mul_cos_add_sin hη.1.le θ]
      rw [hmq] at hq; dsimp [ε_top, c_p3]; linarith [hsafe.2.2.2.2.1]
    let t_start : ℝ := (1 / 4) * Real.log (η / ε_top)
    have ht_neg : t_start < 0 := by
      have hlog : Real.log (η / ε_top) < 0 := Real.log_neg (div_pos hη.1 hεt_pos) ((div_lt_one hεt_pos).mpr hη_lt_ε)
      dsimp [t_start]; linarith
    have hexp4 : Real.exp (4 * t_start) = η / ε_top := by
      rw [show 4 * t_start = Real.log (η / ε_top) by dsimp [t_start]; ring, Real.exp_log (div_pos hη.1 hεt_pos)]
    have hexp2 : Real.exp (2 * t_start) = Real.sqrt η / Real.sqrt ε_top := by
      have hsq : (Real.exp (2 * t_start)) ^ 2 = (Real.sqrt η / Real.sqrt ε_top) ^ 2 := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (2 * t_start) = 4 * t_start by ring, hexp4,
          div_pow, Real.sq_sqrt hη.1.le, Real.sq_sqrt hεt_pos.le]
      exact eq_of_sq_eq_sq (Real.exp_pos (2 * t_start)).le
        (div_nonneg (Real.sqrt_nonneg η) (Real.sqrt_nonneg ε_top)) hsq
    let T_tot : ℝ := T_top - t_start
    refine ⟨fun t => rot34 θ (W_b.flow (t + t_start) z_top), T_tot, by dsimp [T_tot]; linarith, ?_, ?_, ?_⟩
    · dsimp only; rw [zero_add, hflow_bwd3 t_start ht_neg.le]
      have hy_coords := hφ3_coords z_η hzη_tgt
      have hy_xs : birthXShift (φ₃.symm z_η) = -(3 * δ / 4) := by
        have h := (hφ3_xs z_η hzη_tgt).mpr (by simp [z_η]); linarith
      have hy2 : (φ₃.symm z_η) 2 = -(3 * δ / 4) + η := by
        have := hy_xs; unfold birthXShift at this
        rw [hy_coords.1, hy_coords.2.1, hy_coords.2.2.1, hy_coords.2.2.2] at this
        have hsq34 := sq_sqrt_mul_cos_add_sin hη.1.le θ
        simp only [z_η, mkEuc5_zero, mkEuc5_one, mkEuc5_three, mkEuc5_four] at this
        linarith
      apply euc5_ext
      · simp [rot34, γ_bwd3, hy_coords.1, z_η]
      · simp [rot34, γ_bwd3, hy_coords.2.1, z_η]
      · simp only [rot34, γ_bwd3, mkEuc5_two, hexp4]
        rw [mul_div_cancel₀ _ hεt_pos.ne', hy2]
      · simp only [rot34, γ_bwd3, mkEuc5_three, mkEuc5_four, hexp2, mul_zero, sub_zero]
        rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hεt_pos).ne', hy_coords.2.2.1]; simp [z_η]; ring
      · simp only [rot34, γ_bwd3, mkEuc5_three, mkEuc5_four, hexp2, mul_zero, add_zero]
        rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hεt_pos).ne', hy_coords.2.2.2]; simp [z_η]; ring
    · dsimp only [T_tot]; rw [show T_top - t_start + t_start = T_top by ring, htop_end]
      apply euc5_ext <;> simp [rot34] <;> ring
    · intro t ht
      have hs_ge : t_start ≤ t + t_start := by linarith [ht.1]
      have hs_le : t + t_start ≤ T_top := by dsimp [T_tot] at ht; linarith [ht.2]
      have hf_ge_start : c_p3 + η ≤ localBirth23Fun ρ δ (W_b.flow (t + t_start) z_top) := by
        have hstart_eq : localBirth23Fun ρ δ (W_b.flow t_start z_top) = c_p3 + η := by
          rw [hflow_bwd3 t_start ht_neg.le]; unfold localBirth23Fun
          have hrp : birthRPerpSq (γ_bwd3 t_start) = η := by
            simp only [birthRPerpSq, γ_bwd3, mkEuc5_zero, mkEuc5_one, mkEuc5_three, mkEuc5_four]
            rw [mul_pow, Real.sq_sqrt hεt_pos.le, ← Real.exp_nat_mul,
              show (2 : ℕ) * (2 * t_start) = 4 * t_start by ring, hexp4, mul_div_cancel₀ _ hεt_pos.ne']
            ring
          rw [hrp, birthRadBump_one_of_le hρ (by linarith), one_mul, hγ3_xs]
          have hp3 : c_p3 = -(3 * δ / 4) + δ * birthDelta (-(3 / 4)) := by
            unfold c_p3 localBirth23Fun
            have hr0 : birthRPerpSq (localBirth23_p3 δ) = 0 := by simp [birthRPerpSq, localBirth23_p3]
            have hx0 : birthXShift (localBirth23_p3 δ) / δ = -(3 / 4) := by
              simp [birthXShift, localBirth23_p3]; field_simp [hδ.ne']
            rw [hr0, birthRadBump_one_of_le hρ (by positivity), one_mul, hx0]; rfl
          rw [show -(3 * δ / 4) / δ = -(3 / 4) by field_simp [hδ.ne']]
          simp only [γ_bwd3, mkEuc5_two, hexp4]; rw [mul_div_cancel₀ _ hεt_pos.ne']; linarith
        rw [← hstart_eq]; exact hf_mono_Wb z_top hs_ge
      have hf_le_above : localBirth23Fun ρ δ (W_b.flow (t + t_start) z_top) ≤ c_above := by
        rw [← hTtop_eq]; exact hf_mono_Wb z_top hs_le
      have hnorm := hslab_norm _ (hWb_rp_lt z_top hztop_rp (t + t_start)).le
        (by linarith [hcb.1, hcb.2.1, hη.1]) hf_le_above
      have hV_eq : V_adapt (W_b.flow (t + t_start) z_top) = birthGradVF ρ δ (W_b.flow (t + t_start) z_top) := by
        rcases le_or_gt (t + t_start) 0 with hle | hgt
        · rw [hflow_bwd3 _ hle]; exact hV_xs_p3 _ (hγ3_xs _)
        · apply hV_out_f; right
          calc 4 * δ = localBirth23Fun ρ δ (W_b.flow 0 z_top) := by rw [W_b.flow_zero, hf_ztop]
            _ ≤ localBirth23Fun ρ δ (W_b.flow (t + t_start) z_top) := hf_mono_Wb z_top hgt.le
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 := hasDerivAt_shift_add (W_b.flow_hasDerivAt (t + t_start) z_top)
        rw [hWb_eq _ hnorm.2, ← hV_eq] at h1
        have h2 := (rot34CLM θ).hasFDerivAt.comp_hasDerivAt t h1
        change HasDerivAt (fun s => rot34 θ (W_b.flow (s + t_start) z_top))
          (rot34 θ (V_adapt (W_b.flow (t + t_start) z_top))) t at h2
        rwa [← hV_rot34] at h2
      · rw [Metric.mem_ball, dist_zero_right, norm_rot34]; exact hnorm.1
      · intro hEq
        have hfEq := congrArg (localBirth23Fun ρ δ) hEq
        rw [localBirth23Fun_rot34] at hfEq; linarith [hcb.2.1, hη.1]
      · intro hEq
        have hfEq := congrArg (localBirth23Fun ρ δ) hEq
        rw [localBirth23Fun_rot34] at hfEq; linarith [hη.1]

end Part1AdaptedBirthEuc

/-! ## Part 2 — Simultaneous Manifold Lift & `morseGrad2 3 → 2` Reversal -/

section Part2ManifoldAdaptedBirth

/-- Complete output bundle of simultaneous `morseGrad2`-adapted `(2, 3)` births across a locally
finite pairwise-disjoint family of regular neighborhoods `W i ∋ p₀ i`. -/
structure W2SwarmBirthData5D
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (F : M → ℝ) (X : SmoothVectorField 5 M)
    (p₀ : ι → M) (W : ι → Set M) (η_h : ι → ℝ) where
  e_box : ι → OpenPartialHomeomorph M Euc5
  R : ι → ℝ
  ρ : ι → ℝ
  δ : ι → ℝ
  r_bot : ι → ℝ
  r_top : ι → ℝ
  K_box : ι → Set M
  F_born : M → ℝ
  X_born : SmoothVectorField 5 M
  φ₂ : ι → OpenPartialHomeomorph M Euc5
  φ₃ : ι → OpenPartialHomeomorph M Euc5
  r_m2 : ι → ℝ
  r_m3 : ι → ℝ
  hparams : ∀ i, 0 < R i ∧ 0 < ρ i ∧ 0 < δ i ∧ 0 < r_bot i ∧ r_bot i < ρ i ∧
    0 < r_top i ∧ r_top i < ρ i ∧ 0 < r_m2 i ∧ 0 < r_m3 i ∧
    ρ i + ρ i ^ 2 + 12 * δ i < R i / 2
  he_ma : ∀ i, e_box i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M
  hcb_R : ∀ i, Metric.closedBall (0 : Euc5) (R i) ⊆ (e_box i).target
  hW_R : ∀ i, (e_box i).symm '' Metric.closedBall (0 : Euc5) (R i) ⊆ W i
  hK_eq : ∀ i, K_box i = (e_box i).symm '' Metric.closedBall (0 : Euc5) (3 * R i / 4)
  hK_cpt : ∀ i, IsCompact (K_box i) ∧ K_box i ⊆ W i
  hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_born
  hF_out : ∀ x, (∀ i, x ∉ K_box i) → F_born x = F x
  hX_out : ∀ x, (∀ i, x ∉ K_box i) → X_born.toFun x = X.toFun x
  hF_cb : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R i),
    F_born ((e_box i).symm y) = F (p₀ i) + localBirth23Fun (ρ i) (δ i) y
  hcrit_ball : ∀ i, ∀ y ∈ Metric.ball (0 : Euc5) (R i),
    IsCriticalPt 5 F_born ((e_box i).symm y) ↔
      y = localBirth23_p2 (δ i) ∨ y = localBirth23_p3 (δ i)
  hvals : ∀ i, F (p₀ i) - η_h i < F_born ((e_box i).symm (localBirth23_p2 (δ i))) ∧
    F_born ((e_box i).symm (localBirth23_p2 (δ i))) < F_born ((e_box i).symm (localBirth23_p3 (δ i))) ∧
    F_born ((e_box i).symm (localBirth23_p3 (δ i))) < F (p₀ i) + η_h i
  hφ2_ma : ∀ i, φ₂ i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M
  hφ2_src : ∀ i, (e_box i).symm (localBirth23_p2 (δ i)) ∈ (φ₂ i).source ∧
    φ₂ i ((e_box i).symm (localBirth23_p2 (δ i))) = 0
  hφ2_cb : ∀ i, Metric.closedBall (0 : Euc5) (r_m2 i) ⊆ (φ₂ i).target ∧
    (φ₂ i).symm '' Metric.closedBall (0 : Euc5) (r_m2 i) ⊆ (e_box i).symm '' Metric.ball (0 : Euc5) (R i / 2)
  hφ2_F : ∀ i, ∀ z ∈ Metric.closedBall (0 : Euc5) (r_m2 i),
    F_born ((φ₂ i).symm z) = F_born ((e_box i).symm (localBirth23_p2 (δ i))) + morseQuad 2 5 z
  hφ2_X : ∀ i, ∀ z ∈ Metric.closedBall (0 : Euc5) (r_m2 i),
    chartVec (φ₂ i) X_born.toFun z = morseGrad2 2 z
  hφ3_ma : ∀ i, φ₃ i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M
  hφ3_src : ∀ i, (e_box i).symm (localBirth23_p3 (δ i)) ∈ (φ₃ i).source ∧
    φ₃ i ((e_box i).symm (localBirth23_p3 (δ i))) = 0
  hφ3_cb : ∀ i, Metric.closedBall (0 : Euc5) (r_m3 i) ⊆ (φ₃ i).target ∧
    (φ₃ i).symm '' Metric.closedBall (0 : Euc5) (r_m3 i) ⊆ (e_box i).symm '' Metric.ball (0 : Euc5) (R i / 2)
  hφ3_F : ∀ i, ∀ z ∈ Metric.closedBall (0 : Euc5) (r_m3 i),
    F_born ((φ₃ i).symm z) = F_born ((e_box i).symm (localBirth23_p3 (δ i))) + morseQuad 3 5 z
  hφ3_X : ∀ i, ∀ z ∈ Metric.closedBall (0 : Euc5) (r_m3 i),
    chartVec (φ₃ i) X_born.toFun z = morseGrad2 3 z
  hMorse : IsMorse 5 F → IsMorse 5 F_born
  hX_nn : ∀ x : M, 0 ≤ X_born.lieDeriv F_born x
  hX_pos : ∀ x : M, 0 < X_born.lieDeriv F_born x ↔ ¬ IsCriticalPt 5 F_born x
  hcirc2_fwd : ∀ i, ∀ θ : ℝ, ∃ γ : ℝ → M,
    γ 0 = (e_box i).symm (mkEuc5 (r_bot i * Real.cos θ) (r_bot i * Real.sin θ) (-(ρ i ^ 2 + 7 * δ i)) 0 0) ∧
    X_born.IsIntegralCurve γ (Set.Ioi 0) ∧ ContinuousOn γ (Set.Ici 0) ∧
    (∀ t : ℝ, 0 ≤ t → γ t ∈ (e_box i).symm '' Metric.ball (0 : Euc5) (R i / 2)) ∧
    Tendsto γ atTop (𝓝 ((e_box i).symm (localBirth23_p2 (δ i)))) ∧
    (∀ η ∈ Set.Ioo (0 : ℝ) (r_m2 i ^ 2 / 4), ∃ T > 0,
      γ T = (φ₂ i).symm (mkEuc5 (Real.sqrt η * Real.cos θ) (Real.sqrt η * Real.sin θ) 0 0 0))
  hcirc2_conv : ∀ i, ∀ α : ℝ → M,
    X_born.IsIntegralCurve α (Set.Ioi 0) → ContinuousOn α (Set.Ici 0) →
    (∀ t : ℝ, 0 ≤ t → α t ∈ (e_box i).symm '' Metric.closedBall (0 : Euc5) (R i / 2)) →
    F_born (α 0) = F (p₀ i) - (ρ i ^ 2 + 7 * δ i) →
    Tendsto α atTop (𝓝 ((e_box i).symm (localBirth23_p2 (δ i)))) →
    let y₀ := e_box i (α 0)
    y₀ 2 = -(ρ i ^ 2 + 7 * δ i) ∧ y₀ 3 = 0 ∧ y₀ 4 = 0 ∧ y₀ 0 ^ 2 + y₀ 1 ^ 2 = r_bot i ^ 2
  hcirc3_top : ∀ i, ∀ θ : ℝ, ∀ η ∈ Set.Ioo (0 : ℝ) (r_m3 i ^ 2 / 4), ∃ (γ : ℝ → M) (T : ℝ),
    0 < T ∧
    γ 0 = (φ₃ i).symm (mkEuc5 0 0 0 (Real.sqrt η * Real.cos θ) (Real.sqrt η * Real.sin θ)) ∧
    γ T = (e_box i).symm (mkEuc5 0 0 (ρ i ^ 2 + 7 * δ i) (r_top i * Real.cos θ) (r_top i * Real.sin θ)) ∧
    X_born.IsIntegralCurve γ (Set.Ioo 0 T) ∧ ContinuousOn γ (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, γ t ∈ (e_box i).symm '' Metric.ball (0 : Euc5) (R i / 2) ∧
      0 < X_born.lieDeriv F_born (γ t))

/-- Helper: compose a maximal-atlas chart `e_box : M → Euc5` with a smooth Euclidean diffeomorphism
`φ_euc : Euc5 → Euc5` whose domain contains `closedBall 0 r_m` inside `ball 0 (R/2)`, computing
`chartVec` via the chain rule! -/
private lemma compose_box_morse_chart_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {e_box : OpenPartialHomeomorph M Euc5}
    (he_ma : e_box ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R r_m : ℝ} (hR : 0 < R) (hrm : 0 < r_m)
    (hcb_R : Metric.closedBall (0 : Euc5) R ⊆ e_box.target)
    {φ_euc : OpenPartialHomeomorph Euc5 Euc5}
    {q_euc : Euc5} (hq_src : q_euc ∈ φ_euc.source) (hq_0 : φ_euc q_euc = 0)
    (hφ_sm : ContDiffOn ℝ ∞ φ_euc φ_euc.source)
    (hφs_sm : ContDiffOn ℝ ∞ φ_euc.symm φ_euc.target)
    (hcb_rm : Metric.closedBall (0 : Euc5) r_m ⊆ φ_euc.target)
    (hrm_in : φ_euc.symm '' Metric.closedBall (0 : Euc5) r_m ⊆ Metric.ball (0 : Euc5) (R / 2))
    {X : SmoothVectorField 5 M} {V : Euc5 → Euc5}
    (hX_V : ∀ y ∈ Metric.closedBall (0 : Euc5) (R / 2), chartVec e_box X.toFun y = V y)
    {k : ℕ}
    (hV_mg : ∀ z ∈ Metric.closedBall (0 : Euc5) r_m, fderiv ℝ φ_euc (φ_euc.symm z) (V (φ_euc.symm z)) = morseGrad2 k z) :
    ∃ φ : OpenPartialHomeomorph M Euc5,
      φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧
      e_box.symm q_euc ∈ φ.source ∧ φ (e_box.symm q_euc) = 0 ∧
      Metric.closedBall (0 : Euc5) r_m ⊆ φ.target ∧
      (∀ z ∈ Metric.closedBall (0 : Euc5) r_m, φ.symm z = e_box.symm (φ_euc.symm z)) ∧
      φ.symm '' Metric.closedBall (0 : Euc5) r_m ⊆ e_box.symm '' Metric.ball (0 : Euc5) (R / 2) ∧
      (∀ z ∈ Metric.closedBall (0 : Euc5) r_m, chartVec φ X.toFun z = morseGrad2 k z) := by
  let φ_r := φ_euc.restrOpen (Metric.ball (0 : Euc5) (R / 2)) Metric.isOpen_ball
  let φ := e_box.trans φ_r
  have he_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e_box e_box.source :=
    contMDiffOn_of_mem_maximalAtlas he_ma
  have hes_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e_box.symm e_box.target :=
    contMDiffOn_symm_of_mem_maximalAtlas he_ma
  have hφ_src_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ φ.source :=
    (hφ_sm.mono (t := φ_r.source) fun _ hy => (by exact hy.1)).contMDiffOn.comp (he_sm.mono (by exact fun _ hx => hx.1)) fun _ hx => hx.2
  have hφ_tgt_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ.symm φ.target :=
    (hes_sm.mono (t := φ_r.source) fun _ hy => hcb_R (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith : R / 2 ≤ R) (by exact hy.2)))).comp
      (hφs_sm.mono (t := φ.target) fun _ hz => (by exact hz.1.1)).contMDiffOn fun _ hz => φ_r.map_target hz.1
  have hφ_ma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M :=
    mem_maximalAtlas_of_contMDiffOn φ hφ_src_sm hφ_tgt_sm
  have hcb_tgt : Metric.closedBall (0 : Euc5) r_m ⊆ φ.target := fun z hz => by
    have hzt : z ∈ φ_euc.target := hcb_rm hz
    have hball : φ_euc.symm z ∈ Metric.ball (0 : Euc5) (R / 2) := hrm_in ⟨z, hz, rfl⟩
    have hzr : z ∈ φ_r.target := ⟨hzt, hball⟩
    have hqt : φ_euc.symm z ∈ e_box.target :=
      hcb_R (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hball))
    exact ⟨hzr, hqt⟩
  have hq_ball : q_euc ∈ Metric.ball (0 : Euc5) (R / 2) := by
    have h0 : (0 : Euc5) ∈ Metric.closedBall (0 : Euc5) r_m := Metric.mem_closedBall_self hrm.le
    have h1 := hrm_in ⟨0, h0, rfl⟩
    have hsym : φ_euc.symm 0 = q_euc := by rw [← hq_0, φ_euc.left_inv hq_src]
    rwa [hsym] at h1
  have hq_tgt : q_euc ∈ e_box.target :=
    hcb_R (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hq_ball))
  refine ⟨φ, hφ_ma, ⟨e_box.map_target hq_tgt, by
      change e_box (e_box.symm q_euc) ∈ φ_r.source
      rw [e_box.right_inv hq_tgt]; exact ⟨hq_src, hq_ball⟩⟩,
    by change φ_euc (e_box (e_box.symm q_euc)) = 0; rw [e_box.right_inv hq_tgt, hq_0],
    hcb_tgt, fun _ _ => rfl,
    by rintro _ ⟨z, hz, rfl⟩; exact ⟨φ_euc.symm z, hrm_in ⟨z, hz, rfl⟩, rfl⟩,
    fun z hz => ?_⟩
  have hzt : z ∈ φ_euc.target := hcb_rm hz
  have hy_ball : φ_euc.symm z ∈ Metric.ball (0 : Euc5) (R / 2) := hrm_in ⟨z, hz, rfl⟩
  have hy_cb : φ_euc.symm z ∈ Metric.closedBall (0 : Euc5) (R / 2) := Metric.ball_subset_closedBall hy_ball
  have hy_etgt : φ_euc.symm z ∈ e_box.target :=
    hcb_R (Metric.closedBall_subset_closedBall (by linarith) hy_cb)
  have hx_esrc : e_box.symm (φ_euc.symm z) ∈ e_box.source := e_box.map_target hy_etgt
  have hφ_at : DifferentiableAt ℝ φ_euc (φ_euc.symm z) :=
    (hφ_sm.contDiffAt (φ_euc.open_source.mem_nhds (φ_euc.map_target hzt))).differentiableAt (by simp)
  have he_at : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box (e_box.symm (φ_euc.symm z)) :=
    (he_sm.contMDiffAt (e_box.open_source.mem_nhds hx_esrc)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (e_box.symm (φ_euc.symm z))
    (by rw [e_box.right_inv hy_etgt]; exact hφ_at.mdifferentiableAt) he_at
  change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (φ_euc ∘ e_box) (e_box.symm (φ_euc.symm z))
    (X.toFun (e_box.symm (φ_euc.symm z))) = morseGrad2 k z
  rw [hcomp, ContinuousLinearMap.comp_apply, e_box.right_inv hy_etgt, hφ_at.hasFDerivAt.hasMFDerivAt.mfderiv]
  change fderiv ℝ φ_euc (φ_euc.symm z) (chartVec e_box X.toFun (φ_euc.symm z)) = morseGrad2 k z
  rw [hX_V (φ_euc.symm z) hy_cb]
  exact hV_mg z hz

set_option maxHeartbeats 2400000 in
/-- Single-neighborhood adapted `(2, 3)` birth on any smooth Hausdorff 5-manifold. -/
private lemma exists_local_adapted_23_birth_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M}
    (hX_nn : ∀ x : M, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x : M, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    {p₀ : M} (hXp : 0 < X.lieDeriv F p₀)
    {W : Set M} (hW_open : IsOpen W) (hp₀_W : p₀ ∈ W)
    {η_h : ℝ} (hη_pos : 0 < η_h) :
    Nonempty (W2SwarmBirthData5D F X (fun _ : Unit => p₀) (fun _ : Unit => W) (fun _ : Unit => η_h)) := by
  classical
  obtain ⟨e_box, R₀, hR₀_pos, _, _, he_ma, hcb₀, hW₀, he_F, he_Xpos, he_Xchart⟩ :=
    exists_regular_flowbox_chart_5d hF hXp hW_open hp₀_W
  obtain ⟨M_st, hM_ge1, hM_bd⟩ := exists_deriv_smoothTransition_bound
  let R : ℝ := min R₀ (η_h / 2)
  have hR_pos : 0 < R := lt_min hR₀_pos (by positivity)
  have hcb_R : Metric.closedBall (0 : Euc5) R ⊆ e_box.target :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hcb₀
  have hW_R : e_box.symm '' Metric.closedBall (0 : Euc5) R ⊆ W :=
    (Set.image_mono (Metric.closedBall_subset_closedBall (min_le_left _ _))).trans hW₀
  let ρ : ℝ := min (R / 8) (1 / 8)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ_le_R8 : ρ ≤ R / 8 := min_le_left _ _
  have hρ_le_8 : ρ ≤ 1 / 8 := min_le_right _ _
  let δ : ℝ := ρ ^ 2 / (100 * M_st)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hsmall : 8 * M_st * δ < ρ ^ 2 := by
    dsimp [δ]; field_simp [show M_st ≠ 0 by linarith]; nlinarith [sq_pos_of_pos hρ_pos]
  have hδρ : 60 * δ < ρ ^ 2 := by
    dsimp [δ]; rw [div_eq_mul_inv, show 60 * (ρ ^ 2 * (100 * M_st)⁻¹) = (60 / (100 * M_st)) * ρ ^ 2 by ring]
    have hfrac : 60 / (100 * M_st) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith [sq_pos_of_pos hρ_pos]
  have hbox_in : ρ + ρ ^ 2 + 12 * δ < R / 2 := by
    have hρ2 : ρ ^ 2 ≤ ρ / 8 := by nlinarith
    nlinarith
  obtain ⟨V_adapt, φ2_euc, φ3_euc, r_m2, r_m3, r_bot, r_top,
      hrm2_pos, hrm3_pos, hrbot_pos, hrbot_lt, hrtop_pos, hrtop_lt,
      hV_cd, hV_out_R, _, hV_grad,
      ⟨hp2_esrc, hφ2e_p, hφ2e_sm, hφ2es_sm, hφ2e_cb, hφ2e_in, hφ2e_q, hφ2e_mg⟩,
      ⟨hp3_esrc, hφ3e_p, hφ3e_sm, hφ3es_sm, hφ3e_cb, hφ3e_in, hφ3e_q, hφ3e_mg⟩,
      hcirc2_fwd, hcirc2_conv, hcirc3_top⟩ :=
    w2_swarm_birth23_morseGrad2_euc hρ_pos hδ_pos hM_bd hsmall hδρ hbox_in
  have he_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e_box e_box.source :=
    contMDiffOn_of_mem_maximalAtlas he_ma
  have hes_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e_box.symm e_box.target :=
    contMDiffOn_symm_of_mem_maximalAtlas he_ma
  let K_in : Set M := e_box.symm '' Metric.closedBall (0 : Euc5) (R / 2)
  let K_box : Set M := e_box.symm '' Metric.closedBall (0 : Euc5) (3 * R / 4)
  have hcb_34 : Metric.closedBall (0 : Euc5) (3 * R / 4) ⊆ e_box.target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hcb_R
  obtain ⟨χ, hχ_sm, hχ_Icc, hχ_one, hχ_van, hKbox_cpt, hKbox_sub⟩ :=
    chartBump e_box he_sm (0 : Euc5) (r₁ := R / 2) (r₂ := 3 * R / 4) (by positivity) (by linarith) hcb_34
  have hKbox_W : K_box ⊆ W :=
    (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith))).trans hW_R
  let U_R : Set M := e_box.symm '' Metric.ball (0 : Euc5) R
  have hUR_open : IsOpen U_R := by
    have hEq : U_R = e_box.source ∩ e_box ⁻¹' Metric.ball (0 : Euc5) R := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyt := hcb_R (Metric.ball_subset_closedBall hy)
        exact ⟨e_box.map_target hyt, by simpa [e_box.right_inv hyt] using hy⟩
      · rintro ⟨hxs, hxy⟩; exact ⟨e_box x, hxy, e_box.left_inv hxs⟩
    rw [hEq]; exact e_box.continuousOn.isOpen_inter_preimage e_box.open_source Metric.isOpen_ball
  let F_born : M → ℝ := fun x =>
    if x ∈ U_R then F p₀ + localBirth23Fun ρ δ (e_box x) else F x
  have hFborn_out_in : ∀ x ∉ K_in, F_born x = F x := fun x hx => by
    dsimp only [F_born]; split_ifs with hU
    · rcases hU with ⟨y, hy, rfl⟩
      have hyt := hcb_R (Metric.ball_subset_closedBall hy)
      have hy_ge : R / 2 ≤ ‖y‖ := by
        by_contra hlt; push Not at hlt
        exact hx ⟨y, by simpa [Metric.mem_closedBall, dist_zero_right] using hlt.le, rfl⟩
      rw [e_box.right_inv hyt, localBirth23Fun_eq_proj2_of_norm_ge hρ_pos hδ_pos (by linarith), he_F y hyt]
    · rfl
  have hFborn_out : ∀ x ∉ K_box, F_born x = F x := fun x hx =>
    hFborn_out_in x fun hin => hx (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith)) hin)
  have hKin_cpt : IsCompact K_in :=
    (isCompact_closedBall (0 : Euc5) (R / 2)).image_of_continuousOn
      (e_box.continuousOn_symm.mono ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb_R))
  have hFborn_ev_out : ∀ x ∉ K_in, F_born =ᶠ[𝓝 x] F := fun x hx =>
    Filter.eventually_of_mem (hKin_cpt.isClosed.isOpen_compl.mem_nhds hx) fun z hz => hFborn_out_in z hz
  have hFborn_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_born := by
    intro x
    by_cases hU : x ∈ U_R
    · have hev : F_born =ᶠ[𝓝 x] fun z => F p₀ + localBirth23Fun ρ δ (e_box z) :=
        Filter.eventually_of_mem (hUR_open.mem_nhds hU) fun z hz => by simp [F_born, hz]
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
      have hxs : x ∈ e_box.source := by
        rcases hU with ⟨y, hy, rfl⟩; exact e_box.map_target (hcb_R (Metric.ball_subset_closedBall hy))
      exact (contDiff_const.add (contDiff_localBirth23Fun ρ δ)).contMDiff.contMDiffAt.comp x
        (he_sm.contMDiffAt (e_box.open_source.mem_nhds hxs))
    · have hx_not : x ∉ K_in := fun hin => hU (Set.image_mono (Metric.closedBall_subset_ball (by linarith)) hin)
      exact (hF x).congr_of_eventuallyEq (hFborn_ev_out x hx_not)
  have hFborn_cb : ∀ y ∈ Metric.closedBall (0 : Euc5) R,
      F_born (e_box.symm y) = F p₀ + localBirth23Fun ρ δ y := fun y hy => by
    by_cases hyb : y ∈ Metric.ball (0 : Euc5) R
    · have hmem : e_box.symm y ∈ U_R := ⟨y, hyb, rfl⟩
      simp only [F_born, hmem, ↓reduceIte, e_box.right_inv (hcb_R hy)]
    · have hy_ge : R ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hyb
      have hx_not : e_box.symm y ∉ K_in := by
        rintro ⟨z, hz, heq⟩
        have hyz := e_box.symm.injOn (hcb_R hy) ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb_R hz) heq.symm
        rw [hyz] at hy_ge
        have : ‖z‖ ≤ R / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        linarith
      rw [hFborn_out_in _ hx_not, localBirth23Fun_eq_proj2_of_norm_ge hρ_pos hδ_pos (by linarith), he_F y (hcb_R hy)]
  -- Blended adapted vector field `X_born := (1 - χ) • X + pushforwardChart e_box V_adapt χ`:
  let X_push : SmoothVectorField 5 M :=
    SmoothVectorField.pushforwardChart e_box he_sm hes_sm V_adapt hV_cd
      χ hχ_sm K_box hKbox_cpt.isClosed hKbox_sub hχ_van
  let X_born : SmoothVectorField 5 M :=
    SmoothVectorField.add
      (SmoothVectorField.smul (fun x => 1 - χ x) (contMDiff_const.sub hχ_sm) X) X_push
  have hXborn_out : ∀ x ∉ K_box, X_born.toFun x = X.toFun x := fun x hx => by
    change (1 - χ x) • X.toFun x + X_push.toFun x = X.toFun x
    rw [hχ_van x hx, sub_zero, one_smul,
      SmoothVectorField.pushforwardChart_eq_zero_of_not_mem _ _ _ _ _ _ _ _ _ _ _ hx, add_zero]
  have hXborn_in_chart : ∀ y ∈ Metric.closedBall (0 : Euc5) (R / 2),
      chartVec e_box X_born.toFun y = V_adapt y := fun y hy => by
    have hyt : y ∈ e_box.target := hcb_R (Metric.closedBall_subset_closedBall (by linarith) hy)
    have hxs : e_box.symm y ∈ e_box.source := e_box.map_target hyt
    have hχ1 : χ (e_box.symm y) = 1 := hχ_one _ ⟨y, hy, rfl⟩
    change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box (e_box.symm y)
      ((1 - χ (e_box.symm y)) • X.toFun (e_box.symm y) + X_push.toFun (e_box.symm y)) = _
    rw [hχ1, sub_self, zero_smul, zero_add]
    have hleft : e_box.symm (e_box (e_box.symm y)) = e_box.symm y := e_box.left_inv hxs
    have hcast : ∀ {w₁ w₂ : M} (h : w₁ = w₂) (u : TangentSpace (𝓘(ℝ, Euc5)) w₁),
        mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box w₂ (h ▸ u) =
          mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box w₁ u := by intro w₁ w₂ h; subst h; intro u; rfl
    change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box (e_box.symm y)
      (if hxe : e_box.symm y ∈ e_box.source then
        χ (e_box.symm y) • (e_box.left_inv hxe ▸
          (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box.symm (e_box (e_box.symm y))
            (V_adapt (e_box (e_box.symm y))) :
            TangentSpace (𝓘(ℝ, Euc5)) (e_box.symm (e_box (e_box.symm y)))))
      else 0) = _
    simp only [hxs, ↓reduceDIte, hχ1, one_smul]
    rw [hcast hleft]
    have hcomp := mfderiv_comp (e_box (e_box.symm y))
      (he_sm.contMDiffAt (e_box.open_source.mem_nhds (e_box.map_target (e_box.map_source hxs))) |>.mdifferentiableAt (by simp))
      (hes_sm.contMDiffAt (e_box.open_target.mem_nhds (e_box.map_source hxs)) |>.mdifferentiableAt (by simp))
    have h1 := congrArg (fun L => L (V_adapt (e_box (e_box.symm y)))) hcomp
    have hev_id : (e_box ∘ e_box.symm) =ᶠ[𝓝 (e_box (e_box.symm y))] id :=
      Filter.eventually_of_mem (e_box.open_target.mem_nhds (e_box.map_source hxs)) fun z hz => e_box.right_inv hz
    have hmf_id : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (e_box ∘ e_box.symm) (e_box (e_box.symm y)) =
        ContinuousLinearMap.id ℝ Euc5 := by rw [hev_id.mfderiv_eq]; exact mfderiv_id
    rw [hmf_id] at h1
    change V_adapt (e_box (e_box.symm y)) =
      mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box (e_box.symm (e_box (e_box.symm y)))
        (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box.symm (e_box (e_box.symm y))
          (V_adapt (e_box (e_box.symm y)))) at h1
    rw [e_box.right_inv hyt] at h1 ⊢; exact h1.symm
  -- Critical points inside `ball 0 R`:
  have hcrit_ball : ∀ y ∈ Metric.ball (0 : Euc5) R,
      IsCriticalPt 5 F_born (e_box.symm y) ↔ y = localBirth23_p2 δ ∨ y = localBirth23_p3 δ := fun y hy => by
    have hyt := hcb_R (Metric.ball_subset_closedBall hy)
    have hxs := e_box.map_target hyt
    rw [isCriticalPt_iff_chart (n := 5) he_ma hxs (hFborn_sm (e_box.symm y) |>.of_le (by simp)), e_box.right_inv hyt]
    have hev : (F_born ∘ e_box.symm) =ᶠ[𝓝 y] fun z => F p₀ + localBirth23Fun ρ δ z :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz => hFborn_cb z (Metric.ball_subset_closedBall hz)
    rw [hev.fderiv_eq]
    have hfd : fderiv ℝ (fun z => F p₀ + localBirth23Fun ρ δ z) y = fderiv ℝ (localBirth23Fun ρ δ) y :=
      ((hasFDerivAt_const (F p₀) y).add ((contDiff_localBirth23Fun ρ δ).differentiable (by simp) y).hasFDerivAt).fderiv
        |>.trans (by simp)
    rw [hfd]; exact localBirth23Fun_critical_iff hρ_pos hδ_pos hM_bd hsmall y
  have hp2_ball : localBirth23_p2 δ ∈ Metric.ball (0 : Euc5) (R / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖localBirth23_p2 δ‖ ^ 2 = (3 * δ / 4) ^ 2 := by rw [norm_sq_euc5]; simp [localBirth23_p2]
    nlinarith [norm_nonneg (localBirth23_p2 δ)]
  have hp3_ball : localBirth23_p3 δ ∈ Metric.ball (0 : Euc5) (R / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖localBirth23_p3 δ‖ ^ 2 = (3 * δ / 4) ^ 2 := by rw [norm_sq_euc5]; simp [localBirth23_p3]
    nlinarith [norm_nonneg (localBirth23_p3 δ)]
  have hcb_crit := localBirth23Fun_crit_bounds hρ_pos hδ_pos
  have hvals : F p₀ - η_h < F_born (e_box.symm (localBirth23_p2 δ)) ∧
      F_born (e_box.symm (localBirth23_p2 δ)) < F_born (e_box.symm (localBirth23_p3 δ)) ∧
      F_born (e_box.symm (localBirth23_p3 δ)) < F p₀ + η_h := by
    rw [hFborn_cb _ (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hp2_ball)),
        hFborn_cb _ (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hp3_ball))]
    have hR_η : R ≤ η_h / 2 := min_le_right _ _
    exact ⟨by linarith [hcb_crit.1], by linarith [hcb_crit.2.1], by linarith [hcb_crit.2.2]⟩
  -- Compose `morseGrad2` charts `φ₂, φ₃`:
  obtain ⟨φ₂, hφ2_ma, hφ2_src, hφ2_0, hφ2_tgt, hφ2_symm, hφ2_in, hφ2_X⟩ :=
    compose_box_morse_chart_5d he_ma hR_pos hrm2_pos hcb_R hp2_esrc hφ2e_p hφ2e_sm hφ2es_sm
      hφ2e_cb hφ2e_in hXborn_in_chart hφ2e_mg
  obtain ⟨φ₃, hφ3_ma, hφ3_src, hφ3_0, hφ3_tgt, hφ3_symm, hφ3_in, hφ3_X⟩ :=
    compose_box_morse_chart_5d he_ma hR_pos hrm3_pos hcb_R hp3_esrc hφ3e_p hφ3e_sm hφ3es_sm
      hφ3e_cb hφ3e_in hXborn_in_chart hφ3e_mg
  -- `IsMorse 5 F → IsMorse 5 F_born`:
  have hMorse : IsMorse 5 F → IsMorse 5 F_born := fun hFM x _ hxCrit => by
    by_cases hU : x ∈ U_R
    · rcases hU with ⟨y, hy, rfl⟩
      have hyt := hcb_R (Metric.ball_subset_closedBall hy)
      have hxs := e_box.map_target hyt
      have hy_crit : y = localBirth23_p2 δ ∨ y = localBirth23_p3 δ := (hcrit_ball y hy).mp hxCrit
      rw [isNondegenerateCrit_iff_chart (n := 5) he_ma hxs (hFborn_sm _ |>.of_le (by simp)), e_box.right_inv hyt]
      have hev : (F_born ∘ e_box.symm) =ᶠ[𝓝 y] fun z => F p₀ + localBirth23Fun ρ δ z :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz => hFborn_cb z (Metric.ball_subset_closedBall hz)
      have hev_fd : fderiv ℝ (F_born ∘ e_box.symm) =ᶠ[𝓝 y] fderiv ℝ (localBirth23Fun ρ δ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
        have hev_z : (F_born ∘ e_box.symm) =ᶠ[𝓝 z] fun u => F p₀ + localBirth23Fun ρ δ u :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun u hu => hFborn_cb u (Metric.ball_subset_closedBall hu)
        rw [hev_z.fderiv_eq]
        exact ((hasFDerivAt_const (F p₀) z).add ((contDiff_localBirth23Fun ρ δ).differentiable (by simp) z).hasFDerivAt).fderiv
          |>.trans (by simp)
      have hfd0 : fderiv ℝ (F_born ∘ e_box.symm) y = 0 := by
        rw [hev.fderiv_eq]
        have hfd_add : fderiv ℝ (fun z => F p₀ + localBirth23Fun ρ δ z) y = fderiv ℝ (localBirth23Fun ρ δ) y :=
          ((hasFDerivAt_const (F p₀) y).add ((contDiff_localBirth23Fun ρ δ).differentiable (by simp) y).hasFDerivAt).fderiv
            |>.trans (by simp)
        rw [hfd_add]; exact (localBirth23Fun_critical_iff hρ_pos hδ_pos hM_bd hsmall y).mpr hy_crit
      rw [hev_fd.fderiv_eq]; exact ⟨hfd0, localBirth23Fun_hessian_bijective hρ_pos hδ_pos hy_crit⟩
    · have hx_not : x ∉ K_in := fun hin => hU (Set.image_mono (Metric.closedBall_subset_ball (by linarith)) hin)
      have hev := hFborn_ev_out x hx_not
      exact (isNondegenerateCrit_congr_of_eventuallyEq hev).mpr
        (hFM x (Set.mem_univ x) ((isCriticalPt_congr_of_eventuallyEq hev).mp hxCrit))
  -- Strict gradient-likeness:
  have hXborn_grad : (∀ x : M, 0 ≤ X_born.lieDeriv F_born x) ∧
      (∀ x : M, 0 < X_born.lieDeriv F_born x ↔ ¬ IsCriticalPt 5 F_born x) := by
    have hpt : ∀ x : M, 0 ≤ X_born.lieDeriv F_born x ∧
        (0 < X_born.lieDeriv F_born x ↔ ¬ IsCriticalPt 5 F_born x) := fun x => by
      by_cases hxK : x ∈ K_box
      · rcases hxK with ⟨y, hy, rfl⟩
        have hy_R : y ∈ Metric.ball (0 : Euc5) R := Metric.closedBall_subset_ball (by linarith) hy
        have hyt : y ∈ e_box.target := hcb_R (Metric.ball_subset_closedBall hy_R)
        have hxs : e_box.symm y ∈ e_box.source := e_box.map_target hyt
        have hfd_Fborn : fderiv ℝ (F_born ∘ e_box.symm) y = fderiv ℝ (localBirth23Fun ρ δ) y := by
          have hev : (F_born ∘ e_box.symm) =ᶠ[𝓝 y] fun z => F p₀ + localBirth23Fun ρ δ z :=
            Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy_R) fun z hz =>
              hFborn_cb z (Metric.ball_subset_closedBall hz)
          rw [hev.fderiv_eq]
          exact ((hasFDerivAt_const (F p₀) y).add
            ((contDiff_localBirth23Fun ρ δ).differentiable (by simp) y).hasFDerivAt).fderiv.trans (by simp)
        have hpush : X_push.lieDeriv F_born (e_box.symm y) =
            χ (e_box.symm y) * fderiv ℝ (localBirth23Fun ρ δ) y (V_adapt y) := by
          rw [SmoothVectorField.lieDeriv_pushforwardChart _ _ _ _ _ _ _ _ _ _ _ hFborn_sm hxs,
            e_box.right_inv hyt, hfd_Fborn]
        have hX_term : X.lieDeriv F_born (e_box.symm y) =
            X.lieDeriv F (e_box.symm y) * fderiv ℝ (localBirth23Fun ρ δ) y (mkEuc5 0 0 1 0 0) := by
          rw [X.lieDeriv_chart hFborn_sm he_ma hyt, hfd_Fborn,
            he_Xchart y (Metric.closedBall_subset_closedBall (min_le_left _ _) (Metric.ball_subset_closedBall hy_R)),
            map_smul, smul_eq_mul]
        have hlie : X_born.lieDeriv F_born (e_box.symm y) =
            (1 - χ (e_box.symm y)) * X.lieDeriv F_born (e_box.symm y) +
            X_push.lieDeriv F_born (e_box.symm y) := by
          rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul]
        rw [hlie, hpush, hX_term]
        by_cases hy_in : y ∈ Metric.closedBall (0 : Euc5) (R / 2)
        · rw [hχ_one _ ⟨y, hy_in, rfl⟩, sub_self, zero_mul, zero_add, one_mul]
          have hbg := hV_grad y
          refine ⟨hbg.1, ?_⟩; rw [hbg.2, hcrit_ball y hy_R, not_or]
        · have hy_gt : R / 2 < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy_in
          have hev_p2 : localBirth23Fun ρ δ =ᶠ[𝓝 y] fun z => z 2 :=
            Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hy_gt) fun z hz =>
              localBirth23Fun_eq_proj2_of_norm_ge hρ_pos hδ_pos (by linarith [show R / 2 < ‖z‖ from hz])
          have hfd_e2 : fderiv ℝ (localBirth23Fun ρ δ) y = (EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ) := by
            rw [hev_p2.fderiv_eq]; exact (EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ).hasFDerivAt.fderiv
          have hV_e2 : V_adapt y = mkEuc5 0 0 1 0 0 := by
            rw [hV_out_R y hy_gt.le, birthGradVF_eq_e2_of_norm_ge hρ_pos hδ_pos (by linarith)]
          rw [hfd_e2, hV_e2]
          have heval : (EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ) (mkEuc5 0 0 1 0 0) = 1 := rfl
          rw [heval, mul_one, mul_one]
          have hχ_b := hχ_Icc (e_box.symm y)
          have hXp_y := he_Xpos y (Metric.closedBall_subset_closedBall (min_le_left _ _) (Metric.ball_subset_closedBall hy_R))
          have hpos_val : 0 < (1 - χ (e_box.symm y)) * X.lieDeriv F (e_box.symm y) + χ (e_box.symm y) := by
            by_cases hχ0 : χ (e_box.symm y) = 0
            · rw [hχ0]; linarith
            · have hχ_pos : 0 < χ (e_box.symm y) := lt_of_le_of_ne hχ_b.1 (Ne.symm hχ0)
              have h1 : 0 ≤ (1 - χ (e_box.symm y)) * X.lieDeriv F (e_box.symm y) :=
                mul_nonneg (by linarith [hχ_b.2]) hXp_y.le
              linarith
          have hnot_crit : ¬ IsCriticalPt 5 F_born (e_box.symm y) := by
            rw [hcrit_ball y hy_R, not_or]
            refine ⟨fun h => by rw [h] at hy_gt; have := Metric.mem_ball.mp hp2_ball; simp [dist_zero_right] at this; linarith,
                    fun h => by rw [h] at hy_gt; have := Metric.mem_ball.mp hp3_ball; simp [dist_zero_right] at this; linarith⟩
          exact ⟨hpos_val.le, iff_of_true hpos_val hnot_crit⟩
      · have hx_not_in : x ∉ K_in := fun hin => hxK (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith)) hin)
        have hev := hFborn_ev_out x hx_not_in
        have hlie_eq : X_born.lieDeriv F_born x = X.lieDeriv F x := by
          unfold SmoothVectorField.lieDeriv
          rw [hXborn_out x hxK, mfderivReal_congr_of_eventuallyEq hev]
        rw [hlie_eq, isCriticalPt_congr_of_eventuallyEq hev]
        exact ⟨hX_nn x, hX_pos x⟩
    exact ⟨fun x => (hpt x).1, fun x => (hpt x).2⟩
  -- Build the `W2SwarmBirthData5D` structure on `ι = Unit`:
  refine ⟨{
    e_box := fun _ => e_box
    R := fun _ => R
    ρ := fun _ => ρ
    δ := fun _ => δ
    r_bot := fun _ => r_bot
    r_top := fun _ => r_top
    K_box := fun _ => K_box
    F_born := F_born
    X_born := X_born
    φ₂ := fun _ => φ₂
    φ₃ := fun _ => φ₃
    r_m2 := fun _ => r_m2
    r_m3 := fun _ => r_m3
    hparams := fun _ => ⟨hR_pos, hρ_pos, hδ_pos, hrbot_pos, hrbot_lt, hrtop_pos, hrtop_lt,
      hrm2_pos, hrm3_pos, hbox_in⟩
    he_ma := fun _ => he_ma
    hcb_R := fun _ => hcb_R
    hW_R := fun _ => hW_R
    hK_eq := fun _ => rfl
    hK_cpt := fun _ => ⟨hKbox_cpt, hKbox_W⟩
    hF_sm := hFborn_sm
    hF_out := fun x hx => hFborn_out x (hx ())
    hX_out := fun x hx => hXborn_out x (hx ())
    hF_cb := fun _ => hFborn_cb
    hcrit_ball := fun _ => hcrit_ball
    hvals := fun _ => hvals
    hφ2_ma := fun _ => hφ2_ma
    hφ2_src := fun _ => ⟨hφ2_src, hφ2_0⟩
    hφ2_cb := fun _ => ⟨hφ2_tgt, hφ2_in⟩
    hφ2_F := fun _ z hz => by
      rw [hφ2_symm z hz]
      have hy_ball : φ2_euc.symm z ∈ Metric.ball (0 : Euc5) (R / 2) := hφ2e_in ⟨z, hz, rfl⟩
      rw [hFborn_cb _ (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hy_ball)),
        hFborn_cb _ (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hp2_ball)),
        hφ2e_q z hz]; ring
    hφ2_X := fun _ => hφ2_X
    hφ3_ma := fun _ => hφ3_ma
    hφ3_src := fun _ => ⟨hφ3_src, hφ3_0⟩
    hφ3_cb := fun _ => ⟨hφ3_tgt, hφ3_in⟩
    hφ3_F := fun _ z hz => by
      rw [hφ3_symm z hz]
      have hy_ball : φ3_euc.symm z ∈ Metric.ball (0 : Euc5) (R / 2) := hφ3e_in ⟨z, hz, rfl⟩
      rw [hFborn_cb _ (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hy_ball)),
        hFborn_cb _ (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hp3_ball)),
        hφ3e_q z hz]; ring
    hφ3_X := fun _ => hφ3_X
    hMorse := hMorse
    hX_nn := hXborn_grad.1
    hX_pos := hXborn_grad.2
    hcirc2_fwd := fun _ θ => by
      obtain ⟨γ_euc, hγ0, hγd, hγball, hγlim, hγhit⟩ := hcirc2_fwd θ
      have hγ_cont : ContinuousOn γ_euc (Set.Ici 0) := fun t ht => (hγd t ht).continuousAt.continuousWithinAt
      let γ : ℝ → M := fun t => e_box.symm (γ_euc t)
      have hγ_contM : ContinuousOn γ (Set.Ici 0) :=
        e_box.continuousOn_symm.comp hγ_cont fun t ht =>
          hcb_R (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) (hγball t ht)))
      refine ⟨γ, by simp [γ, hγ0], ?_, hγ_contM, fun t ht => ⟨γ_euc t, hγball t ht, rfl⟩, ?_, ?_⟩
      · refine ⟨hγ_contM.mono Set.Ioi_subset_Ici_self, fun t ht e he hmem => ?_⟩
        have hcb_t : γ_euc t ∈ Metric.closedBall (0 : Euc5) (R / 2) := Metric.ball_subset_closedBall (hγball t ht.le)
        have hyt := hcb_R (Metric.closedBall_subset_closedBall (by linarith) hcb_t)
        have hd_box : HasDerivAt (fun τ => e_box (γ τ)) (chartVec e_box X_born.toFun (e_box (γ t))) t := by
          have hev : (fun τ => e_box (γ τ)) =ᶠ[𝓝 t] γ_euc :=
            Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun τ hτ =>
              e_box.right_inv (hcb_R (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) (hγball τ hτ.le))))
          have hd := (hγd t ht.le).congr_of_eventuallyEq hev
          rwa [e_box.right_inv hyt, hXborn_in_chart _ hcb_t]
        exact X_born.hasDerivAt_chart_of_chart he_ma he
          (hγ_contM.continuousAt (Ici_mem_nhds ht)) (e_box.map_target hyt) hmem hd_box
      · have hp2_t : localBirth23_p2 δ ∈ e_box.target :=
          hcb_R (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hp2_ball))
        exact (e_box.continuousOn_symm.continuousAt (e_box.open_target.mem_nhds hp2_t)).tendsto.comp hγlim
      · intro η hη
        obtain ⟨T, hT, hhit⟩ := hγhit η hη
        have hz_cb : mkEuc5 (Real.sqrt η * Real.cos θ) (Real.sqrt η * Real.sin θ) 0 0 0 ∈
            Metric.closedBall (0 : Euc5) r_m2 := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hsq : ‖mkEuc5 (Real.sqrt η * Real.cos θ) (Real.sqrt η * Real.sin θ) 0 0 0‖ ^ 2 = η := by
            rw [norm_sq_euc5]; simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four, ne_eq,
              OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
            exact sq_sqrt_mul_cos_add_sin hη.1.le θ
          exact le_of_sq_le_sq (norm_nonneg _) hrm2_pos.le (by rw [hsq]; linarith [hη.2, sq_nonneg r_m2])
        refine ⟨T, hT, ?_⟩
        change e_box.symm (γ_euc T) = _
        rw [hhit, hφ2_symm _ hz_cb]
    hcirc2_conv := fun _ α hα_curv hα_cont hα_in hα_0 hα_lim => by
      let α_euc : ℝ → Euc5 := fun t => e_box (α t)
      have hα_cb : ∀ t : ℝ, 0 ≤ t → α_euc t ∈ Metric.closedBall (0 : Euc5) (R / 2) ∧
          e_box.symm (α_euc t) = α t ∧ α t ∈ e_box.source := fun t ht => by
        rcases hα_in t ht with ⟨y, hy, hyEq⟩
        have hyt := hcb_R (Metric.closedBall_subset_closedBall (by linarith) hy)
        have hxs := e_box.map_target hyt
        have hay : α_euc t = y := by dsimp [α_euc]; rw [← hyEq, e_box.right_inv hyt]
        exact ⟨hay ▸ hy, by rw [hay, hyEq], hyEq ▸ hxs⟩
      have hα_euc_d_pos : ∀ t : ℝ, 0 < t → HasDerivAt α_euc (V_adapt (α_euc t)) t := fun t ht => by
        have hinfo := hα_cb t ht.le
        have h1 := hα_curv.2 t ht e_box he_ma hinfo.2.2
        rwa [hXborn_in_chart _ hinfo.1] at h1
      -- Extend `HasDerivAt` at `t = 0` from continuity on `[0, ∞)` and continuous derivative `V_adapt ∘ α_euc`!
      have hα_euc_cont : ContinuousOn α_euc (Set.Ici 0) :=
        e_box.continuousOn.comp hα_cont fun t ht => (hα_cb t ht).2.2
      let α_ext : ℝ → Euc5 := fun t => if 0 ≤ t then α_euc t else α_euc 0 + t • V_adapt (α_euc 0)
      have hα_ext_d : ∀ t : ℝ, 0 ≤ t → HasDerivAt α_ext (V_adapt (α_ext t)) t := by
        intro t ht
        rcases eq_or_lt_of_le ht with rfl | hpos
        · -- At `t = 0`, combine `Iic 0` and `Ici 0` derivatives!
          have hd_left : HasDerivWithinAt α_ext (V_adapt (α_euc 0)) (Set.Iic 0) 0 := by
            have hlin : HasDerivWithinAt (fun s : ℝ => α_euc 0 + s • V_adapt (α_euc 0))
                (V_adapt (α_euc 0)) (Set.Iic 0) 0 := by
              have h := ((hasDerivAt_id' (0 : ℝ)).smul_const (V_adapt (α_euc 0))).const_add (α_euc 0)
              simpa using h.hasDerivWithinAt
            refine hlin.congr (fun s hs => ?_) (by simp [α_ext])
            rcases eq_or_lt_of_le (show s ≤ 0 from hs) with rfl | hneg
            · simp [α_ext]
            · simp [α_ext, not_le.mpr hneg]
          have hd_right_coord : ∀ i : Fin 5,
              HasDerivWithinAt (fun s => α_ext s i) (V_adapt (α_euc 0) i) (Set.Ici 0) 0 := fun i => by
            rw [hasDerivWithinAt_iff_tendsto_slope]
            have hcont_V : ContinuousWithinAt (fun s => V_adapt (α_euc s) i) (Set.Ici 0) 0 :=
              ((EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous.comp hV_cd.continuous).continuousAt.comp_continuousWithinAt
                (hα_euc_cont 0 (Set.mem_Ici.mpr le_rfl))
            rw [Metric.tendsto_nhds]
            intro ε hε
            obtain ⟨δ_c, hδc_pos, hδc⟩ := Metric.continuousWithinAt_iff.mp hcont_V ε hε
            filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδc_pos),
              self_mem_nhdsWithin] with s hs_ball hs_mem
            have hs_pos : 0 < s := lt_of_le_of_ne hs_mem.1 (Ne.symm hs_mem.2)
            have hs_lt : s < δ_c := by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hs_pos] using hs_ball
            have hmvt := exists_hasDerivAt_eq_slope (fun u => α_euc u i) (fun u => V_adapt (α_euc u) i) hs_pos
              ((EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous.comp_continuousOn
                (hα_euc_cont.mono (by exact fun u hu => hu.1)))
              (fun u hu => (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u
                (hα_euc_d_pos u hu.1))
            rcases hmvt with ⟨ξ, hξ, hslope⟩
            have hξ_dist : dist ξ 0 < δ_c := by
              rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]; exact lt_trans hξ.2 hs_lt
            have hV_close := hδc hξ.1.le hξ_dist
            have hslope_eq : slope (fun u => α_ext u i) 0 s = V_adapt (α_euc ξ) i := by
              rw [slope_def_field, show α_ext s i = α_euc s i by simp [α_ext, hs_pos.le],
                show α_ext 0 i = α_euc 0 i by simp [α_ext], sub_zero]
              simpa [sub_zero] using hslope.symm
            rw [hslope_eq]; exact hV_close
          have hd_right : HasDerivWithinAt α_ext (V_adapt (α_euc 0)) (Set.Ici 0) 0 := by
            let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
              (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
            have hpi : HasDerivWithinAt (fun s => fun i : Fin 5 => α_ext s i)
                (fun i : Fin 5 => V_adapt (α_euc 0) i) (Set.Ici 0) 0 :=
              hasDerivWithinAt_pi.mpr hd_right_coord
            have hcomp := toEuc.hasFDerivAt.comp_hasDerivWithinAt 0 hpi
            exact hcomp
          have hunion : HasDerivWithinAt α_ext (V_adapt (α_euc 0)) (Set.Iic 0 ∪ Set.Ici 0) 0 :=
            hd_left.union hd_right
          rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
          simpa [α_ext] using hunion
        · have hev : α_ext =ᶠ[𝓝 t] α_euc :=
            Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hpos) fun s (hs : 0 < s) => by simp [α_ext, hs.le]
          have hd := (hα_euc_d_pos t hpos).congr_of_eventuallyEq hev
          simpa [α_ext, hpos.le] using hd
      have hα_ext_0 : localBirth23Fun ρ δ (α_ext 0) = -(ρ ^ 2 + 7 * δ) := by
        have hinfo := hα_cb 0 le_rfl
        have hF0 := hFborn_cb (α_euc 0) (Metric.closedBall_subset_closedBall (by linarith) hinfo.1)
        rw [hinfo.2.1, hα_0] at hF0
        simpa [α_ext] using (by linarith : localBirth23Fun ρ δ (α_euc 0) = -(ρ ^ 2 + 7 * δ))
      have hα_ext_lim : Tendsto α_ext atTop (𝓝 (localBirth23_p2 δ)) := by
        have hp2_t : localBirth23_p2 δ ∈ e_box.target :=
          hcb_R (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hp2_ball))
        have h1 : Tendsto α_euc atTop (𝓝 (localBirth23_p2 δ)) := by
          have h2 := (e_box.continuousAt (e_box.map_target hp2_t)).tendsto.comp hα_lim
          rwa [e_box.right_inv hp2_t] at h2
        exact h1.congr' (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun s hs => by simp [α_ext, hs])
      simpa [α_ext, α_euc] using hcirc2_conv α_ext hα_ext_d hα_ext_0 hα_ext_lim
    hcirc3_top := fun _ θ η hη => by
      obtain ⟨γ_euc, T, hT_pos, hγ0, hγT, hγ_all⟩ := hcirc3_top θ η hη
      have hγ_cont : ContinuousOn γ_euc (Set.Icc 0 T) := fun t ht =>
        (hγ_all t ht).1.continuousAt.continuousWithinAt
      let γ : ℝ → M := fun t => e_box.symm (γ_euc t)
      have hγ_contM : ContinuousOn γ (Set.Icc 0 T) :=
        e_box.continuousOn_symm.comp hγ_cont fun t ht =>
          hcb_R (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) (hγ_all t ht).2.1))
      have hz_cb : mkEuc5 0 0 0 (Real.sqrt η * Real.cos θ) (Real.sqrt η * Real.sin θ) ∈
          Metric.closedBall (0 : Euc5) r_m3 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖mkEuc5 0 0 0 (Real.sqrt η * Real.cos θ) (Real.sqrt η * Real.sin θ)‖ ^ 2 = η := by
          rw [norm_sq_euc5]; simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
          exact sq_sqrt_mul_cos_add_sin hη.1.le θ
        exact le_of_sq_le_sq (norm_nonneg _) hrm3_pos.le (by rw [hsq]; linarith [hη.2, sq_nonneg r_m3])
      refine ⟨γ, T, hT_pos, ?_, ?_, ?_, hγ_contM, fun t ht => ?_⟩
      · change e_box.symm (γ_euc 0) = _
        rw [hγ0, hφ3_symm _ hz_cb]
      · change e_box.symm (γ_euc T) = _; rw [hγT]
      · refine ⟨hγ_contM.mono Set.Ioo_subset_Icc_self, fun t ht e he hmem => ?_⟩
        have ht_cc : t ∈ Set.Icc (0 : ℝ) T := Set.Ioo_subset_Icc_self ht
        have hcb_t : γ_euc t ∈ Metric.closedBall (0 : Euc5) (R / 2) :=
          Metric.ball_subset_closedBall (hγ_all t ht_cc).2.1
        have hyt := hcb_R (Metric.closedBall_subset_closedBall (by linarith) hcb_t)
        have hd_box : HasDerivAt (fun τ => e_box (γ τ)) (chartVec e_box X_born.toFun (e_box (γ t))) t := by
          have hev : (fun τ => e_box (γ τ)) =ᶠ[𝓝 t] γ_euc :=
            Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun τ hτ =>
              e_box.right_inv (hcb_R (Metric.ball_subset_closedBall
                (Metric.ball_subset_ball (by linarith) (hγ_all τ (Set.Ioo_subset_Icc_self hτ)).2.1)))
          have hd := (hγ_all t ht_cc).1.congr_of_eventuallyEq hev
          rwa [e_box.right_inv hyt, hXborn_in_chart _ hcb_t]
        exact X_born.hasDerivAt_chart_of_chart he_ma he
          (hγ_contM.continuousAt (Icc_mem_nhds ht.1 ht.2)) (e_box.map_target hyt) hmem hd_box
      · have hall := hγ_all t ht
        refine ⟨⟨γ_euc t, hall.2.1, rfl⟩, ?_⟩
        rw [hXborn_grad.2]
        have hy_R : γ_euc t ∈ Metric.ball (0 : Euc5) R := Metric.ball_subset_ball (by linarith) hall.2.1
        rw [hcrit_ball _ hy_R, not_or]
        exact ⟨hall.2.2.1, hall.2.2.2⟩
  }⟩

set_option maxHeartbeats 1000000 in
/-- **Simultaneous Locally Finite `morseGrad2`-Adapted `(2, 3)` Birth (`w2_swarm_simultaneous_adapted_23_birth_5d`)**:
Executes `exists_local_adapted_23_birth_5d` simultaneously across ANY locally finite
pairwise-disjoint family of regular open neighborhoods `W i ∋ p₀ i` (`i : ι`), returning a
bundled `W2SwarmBirthData5D`! -/
theorem w2_swarm_simultaneous_adapted_23_birth_5d
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M}
    (hX_nn : ∀ x : M, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x : M, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    (p₀ : ι → M) (hXp : ∀ i, 0 < X.lieDeriv F (p₀ i))
    (W : ι → Set M) (hW_open : ∀ i, IsOpen (W i)) (hp₀_W : ∀ i, p₀ i ∈ W i)
    (hW_pw : Pairwise (Disjoint on W))
    (hW_lf : LocallyFinite W)
    (η_h : ι → ℝ) (hη_pos : ∀ i, 0 < η_h i) :
    Nonempty (W2SwarmBirthData5D F X p₀ W η_h) := by
  classical
  have hloc : ∀ i : ι, W2SwarmBirthData5D F X (fun _ : Unit => p₀ i) (fun _ : Unit => W i) (fun _ : Unit => η_h i) :=
    fun i => Classical.choice (exists_local_adapted_23_birth_5d hF hX_nn hX_pos (hXp i) (hW_open i) (hp₀_W i) (hη_pos i))
  let e_box : ι → OpenPartialHomeomorph M Euc5 := fun i => (hloc i).e_box ()
  let R : ι → ℝ := fun i => (hloc i).R ()
  let ρ : ι → ℝ := fun i => (hloc i).ρ ()
  let δ : ι → ℝ := fun i => (hloc i).δ ()
  let r_bot : ι → ℝ := fun i => (hloc i).r_bot ()
  let r_top : ι → ℝ := fun i => (hloc i).r_top ()
  let K_box : ι → Set M := fun i => (hloc i).K_box ()
  let Fi : ι → M → ℝ := fun i => (hloc i).F_born
  let Xi : ι → SmoothVectorField 5 M := fun i => (hloc i).X_born
  let φ₂ : ι → OpenPartialHomeomorph M Euc5 := fun i => (hloc i).φ₂ ()
  let φ₃ : ι → OpenPartialHomeomorph M Euc5 := fun i => (hloc i).φ₃ ()
  let r_m2 : ι → ℝ := fun i => (hloc i).r_m2 ()
  let r_m3 : ι → ℝ := fun i => (hloc i).r_m3 ()
  have hK_W : ∀ i, K_box i ⊆ W i := fun i => ((hloc i).hK_cpt ()).2
  have hK_lf : LocallyFinite K_box := hW_lf.subset hK_W
  have hK_closed : IsClosed (⋃ i, K_box i) := hK_lf.isClosed_iUnion fun i => ((hloc i).hK_cpt ()).1.isClosed
  let F_born : M → ℝ := fun x => if hx : ∃ i, x ∈ W i then Fi hx.choose x else F x
  let X_raw : ∀ x : M, TangentSpace (𝓘(ℝ, Euc5)) x := fun x =>
    if hx : ∃ i, x ∈ W i then (Xi hx.choose).toFun x else X.toFun x
  have hF_W : ∀ i, ∀ x ∈ W i, F_born x = Fi i x := fun i x hx => by
    have hex : ∃ j, x ∈ W j := ⟨i, hx⟩
    dsimp only [F_born]; simp only [hex, ↓reduceDIte]
    have heq : hex.choose = i := by by_contra hne; exact Set.disjoint_left.mp (hW_pw hne) hex.choose_spec hx
    subst heq; rfl
  have hX_W : ∀ i, ∀ x ∈ W i, X_raw x = (Xi i).toFun x := fun i x hx => by
    have hex : ∃ j, x ∈ W j := ⟨i, hx⟩
    dsimp only [X_raw]; simp only [hex, ↓reduceDIte]
    have heq : hex.choose = i := by by_contra hne; exact Set.disjoint_left.mp (hW_pw hne) hex.choose_spec hx
    subst heq; rfl
  have hF_out : ∀ x, (∀ i, x ∉ K_box i) → F_born x = F x := fun x hx => by
    by_cases hex : ∃ i, x ∈ W i
    · rcases hex with ⟨i, hxW⟩; rw [hF_W i x hxW]; exact (hloc i).hF_out x (fun _ => hx i)
    · dsimp only [F_born]; simp only [hex, ↓reduceDIte]
  have hX_out : ∀ x, (∀ i, x ∉ K_box i) → X_raw x = X.toFun x := fun x hx => by
    by_cases hex : ∃ i, x ∈ W i
    · rcases hex with ⟨i, hxW⟩; rw [hX_W i x hxW]; exact (hloc i).hX_out x (fun _ => hx i)
    · dsimp only [X_raw]; simp only [hex, ↓reduceDIte]
  have hF_ev_W : ∀ i, ∀ x ∈ W i, F_born =ᶠ[𝓝 x] Fi i := fun i x hxW =>
    Filter.eventually_of_mem ((hW_open i).mem_nhds hxW) fun z hz => hF_W i z hz
  have hF_ev_out : ∀ x, (∀ i, x ∉ K_box i) → F_born =ᶠ[𝓝 x] F := fun x hx =>
    Filter.eventually_of_mem (hK_closed.isOpen_compl.mem_nhds (by simp [hx])) fun z hz =>
      hF_out z (by simpa using hz)
  have hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_born := by
    intro x
    by_cases hex : ∃ i, x ∈ W i
    · rcases hex with ⟨i, hxW⟩
      exact ((hloc i).hF_sm x).congr_of_eventuallyEq (hF_ev_W i x hxW)
    · have hxK : ∀ i, x ∉ K_box i := fun i hi => hex ⟨i, hK_W i hi⟩
      exact (hF x).congr_of_eventuallyEq (hF_ev_out x hxK)
  have hX_chart : ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M,
      ContDiffOn ℝ ∞ (chartVec e X_raw) e.target := by
    intro e he y hy
    refine ContDiffAt.contDiffWithinAt ?_
    let x := e.symm y
    by_cases hex : ∃ i, x ∈ W i
    · rcases hex with ⟨i, hxW⟩
      have hopen : IsOpen (e.target ∩ e.symm ⁻¹' W i) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target (hW_open i)
      refine (((Xi i).smooth_chartVec e he).contDiffAt (e.open_target.mem_nhds hy)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨hy, hxW⟩] with z hz
      dsimp only [chartVec]; rw [hX_W i (e.symm z) hz.2]
    · have hxK : ∀ i, x ∉ K_box i := fun i hi => hex ⟨i, hK_W i hi⟩
      have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (⋃ i, K_box i)ᶜ) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target hK_closed.isOpen_compl
      refine ((X.smooth_chartVec e he).contDiffAt (e.open_target.mem_nhds hy)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨hy, by simpa using hxK⟩] with z hz
      dsimp only [chartVec]; rw [hX_out (e.symm z) (by simpa using hz.2)]
  let X_born : SmoothVectorField 5 M := ⟨X_raw, hX_chart⟩
  have hhalf_W : ∀ i, (e_box i).symm '' Metric.closedBall (0 : Euc5) (R i / 2) ⊆ W i := fun i =>
    (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith [((hloc i).hparams ()).1]))).trans ((hloc i).hW_R ())
  have hp2_cb : ∀ i, localBirth23_p2 (δ i) ∈ Metric.closedBall (0 : Euc5) (R i) := fun i => by
    have hp := (hloc i).hparams ()
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖localBirth23_p2 (δ i)‖ ^ 2 = (3 * δ i / 4) ^ 2 := by rw [norm_sq_euc5]; simp [localBirth23_p2]
    nlinarith [norm_nonneg (localBirth23_p2 (δ i)), sq_nonneg (ρ i)]
  have hp3_cb : ∀ i, localBirth23_p3 (δ i) ∈ Metric.closedBall (0 : Euc5) (R i) := fun i => by
    have hp := (hloc i).hparams ()
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖localBirth23_p3 (δ i)‖ ^ 2 = (3 * δ i / 4) ^ 2 := by rw [norm_sq_euc5]; simp [localBirth23_p3]
    nlinarith [norm_nonneg (localBirth23_p3 (δ i)), sq_nonneg (ρ i)]
  have hlie_W : ∀ i, ∀ x ∈ W i, X_born.lieDeriv F_born x = (Xi i).lieDeriv (Fi i) x := fun i x hxW => by
    unfold SmoothVectorField.lieDeriv
    change mfderivReal 5 F_born x (X_raw x) = mfderivReal 5 (Fi i) x ((Xi i).toFun x)
    rw [hX_W i x hxW, mfderivReal_congr_of_eventuallyEq (hF_ev_W i x hxW)]
  refine ⟨{
    e_box := e_box
    R := R
    ρ := ρ
    δ := δ
    r_bot := r_bot
    r_top := r_top
    K_box := K_box
    F_born := F_born
    X_born := X_born
    φ₂ := φ₂
    φ₃ := φ₃
    r_m2 := r_m2
    r_m3 := r_m3
    hparams := fun i => (hloc i).hparams ()
    he_ma := fun i => (hloc i).he_ma ()
    hcb_R := fun i => (hloc i).hcb_R ()
    hW_R := fun i => (hloc i).hW_R ()
    hK_eq := fun i => (hloc i).hK_eq ()
    hK_cpt := fun i => (hloc i).hK_cpt ()
    hF_sm := hF_sm
    hF_out := hF_out
    hX_out := hX_out
    hF_cb := fun i y hy => by rw [hF_W i _ ((hloc i).hW_R () ⟨y, hy, rfl⟩)]; exact (hloc i).hF_cb () y hy
    hcrit_ball := fun i y hy => by
      rw [isCriticalPt_congr_of_eventuallyEq (hF_ev_W i _ ((hloc i).hW_R () ⟨y, Metric.ball_subset_closedBall hy, rfl⟩))]
      exact (hloc i).hcrit_ball () y hy
    hvals := fun i => by
      rw [hF_W i _ ((hloc i).hW_R () ⟨_, hp2_cb i, rfl⟩), hF_W i _ ((hloc i).hW_R () ⟨_, hp3_cb i, rfl⟩)]
      exact (hloc i).hvals ()
    hφ2_ma := fun i => (hloc i).hφ2_ma ()
    hφ2_src := fun i => (hloc i).hφ2_src ()
    hφ2_cb := fun i => (hloc i).hφ2_cb ()
    hφ2_F := fun i z hz => by
      have hzW : (φ₂ i).symm z ∈ W i :=
        hhalf_W i (Set.image_mono Metric.ball_subset_closedBall (((hloc i).hφ2_cb ()).2 ⟨z, hz, rfl⟩))
      rw [hF_W i _ hzW, hF_W i _ ((hloc i).hW_R () ⟨_, hp2_cb i, rfl⟩)]
      exact (hloc i).hφ2_F () z hz
    hφ2_X := fun i z hz => by
      have hzW : (φ₂ i).symm z ∈ W i :=
        hhalf_W i (Set.image_mono Metric.ball_subset_closedBall (((hloc i).hφ2_cb ()).2 ⟨z, hz, rfl⟩))
      change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (φ₂ i) ((φ₂ i).symm z) (X_raw ((φ₂ i).symm z)) = _
      rw [hX_W i _ hzW]; exact (hloc i).hφ2_X () z hz
    hφ3_ma := fun i => (hloc i).hφ3_ma ()
    hφ3_src := fun i => (hloc i).hφ3_src ()
    hφ3_cb := fun i => (hloc i).hφ3_cb ()
    hφ3_F := fun i z hz => by
      have hzW : (φ₃ i).symm z ∈ W i :=
        hhalf_W i (Set.image_mono Metric.ball_subset_closedBall (((hloc i).hφ3_cb ()).2 ⟨z, hz, rfl⟩))
      rw [hF_W i _ hzW, hF_W i _ ((hloc i).hW_R () ⟨_, hp3_cb i, rfl⟩)]
      exact (hloc i).hφ3_F () z hz
    hφ3_X := fun i z hz => by
      have hzW : (φ₃ i).symm z ∈ W i :=
        hhalf_W i (Set.image_mono Metric.ball_subset_closedBall (((hloc i).hφ3_cb ()).2 ⟨z, hz, rfl⟩))
      change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (φ₃ i) ((φ₃ i).symm z) (X_raw ((φ₃ i).symm z)) = _
      rw [hX_W i _ hzW]; exact (hloc i).hφ3_X () z hz
    hMorse := fun hFM x _ hxCrit => by
      by_cases hex : ∃ i, x ∈ W i
      · rcases hex with ⟨i, hxW⟩
        have hev := hF_ev_W i x hxW
        exact (isNondegenerateCrit_congr_of_eventuallyEq hev).mpr
          ((hloc i).hMorse hFM x (Set.mem_univ x) ((isCriticalPt_congr_of_eventuallyEq hev).mp hxCrit))
      · have hxK : ∀ i, x ∉ K_box i := fun i hi => hex ⟨i, hK_W i hi⟩
        have hev := hF_ev_out x hxK
        exact (isNondegenerateCrit_congr_of_eventuallyEq hev).mpr
          (hFM x (Set.mem_univ x) ((isCriticalPt_congr_of_eventuallyEq hev).mp hxCrit))
    hX_nn := fun x => by
      by_cases hex : ∃ i, x ∈ W i
      · rcases hex with ⟨i, hxW⟩; rw [hlie_W i x hxW]; exact (hloc i).hX_nn x
      · have hxK : ∀ i, x ∉ K_box i := fun i hi => hex ⟨i, hK_W i hi⟩
        unfold SmoothVectorField.lieDeriv
        change 0 ≤ mfderivReal 5 F_born x (X_raw x)
        rw [hX_out x hxK, mfderivReal_congr_of_eventuallyEq (hF_ev_out x hxK)]; exact hX_nn x
    hX_pos := fun x => by
      by_cases hex : ∃ i, x ∈ W i
      · rcases hex with ⟨i, hxW⟩
        rw [hlie_W i x hxW, isCriticalPt_congr_of_eventuallyEq (hF_ev_W i x hxW)]; exact (hloc i).hX_pos x
      · have hxK : ∀ i, x ∉ K_box i := fun i hi => hex ⟨i, hK_W i hi⟩
        have hev := hF_ev_out x hxK
        unfold SmoothVectorField.lieDeriv
        change 0 < mfderivReal 5 F_born x (X_raw x) ↔ _
        rw [hX_out x hxK, mfderivReal_congr_of_eventuallyEq hev, isCriticalPt_congr_of_eventuallyEq hev]
        exact hX_pos x
    hcirc2_fwd := fun i θ => by
      obtain ⟨γ, hγ0, hγcurv, hγcont, hγin, hγlim, hγhit⟩ := (hloc i).hcirc2_fwd () θ
      refine ⟨γ, hγ0, ⟨hγcurv.1, fun t ht e he hmem => ?_⟩, hγcont, hγin, hγlim, hγhit⟩
      have hγW : γ t ∈ W i := hhalf_W i (Set.image_mono Metric.ball_subset_closedBall (hγin t ht.le))
      have hderiv := hγcurv.2 t ht e he hmem
      have hcv : chartVec e X_born.toFun (e (γ t)) = chartVec e (Xi i).toFun (e (γ t)) := by
        dsimp only [chartVec]; rw [e.left_inv hmem]
        exact congrArg (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (γ t)) (hX_W i (γ t) hγW)
      rwa [hcv]
    hcirc2_conv := fun i α hαcurv hαcont hαin hα0 hαlim => by
      have hαcurv_i : (Xi i).IsIntegralCurve α (Set.Ioi 0) :=
        ⟨hαcurv.1, fun t ht e he hmem => by
          have hαW : α t ∈ W i := hhalf_W i (hαin t ht.le)
          have hderiv := hαcurv.2 t ht e he hmem
          have hcv : chartVec e (Xi i).toFun (e (α t)) = chartVec e X_born.toFun (e (α t)) := by
            dsimp only [chartVec]; rw [e.left_inv hmem]
            exact congrArg (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (α t)) (hX_W i (α t) hαW).symm
          rwa [hcv]⟩
      have hα0_i : Fi i (α 0) = F (p₀ i) - (ρ i ^ 2 + 7 * δ i) := by
        rw [← hF_W i (α 0) (hhalf_W i (hαin 0 le_rfl))]; exact hα0
      exact (hloc i).hcirc2_conv () α hαcurv_i hαcont hαin hα0_i hαlim
    hcirc3_top := fun i θ η hη => by
      obtain ⟨γ, T, hT, hγ0, hγT, hγcurv, hγcont, hγin⟩ := (hloc i).hcirc3_top () θ η hη
      refine ⟨γ, T, hT, hγ0, hγT, ⟨hγcurv.1, fun t ht e he hmem => ?_⟩, hγcont, fun t ht => ?_⟩
      · have hγW : γ t ∈ W i :=
          hhalf_W i (Set.image_mono Metric.ball_subset_closedBall (hγin t (Set.Ioo_subset_Icc_self ht)).1)
        have hderiv := hγcurv.2 t ht e he hmem
        have hcv : chartVec e X_born.toFun (e (γ t)) = chartVec e (Xi i).toFun (e (γ t)) := by
          dsimp only [chartVec]; rw [e.left_inv hmem]
          exact congrArg (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (γ t)) (hX_W i (γ t) hγW)
        rwa [hcv]
      · have hin := hγin t ht
        have hγW : γ t ∈ W i := hhalf_W i (Set.image_mono Metric.ball_subset_closedBall hin.1)
        exact ⟨hin.1, by rw [hlie_W i _ hγW]; exact hin.2⟩
  }⟩

/-- **Reversing a `morseGrad2 3` Chart to a `morseGrad2 2` Chart**:
Composing `φ₃` (adapted to `(F_rev, X_rev)` with `morseQuad 3 5` and `morseGrad2 3`) with the
orthogonal coordinate cyclic shift `(z₀, z₁, z₂, z₃, z₄) ↦ (z₃, z₄, z₀, z₁, z₂)` produces a
maximal-atlas `morseGrad2 2` chart `φ₂` for `(c₀ - F_rev, -X_rev)` preserving `closedBall 0 r`
and mapping `(√η cos θ, √η sin θ, 0, 0, 0)` directly to `φ₃.symm (0, 0, 0, √η cos θ, √η sin θ)`! -/
theorem w2_swarm_reverse_morseGrad2_3_to_2_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F_rev : M → ℝ} {X_rev : SmoothVectorField 5 M} {c₀ : ℝ}
    {q : M} {r : ℝ} (hr : 0 < r)
    {φ₃ : OpenPartialHomeomorph M Euc5}
    (hφ3_ma : φ₃ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hq_src : q ∈ φ₃.source) (hq_0 : φ₃ q = 0)
    (hcb : Metric.closedBall (0 : Euc5) r ⊆ φ₃.target)
    (hφ3_F : ∀ z ∈ Metric.closedBall (0 : Euc5) r, F_rev (φ₃.symm z) = F_rev q + morseQuad 3 5 z)
    (hφ3_X : ∀ z ∈ Metric.closedBall (0 : Euc5) r, chartVec φ₃ X_rev.toFun z = morseGrad2 3 z) :
    ∃ φ₂ : OpenPartialHomeomorph M Euc5,
      φ₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧
      q ∈ φ₂.source ∧ φ₂ q = 0 ∧
      Metric.closedBall (0 : Euc5) r ⊆ φ₂.target ∧
      φ₂.symm '' Metric.closedBall (0 : Euc5) r = φ₃.symm '' Metric.closedBall (0 : Euc5) r ∧
      (∀ z ∈ Metric.closedBall (0 : Euc5) r,
        (c₀ - F_rev (φ₂.symm z)) = (c₀ - F_rev q) + morseQuad 2 5 z) ∧
      (∀ z ∈ Metric.closedBall (0 : Euc5) r,
        chartVec φ₂ (SmoothVectorField.neg X_rev).toFun z = morseGrad2 2 z) ∧
      (∀ a b : ℝ, φ₂.symm (mkEuc5 a b 0 0 0) = φ₃.symm (mkEuc5 0 0 0 a b)) := by
  let P_fwd : Euc5 →ₗ[ℝ] Euc5 :=
    { toFun := fun z => mkEuc5 (z 3) (z 4) (z 0) (z 1) (z 2)
      map_add' := fun u v => by apply euc5_ext <;> simp
      map_smul' := fun s v => by apply euc5_ext <;> simp }
  let P_inv : Euc5 →ₗ[ℝ] Euc5 :=
    { toFun := fun z => mkEuc5 (z 2) (z 3) (z 4) (z 0) (z 1)
      map_add' := fun u v => by apply euc5_ext <;> simp
      map_smul' := fun s v => by apply euc5_ext <;> simp }
  let P : Euc5 ≃L[ℝ] Euc5 :=
    (LinearEquiv.ofLinearMap P_fwd P_inv
      (by ext z i; fin_cases i <;> simp [P_fwd, P_inv])
      (by ext z i; fin_cases i <;> simp [P_fwd, P_inv])).toContinuousLinearEquiv
  have hP_norm : ∀ z : Euc5, ‖P z‖ = ‖z‖ := fun z => by
    have hsq : ‖P z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [norm_sq_euc5, norm_sq_euc5]; change z 3 ^ 2 + z 4 ^ 2 + z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = _; ring
    nlinarith [norm_nonneg (P z), norm_nonneg z]
  have hPs_norm : ∀ z : Euc5, ‖P.symm z‖ = ‖z‖ := fun z => by
    rw [← hP_norm (P.symm z), P.apply_symm_apply]
  let φ₂ := φ₃.trans P.toHomeomorph.toOpenPartialHomeomorph
  obtain ⟨hφ2_ma, hφ2_src_eq, hφ2_tgt_eq, _, hφ2_symm_eq, hφ2_cv⟩ :=
    compose_chart_cle_5d φ₃ hφ3_ma P
  have hcb2 : Metric.closedBall (0 : Euc5) r ⊆ φ₂.target := fun z hz => by
    rw [hφ2_tgt_eq]
    exact ⟨P.symm z, hcb (by simpa [Metric.mem_closedBall, dist_zero_right, hPs_norm] using hz), P.apply_symm_apply z⟩
  refine ⟨φ₂, hφ2_ma, by rw [hφ2_src_eq]; exact hq_src,
    by change P (φ₃ q) = 0; rw [hq_0, map_zero], hcb2, ?_, ?_, ?_, ?_⟩
  · ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hφ2_symm_eq z]
      exact ⟨P.symm z, by simpa [Metric.mem_closedBall, dist_zero_right, hPs_norm] using hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨P w, by simpa [Metric.mem_closedBall, dist_zero_right, hP_norm] using hw, ?_⟩
      rw [hφ2_symm_eq (P w), P.symm_apply_apply]
  · intro z hz
    rw [hφ2_symm_eq z]
    have hPz : P.symm z ∈ Metric.closedBall (0 : Euc5) r := by
      simpa [Metric.mem_closedBall, dist_zero_right, hPs_norm] using hz
    rw [hφ3_F (P.symm z) hPz]
    have hmq : morseQuad 3 5 (P.symm z) = -morseQuad 2 5 z := by
      rw [morseQuad_3_5, morseQuad_2_5]
      change -(z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2) + (z 0 ^ 2 + z 1 ^ 2) = _
      ring
    linarith
  · intro z hz
    have hPz : P.symm z ∈ Metric.closedBall (0 : Euc5) r := by
      simpa [Metric.mem_closedBall, dist_zero_right, hPs_norm] using hz
    have hzt : z ∈ φ₂.target := hcb2 hz
    rw [hφ2_cv (SmoothVectorField.neg X_rev) z hzt]
    have hneg_cv : chartVec φ₃ (SmoothVectorField.neg X_rev).toFun (P.symm z) =
        -(chartVec φ₃ X_rev.toFun (P.symm z)) := by
      unfold SmoothVectorField.neg chartVec
      change tangentSpaceCastModel 𝓘(ℝ, Euc 5) _
          ((mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) φ₃ (φ₃.symm (P.symm z))) ((-1 : ℝ) • X_rev.toFun (φ₃.symm (P.symm z)))) = _
      rw [map_smul, map_smul, neg_one_smul]
    rw [hneg_cv, hφ3_X (P.symm z) hPz, map_neg]
    have hP_app : ∀ w : Euc5, P w = mkEuc5 (w 3) (w 4) (w 0) (w 1) (w 2) := fun _ => rfl
    have hPs_app : ∀ w : Euc5, P.symm w = mkEuc5 (w 2) (w 3) (w 4) (w 0) (w 1) := fun _ => rfl
    rw [hP_app, hPs_app]
    apply euc5_ext <;>
      (simp only [PiLp.neg_apply, morseGrad2, morseGradVec,
        mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]; norm_num)
  · intro a b
    rw [hφ2_symm_eq]
    congr 1

end Part2ManifoldAdaptedBirth

#print axioms w2_swarm_birth23_morseGrad2_euc
#print axioms w2_swarm_simultaneous_adapted_23_birth_5d
#print axioms w2_swarm_reverse_morseGrad2_3_to_2_5d

end Poincare4DModern.Outer

