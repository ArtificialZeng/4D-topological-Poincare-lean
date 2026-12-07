import Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_ExteriorCaps4D

/-!
# Direct-Seal Uniform Exterior Shell Seam-Shift Blend (`OAI_SwarmSep_DirectSeal_SeamBlend4D`)

Provides the self-contained 4D exterior shell seam-blend theorem
`exists_exterior_shell_seam_blend_4d`: given any `C^∞` transition map `Ψ : Euc4 → Euc4` equal to
the identity on the seam solid torus `S_seam = {‖u‖ = 1 ∧ ‖v‖ ≤ 1}` with strictly positive radial
derivative along `S_seam`, blends `Ψ(shellRadScale Λ u, v)` into `(u, v)` on the entire 4D
exterior shell `{1 - δ/4 < ‖u‖ < 1 + 5*δ/4 ∧ 1 + ε/2 < ‖v‖ < 1 + 3*ε/2}` (uniformly over ALL
normal directions `v / ‖v‖ ∈ S¹`), proving smoothness, bijective `fderiv`, global injectivity on
`K_sh`, exact collar agreements, and strict exterior clearance.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

section ExteriorSeamBlend

/-- Radial collar rescaling `u ↦ (1 + Λ * (‖u‖ - 1)) • (‖u‖⁻¹ • u)` on `{u ≠ 0}`, fixing `{‖u‖ = 1}`
pointwise and rescaling radial derivatives at `{‖u‖ = 1}` by `Λ`. -/
def shellRadScale (Λ : ℝ) (u : Euc2) : Euc2 :=
  (1 + Λ * (‖u‖ - 1)) • (‖u‖⁻¹ • u)

lemma shellRadScale_eq_self {Λ : ℝ} {u : Euc2} (hu : ‖u‖ = 1) :
    shellRadScale Λ u = u := by
  simp [shellRadScale, hu]

lemma shellRadScale_norm {Λ : ℝ} {u : Euc2} (hu0 : 0 < ‖u‖) (hpos : 0 < 1 + Λ * (‖u‖ - 1)) :
    ‖shellRadScale Λ u‖ = 1 + Λ * (‖u‖ - 1) := by
  unfold shellRadScale
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos,
    abs_inv, abs_of_pos hu0, inv_mul_cancel₀ hu0.ne', mul_one]

lemma contDiffOn_shellRadScale (Λ : ℝ) :
    ContDiffOn ℝ ∞ (shellRadScale Λ) {u : Euc2 | 0 < ‖u‖} := by
  intro u hu
  have hne : u ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hu)
  have hn : ContDiffAt ℝ ∞ (fun x : Euc2 => ‖x‖) u := contDiffAt_norm ℝ hne
  have h1 : ContDiffAt ℝ ∞ (fun x : Euc2 => 1 + Λ * (‖x‖ - 1)) u :=
    contDiffAt_const.add (contDiffAt_const.mul (hn.sub contDiffAt_const))
  have h2 : ContDiffAt ℝ ∞ (fun x : Euc2 => ‖x‖⁻¹ • x) u :=
    (hn.inv (ne_of_gt hu)).smul contDiffAt_id
  exact (h1.smul h2).contDiffWithinAt

private lemma euc4FstCLM_apply' (z : Euc4) : euc4FstCLM z = (euc4ToEuc2Prod z).1 := rfl
private lemma euc4SndCLM_apply' (z : Euc4) : euc4SndCLM z = (euc4ToEuc2Prod z).2 := rfl
private lemma euc2ProdToEuc4CLM_apply' (p : Euc2 × Euc2) : euc2ProdToEuc4CLM p = euc2ProdToEuc4 p := rfl
private lemma euc4ToEuc2Prod_zero : euc4ToEuc2Prod 0 = (0, 0) :=
  Prod.ext (map_zero euc4FstCLM) (map_zero euc4SndCLM)

private lemma hasFDerivAt_norm_euc2 {u : Euc2} (hu : u ≠ 0) :
    HasFDerivAt (fun x : Euc2 => ‖x‖) (innerSL ℝ (‖u‖⁻¹ • u)) u := by
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hsq : HasFDerivAt (fun x : Euc2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u :=
    hasFDerivAt_norm_sq_euc u
  have hsqrt := (Real.hasDerivAt_sqrt (pow_pos hpos 2).ne').comp_hasFDerivAt u hsq
  have hEq : (fun x : ℝ => Real.sqrt x) ∘ (fun x : Euc2 => ‖x‖ ^ 2) = fun x => ‖x‖ :=
    funext fun x => Real.sqrt_sq (norm_nonneg x)
  rw [hEq, Real.sqrt_sq hpos.le] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext v; simp; field_simp [hpos.ne']

lemma hasFDerivAt_shellRadScale_unit (Λ : ℝ) {u : Euc2} (hu : ‖u‖ = 1) :
    HasFDerivAt (shellRadScale Λ)
      (ContinuousLinearMap.id ℝ Euc2 +
        (Λ - 1) • ((innerSL ℝ u).smulRight u)) u := by
  have hne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hn : HasFDerivAt (fun x : Euc2 => ‖x‖) (innerSL ℝ u) u := by
    simpa [hu, inv_one, one_smul] using hasFDerivAt_norm_euc2 hne
  have hfac : HasFDerivAt (fun x : Euc2 => 1 + Λ * (‖x‖ - 1)) (Λ • innerSL ℝ u) u := by
    have h := ((hn.sub_const 1).const_mul Λ).const_add 1
    simpa [smul_eq_mul] using h
  have hinv : HasFDerivAt (fun x : Euc2 => ‖x‖⁻¹) (-(innerSL ℝ u)) u := by
    have h := (hasDerivAt_inv (by rw [hu]; norm_num : (‖u‖ : ℝ) ≠ 0)).comp_hasFDerivAt u hn
    refine h.congr_fderiv ?_
    ext v; simp [hu]
  have hdir : HasFDerivAt (fun x : Euc2 => ‖x‖⁻¹ • x)
      (ContinuousLinearMap.id ℝ Euc2 - (innerSL ℝ u).smulRight u) u := by
    have h := hinv.smul (hasFDerivAt_id u)
    refine h.congr_fderiv ?_
    ext v
    simp [hu, ContinuousLinearMap.smulRight_apply, sub_eq_add_neg]
  have hprod := hfac.smul hdir
  refine hprod.congr_fderiv ?_
  ext v
  simp only [hu, sub_self, mul_zero, add_zero, one_smul, inv_one,
    FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    smul_eq_mul]
  rw [sub_smul, one_smul, smul_smul]
  abel

lemma norm_fderiv_shellRadScale_unit_apply (Λ : ℝ) {u : Euc2} (hu : ‖u‖ = 1) (h : Euc2) :
    fderiv ℝ (shellRadScale Λ) u h = h + ((Λ - 1) * inner ℝ u h) • u := by
  rw [(hasFDerivAt_shellRadScale_unit Λ hu).fderiv]
  simp [ContinuousLinearMap.smulRight_apply, smul_smul]

/-- Perpendicular unit vector `(-u 1, u 0)` to `u : Euc2`. -/
def perp2D (u : Euc2) : Euc2 := WithLp.toLp 2 ![-(u 1), u 0]

lemma norm_perp2D (u : Euc2) : ‖perp2D u‖ = ‖u‖ := by
  have hsq : ‖perp2D u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [euc2_norm_sq_expand, euc2_norm_sq_expand]
    simp [perp2D]; ring
  nlinarith [norm_nonneg (perp2D u), norm_nonneg u]

lemma inner_self_perp2D (u : Euc2) : inner ℝ u (perp2D u) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, perp2D]; ring

lemma euc2_decomp_unit {u : Euc2} (hu : ‖u‖ = 1) (h : Euc2) :
    h = inner ℝ u h • u + inner ℝ (perp2D u) h • perp2D u := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := euc2_norm_sq_expand u; rw [hu, one_pow] at this; exact this.symm
  have hi1 : inner ℝ u h = u 0 * h 0 + u 1 * h 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two, mul_comm]
  have hi2 : inner ℝ (perp2D u) h = -(u 1) * h 0 + u 0 * h 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two, perp2D, mul_comm]
  ext i; fin_cases i
  · change h 0 = inner ℝ u h * u 0 + inner ℝ (perp2D u) h * (perp2D u) 0
    have hp0 : (perp2D u) 0 = -(u 1) := by simp [perp2D]
    rw [hi1, hi2, hp0]; linear_combination -h 0 * hsq
  · change h 1 = inner ℝ u h * u 1 + inner ℝ (perp2D u) h * (perp2D u) 1
    have hp1 : (perp2D u) 1 = u 0 := by simp [perp2D]
    rw [hi1, hi2, hp1]; linear_combination -h 1 * hsq

lemma norm_sq_euc2_decomp_unit {u : Euc2} (hu : ‖u‖ = 1) (h : Euc2) :
    ‖h‖ ^ 2 = (inner ℝ u h) ^ 2 + (inner ℝ (perp2D u) h) ^ 2 := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := euc2_norm_sq_expand u; rw [hu, one_pow] at this; exact this.symm
  have hi1 : inner ℝ u h = u 0 * h 0 + u 1 * h 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two, mul_comm]
  have hi2 : inner ℝ (perp2D u) h = -(u 1) * h 0 + u 0 * h 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two, perp2D, mul_comm]
  rw [euc2_norm_sq_expand, hi1, hi2]
  nlinarith [hsq]

lemma deriv_rotAngle2D_zero (u : Euc2) :
    HasDerivAt (fun t : ℝ => rotAngle2D t u) (perp2D u) 0 := by
  have hEq : (fun t : ℝ => rotAngle2D t u) = fun t =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos t * u 0 - Real.sin t * u 1,
        Real.sin t * u 0 + Real.cos t * u 1] := by
    funext t; ext i; fin_cases i <;> simp [rotAngle2D]
  rw [hEq]
  have h0 : HasDerivAt (fun t : ℝ => Real.cos t * u 0 - Real.sin t * u 1) (-(u 1)) 0 := by
    have hc := (Real.hasDerivAt_cos 0).mul (hasDerivAt_const 0 (u 0))
    have hs := (Real.hasDerivAt_sin 0).mul (hasDerivAt_const 0 (u 1))
    convert hc.sub hs using 1; simp
  have h1 : HasDerivAt (fun t : ℝ => Real.sin t * u 0 + Real.cos t * u 1) (u 0) 0 := by
    have hs := (Real.hasDerivAt_sin 0).mul (hasDerivAt_const 0 (u 0))
    have hc := (Real.hasDerivAt_cos 0).mul (hasDerivAt_const 0 (u 1))
    convert hs.add hc using 1; simp
  have hpi : HasDerivAt (fun t : ℝ => ![Real.cos t * u 0 - Real.sin t * u 1,
      Real.sin t * u 0 + Real.cos t * u 1]) ![-(u 1), u 0] 0 := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · simpa using h0
    · simpa using h1
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hpi

private lemma euc4_norm_sq_eq (z : Euc4) :
    ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand, euc2_norm_sq_expand]
  simp [euc4ToEuc2Prod]; ring

private lemma norm_euc4Fst_le (z : Euc4) : ‖(euc4ToEuc2Prod z).1‖ ≤ ‖z‖ := by
  have h := euc4_norm_sq_eq z
  nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2]

private lemma norm_euc4Snd_le (z : Euc4) : ‖(euc4ToEuc2Prod z).2‖ ≤ ‖z‖ := by
  have h := euc4_norm_sq_eq z
  nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2]

private lemma norm_euc2ProdToEuc4_le (u v : Euc2) :
    ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  have h := euc4_norm_sq_eq (euc2ProdToEuc4 (u, v))
  rw [euc4ToEuc2Prod_euc2ProdToEuc4] at h
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u, v)), norm_nonneg u, norm_nonneg v]

private lemma norm_euc2ProdToEuc4_fst (u : Euc2) :
    ‖euc2ProdToEuc4 (u, 0)‖ = ‖u‖ := by
  have h := euc4_norm_sq_eq (euc2ProdToEuc4 (u, 0))
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero] at h
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u, 0)), norm_nonneg u]

private lemma abs_coord_le_norm_euc2 (v : Euc2) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  have h := euc2_norm_sq_expand v
  fin_cases i
  · change |v 0| ≤ ‖v‖; nlinarith [norm_nonneg v, sq_abs (v 0), sq_nonneg (v 1)]
  · change |v 1| ≤ ‖v‖; nlinarith [norm_nonneg v, sq_abs (v 1), sq_nonneg (v 0)]

private lemma norm_unit_sub_le {x y : Euc2} (hx : (1 : ℝ) / 2 ≤ ‖x‖) (hy : (1 : ℝ) / 2 ≤ ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 4 * ‖x - y‖ := by
  have hx0 : 0 < ‖x‖ := by linarith
  have hy0 : 0 < ‖y‖ := by linarith
  have hEq : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
    rw [smul_sub, sub_smul]; abel
  rw [hEq]
  have h1 := norm_add_le (‖x‖⁻¹ • (x - y)) ((‖x‖⁻¹ - ‖y‖⁻¹) • y)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hx0] at h1
  have hinv : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ = |‖y‖ - ‖x‖| / ‖x‖ := by
    have hsub : ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by field_simp [hx0.ne', hy0.ne']
    rw [hsub, abs_div, abs_mul, abs_of_pos hx0, abs_of_pos hy0]
    field_simp [hx0.ne', hy0.ne']
  rw [hinv] at h1
  have htri : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
  have h2 : ‖x‖⁻¹ * ‖x - y‖ + |‖y‖ - ‖x‖| / ‖x‖ ≤ (2 / ‖x‖) * ‖x - y‖ := by
    rw [inv_eq_one_div, one_div_mul_eq_div, ← add_div]
    have hle : ‖x - y‖ + |‖y‖ - ‖x‖| ≤ 2 * ‖x - y‖ := by linarith
    have hdiv := div_le_div_of_nonneg_right hle hx0.le
    linarith [show 2 * ‖x - y‖ / ‖x‖ = 2 / ‖x‖ * ‖x - y‖ by ring]
  have h3 : 2 / ‖x‖ ≤ 4 := by rw [div_le_iff₀ hx0]; linarith
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)))

/-- Auxiliary uniform `C¹` derivative bound for `Real.smoothTransition`. -/
lemma exists_deriv_smoothTransition_bound :
    ∃ M_χ : ℝ, 0 ≤ M_χ ∧ ∀ t : ℝ, 0 ≤ deriv Real.smoothTransition t ∧ deriv Real.smoothTransition t ≤ M_χ := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (2 : ℕ∞))).continuous_deriv (by simp)
  obtain ⟨t_m, _, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont.continuousOn
  refine ⟨max (deriv Real.smoothTransition t_m) 1, by positivity, fun t => ⟨deriv_smoothTransition_nonneg t, ?_⟩⟩
  by_cases h0 : t < 0
  · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds h0] with s hs
      exact Real.smoothTransition.zero_of_nonpos hs.le
    rw [hev.deriv_eq, deriv_const]; positivity
  · by_cases h1 : 1 < t
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds h1] with s hs
        exact Real.smoothTransition.one_of_one_le hs.le
      rw [hev.deriv_eq, deriv_const]; positivity
    · exact (hmax ⟨not_lt.mp h0, not_lt.mp h1⟩).trans (le_max_left _ _)

private lemma deriv_smoothTransition_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (2 : ℕ∞))).continuous_deriv (by simp)
  let seq : ℕ → ℝ := fun n => t - 1 / ((n : ℝ) + 1)
  have htend : Tendsto seq atTop (𝓝 t) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [seq] using tendsto_const_nhds.sub h0
  have hval : ∀ n : ℕ, deriv Real.smoothTransition (seq n) = 0 := fun n => by
    have hlt : seq n < 0 := by dsimp only [seq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hev : Real.smoothTransition =ᶠ[𝓝 (seq n)] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
      exact Real.smoothTransition.zero_of_nonpos hs.le
    rw [hev.deriv_eq, deriv_const]
  have hlim : Tendsto (fun n => deriv Real.smoothTransition (seq n)) atTop (𝓝 (deriv Real.smoothTransition t)) :=
    (hcont.continuousAt.tendsto).comp htend
  simp_rw [hval] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma deriv_smoothTransition_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    deriv Real.smoothTransition t = 0 := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (2 : ℕ∞))).continuous_deriv (by simp)
  let seq : ℕ → ℝ := fun n => t + 1 / ((n : ℝ) + 1)
  have htend : Tendsto seq atTop (𝓝 t) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [seq] using tendsto_const_nhds.add h0
  have hval : ∀ n : ℕ, deriv Real.smoothTransition (seq n) = 0 := fun n => by
    have hgt : 1 < seq n := by dsimp only [seq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hev : Real.smoothTransition =ᶠ[𝓝 (seq n)] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
      exact Real.smoothTransition.one_of_one_le hs.le
    rw [hev.deriv_eq, deriv_const]
  have hlim : Tendsto (fun n => deriv Real.smoothTransition (seq n)) atTop (𝓝 (deriv Real.smoothTransition t)) :=
    (hcont.continuousAt.tendsto).comp htend
  simp_rw [hval] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Helper: Taylor / MVT norm bound for a `C^∞` map `G : Euc4 → Euc4` along a segment `[a, b]`
inside an open set `U` where `‖fderiv G‖ ≤ C`. -/
private lemma mvt_norm_sub_le_of_fderiv_bound
    {U : Set Euc4} {G : Euc4 → Euc4} {C : ℝ}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    {a b : Euc4} (hseg : segment ℝ a b ⊆ U)
    (hbd : ∀ z ∈ segment ℝ a b, ‖fderiv ℝ G z‖ ≤ C) :
    ‖G b - G a‖ ≤ C * ‖b - a‖ := by
  have hdiff : ∀ z ∈ segment ℝ a b, DifferentiableAt ℝ G z := fun z hz =>
    (hG.contDiffAt (hU.mem_nhds (hseg hz))).differentiableAt (by simp)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := segment ℝ a b)
    (f := G) (fun z hz => hdiff z hz) hbd (convex_segment a b) (left_mem_segment ℝ a b)
    (right_mem_segment ℝ a b)

/-- Helper: MVT norm bound on `‖fderiv G b - fderiv G a‖` using `‖fderiv (fderiv G)‖ ≤ C₂`. -/
private lemma mvt_fderiv_sub_le_of_fderiv2_bound
    {U : Set Euc4} {G : Euc4 → Euc4} {C₂ : ℝ}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    {a b : Euc4} (hseg : segment ℝ a b ⊆ U)
    (hbd : ∀ z ∈ segment ℝ a b, ‖fderiv ℝ (fderiv ℝ G) z‖ ≤ C₂) :
    ‖fderiv ℝ G b - fderiv ℝ G a‖ ≤ C₂ * ‖b - a‖ := by
  have hG1 : ContDiffOn ℝ ∞ (fderiv ℝ G) U := hG.fderiv_of_isOpen hU (by simp)
  have hdiff : ∀ z ∈ segment ℝ a b, DifferentiableAt ℝ (fderiv ℝ G) z := fun z hz =>
    (hG1.contDiffAt (hU.mem_nhds (hseg hz))).differentiableAt (by simp)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := segment ℝ a b)
    (f := fderiv ℝ G) (fun z hz => hdiff z hz) hbd (convex_segment a b)
    (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)

/-- Helper: second-order Taylor remainder `‖G b - G a - fderiv G a (b - a)‖ ≤ C₂ * ‖b - a‖ ^ 2`
from `‖fderiv (fderiv G)‖ ≤ C₂` on `segment ℝ a b`. -/
private lemma taylor2_norm_le_of_fderiv2_bound
    {U : Set Euc4} {G : Euc4 → Euc4} {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    {a b : Euc4} (hseg : segment ℝ a b ⊆ U)
    (hbd : ∀ z ∈ segment ℝ a b, ‖fderiv ℝ (fderiv ℝ G) z‖ ≤ C₂) :
    ‖G b - G a - fderiv ℝ G a (b - a)‖ ≤ C₂ * ‖b - a‖ ^ 2 := by
  let L : Euc4 →L[ℝ] Euc4 := fderiv ℝ G a
  let R : Euc4 → Euc4 := fun z => G z - L z
  have hR_cd : ContDiffOn ℝ ∞ R U := hG.sub L.contDiff.contDiffOn
  have hR_fd : ∀ z ∈ segment ℝ a b, ‖fderiv ℝ R z‖ ≤ C₂ * ‖b - a‖ := fun z hz => by
    have hdG : DifferentiableAt ℝ G z := (hG.contDiffAt (hU.mem_nhds (hseg hz))).differentiableAt (by simp)
    have hEq : fderiv ℝ R z = fderiv ℝ G z - L := by
      change fderiv ℝ (G - ⇑L) z = fderiv ℝ G z - L
      rw [fderiv_sub hdG L.differentiableAt, L.fderiv]
    rw [hEq]
    have hsub_seg : segment ℝ a z ⊆ segment ℝ a b :=
      (convex_segment a b).segment_subset (left_mem_segment ℝ a b) hz
    have h1 := mvt_fderiv_sub_le_of_fderiv2_bound hU hG (hsub_seg.trans hseg)
      (fun w hw => hbd w (hsub_seg hw))
    have hza : ‖z - a‖ ≤ ‖b - a‖ := by
      rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
      have hsub : s • a + t • b - a = t • (b - a) := by
        have hs' : s = 1 - t := by linarith
        rw [hs', sub_smul, one_smul, smul_sub]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
      nlinarith [norm_nonneg (b - a)]
    exact h1.trans (mul_le_mul_of_nonneg_left hza hC₂)
  have hmv := mvt_norm_sub_le_of_fderiv_bound hU hR_cd hseg hR_fd
  have hReq : R b - R a = G b - G a - fderiv ℝ G a (b - a) := by
    dsimp only [R, L]; rw [map_sub]; abel
  rw [hReq] at hmv
  linarith [show C₂ * ‖b - a‖ * ‖b - a‖ = C₂ * ‖b - a‖ ^ 2 by ring]

set_option maxHeartbeats 2400000 in
/-- **Shifted Uniform Exterior Shell Seam-Shift Blend Theorem (`exists_exterior_shell_seam_blend_shifted_4d`)**:
Covers ANY `a_sh ∈ [0, 1]` with full `δ/4` overlap collars on both sides inside the globally
injective shell `K_sh`, uniform normal deviation `‖(M_seam z).2 - v‖ ≤ ε / 8` on all of `K_sh`,
and linear radial lower bound `1 + c_lo * (‖u‖ - 1) - C_u * ε ^ 2 ≤ ‖(M_seam z).1‖` on
`K_sh ∩ {1 ≤ ‖u‖}`. -/
theorem exists_exterior_shell_seam_blend_shifted_4d
    {U_Ψ : Set Euc4} (hU_open : IsOpen U_Ψ)
    (hSeam_sub : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_Ψ)
    {Ψ : Euc4 → Euc4} (hΨ_cd : ContDiffOn ℝ ∞ Ψ U_Ψ)
    (hΨ_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → Ψ z = z)
    (hΨ_rad : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      0 < inner ℝ (euc4ToEuc2Prod z).1
        ((euc4ToEuc2Prod (fderiv ℝ Ψ z (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)))).1)) :
    ∃ (Λ κ_δ ε_max c_lo C_u : ℝ),
      0 < Λ ∧ Λ ≤ 1 / 2 ∧ 0 < κ_δ ∧ κ_δ ≤ 1 / 16 ∧ 0 < ε_max ∧ ε_max ≤ 1 / 8 ∧
      0 < c_lo ∧ c_lo ≤ 1 / 2 ∧ 0 ≤ C_u ∧
      {z : Euc4 | 1 - ε_max ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε_max ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * ε_max} ⊆ U_Ψ ∧
      ∀ {a_sh ε : ℝ}, 0 ≤ a_sh → a_sh ≤ 1 → 0 < ε → ε ≤ ε_max →
        let δ : ℝ := κ_δ * ε
        let M_seam : Euc4 → Euc4 := fun z =>
          let u := (euc4ToEuc2Prod z).1
          let v := (euc4ToEuc2Prod z).2
          let t := Real.smoothTransition ((‖u‖ - (1 + a_sh * δ)) / δ)
          (1 - t) • Ψ (euc2ProdToEuc4 (shellRadScale Λ u, v)) + t • z
        let U_sh : Set Euc4 :=
          {z : Euc4 | 1 + (a_sh - 1 / 2) * δ < ‖(euc4ToEuc2Prod z).1‖ ∧
            ‖(euc4ToEuc2Prod z).1‖ < 1 + (a_sh + 3 / 2) * δ ∧
            1 + ε / 2 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 + 3 * ε / 2}
        let K_sh : Set Euc4 :=
          {z : Euc4 | 1 + (a_sh - 1 / 4) * δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
            ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + (a_sh + 5 / 4) * δ ∧
            1 + 3 * ε / 4 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 5 * ε / 4}
        ContDiffOn ℝ ∞ M_seam U_sh ∧
        (∀ z ∈ U_sh, Function.Bijective (fderiv ℝ M_seam z)) ∧
        Set.InjOn M_seam K_sh ∧
        (∀ z ∈ U_sh, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + a_sh * δ →
          M_seam z = Ψ (euc2ProdToEuc4 (shellRadScale Λ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))) ∧
        (∀ z ∈ U_sh, 1 + (a_sh + 1) * δ ≤ ‖(euc4ToEuc2Prod z).1‖ → M_seam z = z) ∧
        (∀ z ∈ K_sh,
          ‖(euc4ToEuc2Prod (M_seam z)).2 - (euc4ToEuc2Prod z).2‖ ≤ ε / 8) ∧
        (∀ z ∈ K_sh, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ →
          1 + c_lo * (‖(euc4ToEuc2Prod z).1‖ - 1) - C_u * ε ^ 2 ≤ ‖(euc4ToEuc2Prod (M_seam z)).1‖) := by
  classical
  let S_seam : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hS_cpt : IsCompact S_seam := by
    have hEq : S_seam = euc2ProdToEuc4 '' (sphere (0 : Euc2) 1 ×ˢ closedBall (0 : Euc2) 1) := by
      ext z; constructor
      · intro hz; exact ⟨euc4ToEuc2Prod z, ⟨mem_sphere_zero_iff_norm.mpr hz.1,
          mem_closedBall_zero_iff.mpr hz.2⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
        change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 p)).1‖ = 1 ∧ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 p)).2‖ ≤ 1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨mem_sphere_zero_iff_norm.mp h1, mem_closedBall_zero_iff.mp h2⟩
    rw [hEq]; exact ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
  have hS_ne : S_seam.Nonempty := ⟨euc2ProdToEuc4 (torusBaseE0, 0), by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (torusBaseE0, 0))).1‖ = 1 ∧
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (torusBaseE0, 0))).2‖ ≤ 1
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_torusBaseE0, norm_zero]; exact ⟨rfl, zero_le_one⟩⟩
  -- Step 1: Compactness bounds on radial derivative `cFn` on `S_seam`.
  have hfd_cont : ContinuousOn (fderiv ℝ Ψ) U_Ψ := hΨ_cd.continuousOn_fderiv_of_isOpen hU_open (by simp)
  let cFn : Euc4 → ℝ := fun z =>
    inner ℝ (euc4ToEuc2Prod z).1
      ((euc4ToEuc2Prod (fderiv ℝ Ψ z (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)))).1)
  have hc_cont : ContinuousOn cFn S_seam := by
    have hev : ContinuousOn (fun z => fderiv ℝ Ψ z (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0))) S_seam :=
      (hfd_cont.mono hSeam_sub).clm_apply
        (euc2ProdToEuc4CLM.continuous.comp (euc4FstCLM.continuous.prodMk continuous_const)).continuousOn
    exact euc4FstCLM.continuous.continuousOn.inner (euc4FstCLM.continuous.comp_continuousOn hev)
  obtain ⟨z_min, hz_min, hmin⟩ := hS_cpt.exists_isMinOn hS_ne hc_cont
  obtain ⟨z_max, hz_max, hmax⟩ := hS_cpt.exists_isMaxOn hS_ne hc_cont
  let c_min : ℝ := cFn z_min
  let c_max : ℝ := max (cFn z_max) 1
  have hcmin_pos : 0 < c_min := hΨ_rad z_min hz_min.1 hz_min.2
  have hcmax_ge1 : 1 ≤ c_max := le_max_right _ _
  have hc_bounds : ∀ z ∈ S_seam, c_min ≤ cFn z ∧ cFn z ≤ c_max := fun z hz =>
    ⟨hmin hz, (hmax hz).trans (le_max_left _ _)⟩
  let Λ : ℝ := min (1 / 2) (1 / (2 * c_max))
  have hΛ0 : 0 < Λ := lt_min (by norm_num) (by positivity)
  have hΛ_half : Λ ≤ 1 / 2 := min_le_left _ _
  have hΛ_cmax : Λ * c_max ≤ 1 / 2 := by
    have h1 : Λ ≤ 1 / (2 * c_max) := min_le_right _ _
    have hc0 : 0 < c_max := by linarith
    calc Λ * c_max ≤ 1 / (2 * c_max) * c_max := mul_le_mul_of_nonneg_right h1 hc0.le
      _ = 1 / 2 := by field_simp [hc0.ne']
  let c_lo : ℝ := Λ * c_min
  have hclo_pos : 0 < c_lo := mul_pos hΛ0 hcmin_pos
  -- Step 2: Rescaled map `S_map` and residual `G(z) = Ψ(S_map z) - z`.
  let S_map : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (shellRadScale Λ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let U_pos : Set Euc4 := {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖}
  have hUpos_open : IsOpen U_pos := isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
  have hSmap_cd : ContDiffOn ℝ ∞ S_map U_pos :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      (((contDiffOn_shellRadScale Λ).comp euc4FstCLM.contDiff.contDiffOn fun _ hz => hz).prodMk
        euc4SndCLM.contDiff.contDiffOn)
  let U_G : Set Euc4 := U_pos ∩ S_map ⁻¹' U_Ψ
  have hUG_open : IsOpen U_G := hSmap_cd.continuousOn.isOpen_inter_preimage hUpos_open hU_open
  have hS_UG : S_seam ⊆ U_G := fun z hz => by
    refine ⟨by change 0 < ‖(euc4ToEuc2Prod z).1‖; rw [hz.1]; exact zero_lt_one, ?_⟩
    change S_map z ∈ U_Ψ
    have hEq : S_map z = z := by
      dsimp only [S_map]; rw [shellRadScale_eq_self hz.1, euc2ProdToEuc4_euc4ToEuc2Prod]
    rw [hEq]; exact hSeam_sub hz
  let G : Euc4 → Euc4 := fun z => Ψ (S_map z) - z
  have hG_cd : ContDiffOn ℝ ∞ G U_G :=
    (hΨ_cd.comp (hSmap_cd.mono inter_subset_left) inter_subset_right).sub contDiffOn_id
  have hG_zero : ∀ z ∈ S_seam, G z = 0 := fun z hz => by
    dsimp only [G, S_map]
    rw [shellRadScale_eq_self hz.1, euc2ProdToEuc4_euc4ToEuc2Prod, hΨ_id z hz.1 hz.2, sub_self]
  -- Exact partial derivatives of `G` on `S_seam`.
  have hG_dv : ∀ z ∈ S_seam, ∀ hv : Euc2, fderiv ℝ G z (euc2ProdToEuc4 (0, hv)) = 0 := by
    have hG_dv_open : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ < 1 →
        ∀ hv : Euc2, fderiv ℝ G z (euc2ProdToEuc4 (0, hv)) = 0 := fun z hu hv_lt hv => by
      let f_v : Euc2 → Euc4 := fun w => G (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, w))
      have hev : f_v =ᶠ[𝓝 (euc4ToEuc2Prod z).2] fun _ => (0 : Euc4) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hv_lt] with w hw
        exact hG_zero _ ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu,
          by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hw.le⟩
      have hf0 : fderiv ℝ f_v (euc4ToEuc2Prod z).2 = 0 := by rw [hev.fderiv_eq]; simp
      let inc : Euc2 → Euc4 := fun w => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, w)
      have hinc_fd : HasFDerivAt inc (euc2ProdToEuc4CLM.comp ((0 : Euc2 →L[ℝ] Euc2).prod (ContinuousLinearMap.id ℝ Euc2)))
          (euc4ToEuc2Prod z).2 :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp _ ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
      have hz_eq : inc (euc4ToEuc2Prod z).2 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      have hG_diff : DifferentiableAt ℝ G z := (hG_cd.contDiffAt (hUG_open.mem_nhds (hS_UG ⟨hu, hv_lt.le⟩))).differentiableAt (by simp)
      have hG_fd_at : HasFDerivAt G (fderiv ℝ G z) (inc (euc4ToEuc2Prod z).2) := hz_eq.symm ▸ hG_diff.hasFDerivAt
      have hcomp := (hG_fd_at.comp (euc4ToEuc2Prod z).2 hinc_fd).fderiv
      have heval := congrArg (fun L : Euc2 →L[ℝ] Euc4 => L hv) (hf0.symm.trans hcomp)
      simpa [ContinuousLinearMap.comp_apply, hz_eq, euc2ProdToEuc4CLM_apply'] using heval.symm
    intro z hz hv
    have hcont_l : ContinuousOn (fun w : Euc4 => fderiv ℝ G w (euc2ProdToEuc4 (0, hv))) U_G :=
      (hG_cd.continuousOn_fderiv_of_isOpen hUG_open (by simp)).clm_apply continuousOn_const
    let seq : ℕ → Euc4 := fun n => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ((1 - 1 / ((n : ℝ) + 2)) • (euc4ToEuc2Prod z).2))
    have htend : Tendsto seq atTop (𝓝 z) := by
      have ht : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          convert h1.comp (tendsto_add_atTop_nat 1) using 1
          ext n; simp [Nat.cast_add]; ring
        simpa using tendsto_const_nhds.sub h0
      have h2 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • (euc4ToEuc2Prod z).2) atTop (𝓝 (euc4ToEuc2Prod z).2) := by
        have h2' := ht.smul (tendsto_const_nhds (x := (euc4ToEuc2Prod z).2))
        simpa [one_smul] using h2'
      have h3 := euc2ProdToEuc4CLM.continuous.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (euc4ToEuc2Prod z).1)).prodMk_nhds h2)
      have h3' : Tendsto (fun n : ℕ => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (1 - 1 / ((n : ℝ) + 2)) • (euc4ToEuc2Prod z).2))
          atTop (𝓝 (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))) := h3
      simpa only [seq, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod] using h3'
    have hval : ∀ n : ℕ, fderiv ℝ G (seq n) (euc2ProdToEuc4 (0, hv)) = 0 := fun n => by
      apply hG_dv_open (seq n) (by simp [seq, euc4ToEuc2Prod_euc2ProdToEuc4, hz.1])
      simp only [seq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs]
      have hpos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
        have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
        linarith
      have hlt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      rw [abs_of_pos hpos]; nlinarith [hz.2, norm_nonneg (euc4ToEuc2Prod z).2]
    have hlim : Tendsto (fun n => fderiv ℝ G (seq n) (euc2ProdToEuc4 (0, hv))) atTop
        (𝓝 (fderiv ℝ G z (euc2ProdToEuc4 (0, hv)))) :=
      (hcont_l.continuousAt (hUG_open.mem_nhds (hS_UG hz))).tendsto.comp htend
    simp_rw [hval] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hG_dtang : ∀ z ∈ S_seam, fderiv ℝ G z (euc2ProdToEuc4 (perp2D (euc4ToEuc2Prod z).1, 0)) = 0 := fun z hz => by
    let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 (rotAngle2D t (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
    have hγ0 : γ 0 = z := by dsimp only [γ]; rw [rotAngle2D_zero, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hγ_d : HasDerivAt γ (euc2ProdToEuc4 (perp2D (euc4ToEuc2Prod z).1, 0)) 0 := by
      have h1 := (deriv_rotAngle2D_zero (euc4ToEuc2Prod z).1).prodMk (hasDerivAt_const 0 (euc4ToEuc2Prod z).2)
      exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 h1
    have hG_diff : DifferentiableAt ℝ G z := (hG_cd.contDiffAt (hUG_open.mem_nhds (hS_UG hz))).differentiableAt (by simp)
    have hG_fd_at : HasFDerivAt G (fderiv ℝ G z) (γ 0) := hγ0.symm ▸ hG_diff.hasFDerivAt
    have hcomp : HasDerivAt (G ∘ γ) (fderiv ℝ G z (euc2ProdToEuc4 (perp2D (euc4ToEuc2Prod z).1, 0))) 0 :=
      hG_fd_at.comp_hasDerivAt 0 hγ_d
    have hconst : G ∘ γ = fun _ => (0 : Euc4) := by
      funext t; apply hG_zero
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (rotAngle2D t (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))).1‖ = 1 ∧
        ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (rotAngle2D t (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))).2‖ ≤ 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D]
      exact ⟨hz.1, hz.2⟩
    have h0 := (hcomp.deriv).symm
    rw [hconst, deriv_const] at h0
    exact h0
  have hG_drad_eq : ∀ z ∈ S_seam,
      fderiv ℝ G z (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)) =
        Λ • fderiv ℝ Ψ z (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)) -
          euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0) := fun z hz => by
    have hS_eq : S_map z = z := by dsimp only [S_map]; rw [shellRadScale_eq_self hz.1, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hΨ_diff : DifferentiableAt ℝ Ψ z := (hΨ_cd.contDiffAt (hU_open.mem_nhds (hSeam_sub hz))).differentiableAt (by simp)
    have hS_diff : DifferentiableAt ℝ S_map z := (hSmap_cd.contDiffAt (hUpos_open.mem_nhds (hS_UG hz).1)).differentiableAt (by simp)
    have hS_fd : fderiv ℝ S_map z (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)) =
        Λ • euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0) := by
      have h1 : HasFDerivAt S_map
          (euc2ProdToEuc4CLM.comp ((fderiv ℝ (shellRadScale Λ) (euc4ToEuc2Prod z).1 |>.comp euc4FstCLM).prod euc4SndCLM)) z := by
        have hsr : DifferentiableAt ℝ (shellRadScale Λ) (euc4ToEuc2Prod z).1 :=
          ((contDiffOn_shellRadScale Λ).contDiffAt
            ((isOpen_lt continuous_const continuous_norm).mem_nhds
              (show (0 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ by rw [hz.1]; exact zero_lt_one))).differentiableAt (by simp)
        have hf1 : HasFDerivAt (fun w : Euc4 => shellRadScale Λ (euc4ToEuc2Prod w).1)
            ((fderiv ℝ (shellRadScale Λ) (euc4ToEuc2Prod z).1).comp euc4FstCLM) z := by
          change HasFDerivAt (shellRadScale Λ ∘ euc4FstCLM)
            ((fderiv ℝ (shellRadScale Λ) (euc4FstCLM z)).comp euc4FstCLM) z
          exact hsr.hasFDerivAt.comp z (euc4FstCLM.hasFDerivAt (x := z))
        exact (euc2ProdToEuc4CLM.hasFDerivAt (x := (shellRadScale Λ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))).comp z
          (hf1.prodMk (euc4SndCLM.hasFDerivAt (x := z)))
      rw [h1.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        euc4FstCLM_apply', euc4SndCLM_apply', euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [norm_fderiv_shellRadScale_unit_apply Λ hz.1, real_inner_self_eq_norm_sq, hz.1, one_pow, mul_one]
      have hvec : (euc4ToEuc2Prod z).1 + (Λ - 1) • (euc4ToEuc2Prod z).1 = Λ • (euc4ToEuc2Prod z).1 := by
        rw [sub_smul, one_smul]; abel
      rw [hvec]
      change euc2ProdToEuc4CLM (Λ • (euc4ToEuc2Prod z).1, 0) = Λ • euc2ProdToEuc4CLM ((euc4ToEuc2Prod z).1, 0)
      rw [← map_smul]; congr 1; ext <;> simp
    have hG_fd : fderiv ℝ G z = (fderiv ℝ Ψ z).comp (fderiv ℝ S_map z) - ContinuousLinearMap.id ℝ Euc4 := by
      change fderiv ℝ ((Ψ ∘ S_map) - id) z = _
      have hΨ_at : DifferentiableAt ℝ Ψ (S_map z) := hS_eq.symm ▸ hΨ_diff
      rw [fderiv_sub (hΨ_at.comp z hS_diff) differentiableAt_id,
        fderiv_comp z hΨ_at hS_diff, hS_eq, fderiv_id]
    rw [hG_fd]
    simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, hS_fd, map_smul]
  have hG_decomp : ∀ z ∈ S_seam, ∀ h : Euc4,
      fderiv ℝ G z h = inner ℝ (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod h).1 •
        fderiv ℝ G z (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)) := fun z hz h => by
    have hh : h = inner ℝ (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod h).1 •
          euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0) +
        inner ℝ (perp2D (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod h).1 •
          euc2ProdToEuc4 (perp2D (euc4ToEuc2Prod z).1, 0) +
        euc2ProdToEuc4 (0, (euc4ToEuc2Prod h).2) := by
      have hu := euc2_decomp_unit hz.1 (euc4ToEuc2Prod h).1
      have hpair : euc4ToEuc2Prod h =
          (inner ℝ (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod h).1 • (euc4ToEuc2Prod z).1 +
            inner ℝ (perp2D (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod h).1 • perp2D (euc4ToEuc2Prod z).1,
            (euc4ToEuc2Prod h).2) := Prod.ext hu rfl
      conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod h, hpair]
      simp only [← euc2ProdToEuc4CLM_apply']
      rw [← map_smul, ← map_smul, ← map_add, ← map_add]
      congr 1; ext <;> simp
    conv_lhs => rw [hh]
    rw [map_add, map_add, map_smul, map_smul, hG_dtang z hz, hG_dv z hz, smul_zero, add_zero, add_zero]
  -- Step 3: Compact box `K_box` around `S_seam` inside `U_G ∩ U_Ψ` with uniform `M_g, C₂` bounds.
  obtain ⟨d₀, hd0_pos, hd0_sub⟩ := hS_cpt.exists_thickening_subset_open (hUG_open.inter hU_open)
    (fun z hz => ⟨hS_UG hz, hSeam_sub hz⟩)
  let r_box : ℝ := min (d₀ / 8) (1 / 8)
  have hrbox_pos : 0 < r_box := lt_min (by positivity) (by norm_num)
  have hrbox_8 : r_box ≤ 1 / 8 := min_le_right _ _
  have hrbox_d0 : r_box ≤ d₀ / 8 := min_le_left _ _
  let K_box : Set Euc4 :=
    {z : Euc4 | 1 - 2 * r_box ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * r_box ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 3 * r_box}
  have hKbox_cpt : IsCompact K_box := by
    have hcl : IsClosed K_box :=
      (isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        ((isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
    exact (isCompact_closedBall (0 : Euc4) 4).of_isClosed_subset hcl fun z hz => by
      rw [mem_closedBall_zero_iff]
      have hsq := euc4_norm_sq_eq z
      nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2,
        hz.2.1, hz.2.2, hrbox_8]
  have hKbox_sub : K_box ⊆ U_G ∩ U_Ψ := fun z hz => by
    apply hd0_sub; rw [Metric.mem_thickening_iff]
    have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1, hrbox_8]
    let u₀ : Euc2 := ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1
    let v₀ : Euc2 := if ‖(euc4ToEuc2Prod z).2‖ ≤ 1 then (euc4ToEuc2Prod z).2
      else ‖(euc4ToEuc2Prod z).2‖⁻¹ • (euc4ToEuc2Prod z).2
    have hu0_1 : ‖u₀‖ = 1 := by
      dsimp only [u₀]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
    have hv0_le1 : ‖v₀‖ ≤ 1 := by
      dsimp only [v₀]; split_ifs with h
      · exact h
      · have hp : 0 < ‖(euc4ToEuc2Prod z).2‖ := lt_trans zero_lt_one (not_le.mp h)
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne']
    have hdu : ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ 2 * r_box := by
      have hsub : (euc4ToEuc2Prod z).1 - u₀ = (‖(euc4ToEuc2Prod z).1‖ - 1) • u₀ := by
        dsimp only [u₀]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
      rw [hsub, norm_smul, hu0_1, mul_one, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
    have hdv : ‖(euc4ToEuc2Prod z).2 - v₀‖ ≤ 3 * r_box := by
      dsimp only [v₀]; split_ifs with h
      · rw [sub_self, norm_zero]; positivity
      · have hp : 0 < ‖(euc4ToEuc2Prod z).2‖ := lt_trans zero_lt_one (not_le.mp h)
        have hsub : (euc4ToEuc2Prod z).2 - ‖(euc4ToEuc2Prod z).2‖⁻¹ • (euc4ToEuc2Prod z).2 =
            (‖(euc4ToEuc2Prod z).2‖ - 1) • (‖(euc4ToEuc2Prod z).2‖⁻¹ • (euc4ToEuc2Prod z).2) := by
          rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
        rw [hsub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by linarith [not_le.mp h]), abs_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne', mul_one]
        linarith [hz.2.2]
    refine ⟨euc2ProdToEuc4 (u₀, v₀), ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu0_1,
      by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv0_le1⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖z - euc2ProdToEuc4 (u₀, v₀)‖ ^ 2 = ‖(euc4ToEuc2Prod z).1 - u₀‖ ^ 2 + ‖(euc4ToEuc2Prod z).2 - v₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand, euc2_norm_sq_expand]
      simp [euc4ToEuc2Prod, euc2ProdToEuc4]; ring
    have hsq2 : ‖z - euc2ProdToEuc4 (u₀, v₀)‖ ^ 2 < d₀ ^ 2 := by
      have hu2 : ‖(euc4ToEuc2Prod z).1 - u₀‖ ^ 2 ≤ (2 * r_box) ^ 2 := by nlinarith [hdu, norm_nonneg ((euc4ToEuc2Prod z).1 - u₀)]
      have hv2 : ‖(euc4ToEuc2Prod z).2 - v₀‖ ^ 2 ≤ (3 * r_box) ^ 2 := by nlinarith [hdv, norm_nonneg ((euc4ToEuc2Prod z).2 - v₀)]
      nlinarith [hsq, hu2, hv2, hrbox_d0, hd0_pos]
    nlinarith [hsq2, norm_nonneg (z - euc2ProdToEuc4 (u₀, v₀)), hd0_pos]
  have hKbox_UG : K_box ⊆ U_G := fun z hz => (hKbox_sub hz).1
  have hKbox_UΨ : K_box ⊆ U_Ψ := fun z hz => (hKbox_sub hz).2
  have hS_Kbox : S_seam ⊆ K_box := fun z hz =>
    ⟨by linarith [hz.1, hrbox_pos], by linarith [hz.1, hrbox_pos], by linarith [hz.2, hrbox_pos]⟩
  have hDG_cont : ContinuousOn (fun z => ‖fderiv ℝ G z‖) K_box :=
    ((hG_cd.continuousOn_fderiv_of_isOpen hUG_open (by simp)).mono hKbox_UG).norm
  have hD2G_cont : ContinuousOn (fun z => ‖fderiv ℝ (fderiv ℝ G) z‖) K_box :=
    (((hG_cd.fderiv_of_isOpen hUG_open (m := ∞) (by simp)).continuousOn_fderiv_of_isOpen hUG_open (by simp)).mono hKbox_UG).norm
  obtain ⟨M_g, hMg_ge1, hMg_le⟩ : ∃ M_g : ℝ, 1 ≤ M_g ∧ ∀ z ∈ K_box, ‖fderiv ℝ G z‖ ≤ M_g := by
    obtain ⟨z_m, _, hzm⟩ := hKbox_cpt.exists_isMaxOn ⟨_, hS_Kbox hS_ne.some_mem⟩ hDG_cont
    exact ⟨max ‖fderiv ℝ G z_m‖ 1, le_max_right _ _, fun z hz => (hzm hz).trans (le_max_left _ _)⟩
  obtain ⟨C₂, hC2_ge1, hC2_le⟩ : ∃ C₂ : ℝ, 1 ≤ C₂ ∧ ∀ z ∈ K_box, ‖fderiv ℝ (fderiv ℝ G) z‖ ≤ C₂ := by
    obtain ⟨z_m, _, hzm⟩ := hKbox_cpt.exists_isMaxOn ⟨_, hS_Kbox hS_ne.some_mem⟩ hD2G_cont
    exact ⟨max ‖fderiv ℝ (fderiv ℝ G) z_m‖ 1, le_max_right _ _, fun z hz => (hzm hz).trans (le_max_left _ _)⟩
  obtain ⟨M_χ, hMχ_nn, hMχ_le⟩ := exists_deriv_smoothTransition_bound
  -- Step 4: Choose universal constants `κ_δ`, `C_tot`, `K_dec`, `ε_max`.
  let κ_δ : ℝ := min (1 / 16) (1 / (64 * M_g))
  have hκδ_pos : 0 < κ_δ := lt_min (by norm_num) (by positivity)
  have hκδ_16 : κ_δ ≤ 1 / 16 := min_le_left _ _
  have hκδ_Mg : κ_δ * M_g ≤ 1 / 64 := by
    have h1 : κ_δ ≤ 1 / (64 * M_g) := min_le_right _ _
    have hMg0 : 0 < M_g := by linarith
    calc κ_δ * M_g ≤ 1 / (64 * M_g) * M_g := mul_le_mul_of_nonneg_right h1 hMg0.le
      _ = 1 / 64 := by field_simp [hMg0.ne']
  let C_tot : ℝ := 2 * C₂ + 4 * M_χ * C₂ / κ_δ + 2 * (1 + 2 * M_χ) * (C₂ + M_g)
  have hCtot_pos : 0 < C_tot := by dsimp only [C_tot]; positivity
  let K_dec : ℝ := 1 + (1 + 2 * M_χ) * M_g / c_lo
  have hKdec_pos : 0 < K_dec := by dsimp only [K_dec]; positivity
  have hKdec_clo : 1 / c_lo ≤ K_dec := by
    dsimp only [K_dec]
    have h1 : 1 ≤ (1 + 2 * M_χ) * M_g := by nlinarith only [hMg_ge1, hMχ_nn]
    have h2 : 1 / c_lo ≤ (1 + 2 * M_χ) * M_g / c_lo := div_le_div_of_nonneg_right h1 hclo_pos.le
    linarith
  have hclo_half : c_lo ≤ 1 / 2 := by
    have hmin_max : c_min ≤ c_max := (hc_bounds z_min hz_min).2
    nlinarith only [hmin_max, hΛ0, hΛ_cmax]
  let ε_max : ℝ := min (min (r_box / 2) (1 / 8))
    (min (min (M_g * κ_δ / (4 * C₂)) (c_lo * κ_δ / (64 * C₂))) (1 / (4 * K_dec * C_tot)))
  have hεmax_pos : 0 < ε_max :=
    lt_min (lt_min (by positivity) (by norm_num)) (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
  have hεmax_rbox : ε_max ≤ r_box / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hεmax_8 : ε_max ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hεmax_C2 : ε_max ≤ M_g * κ_δ / (4 * C₂) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεmax_dec : ε_max ≤ 1 / (4 * K_dec * C_tot) := (min_le_right _ _).trans (min_le_right _ _)
  have hbox_UΨ : {z : Euc4 | 1 - ε_max ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε_max ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * ε_max} ⊆ U_Ψ := fun z hz =>
    hKbox_UΨ ⟨by linarith [hz.1, hεmax_rbox], by linarith [hz.2.1, hεmax_rbox],
      by linarith [hz.2.2, hεmax_rbox]⟩
  refine ⟨Λ, κ_δ, ε_max, c_lo, 8 * C₂, hΛ0, hΛ_half, hκδ_pos, hκδ_16, hεmax_pos, hεmax_8,
    hclo_pos, hclo_half, by positivity, hbox_UΨ, ?_⟩
  intro a_sh ε ha0 ha1 hε0 hε_le δ M_seam U_sh K_sh
  have hδ0 : 0 < δ := mul_pos hκδ_pos hε0
  have hε_rbox : ε ≤ r_box / 2 := hε_le.trans hεmax_rbox
  have hε_8 : ε ≤ 1 / 8 := hε_le.trans hεmax_8
  have h4C2ε : 4 * C₂ * ε ^ 2 ≤ M_g * δ := by
    have h1 : ε ≤ M_g * κ_δ / (4 * C₂) := hε_le.trans hεmax_C2
    have h2 : 4 * C₂ * ε ≤ M_g * κ_δ := (le_div_iff₀ (by positivity)).mp h1 |> fun h => by linarith
    calc 4 * C₂ * ε ^ 2 = (4 * C₂ * ε) * ε := by ring
      _ ≤ (M_g * κ_δ) * ε := mul_le_mul_of_nonneg_right h2 hε0.le
      _ = M_g * δ := by dsimp only [δ]; ring
  have hMgδ_le : M_g * δ ≤ ε / 64 := by
    have h := mul_le_mul_of_nonneg_right hκδ_Mg hε0.le
    dsimp only [δ]; linarith
  have hKdec_err : K_dec * (C_tot * ε) ≤ 1 / 4 := by
    have h1 : ε ≤ 1 / (4 * K_dec * C_tot) := hε_le.trans hεmax_dec
    have h2 : (4 * K_dec * C_tot) * ε ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * K_dec * C_tot by positivity)
      rw [mul_one_div_cancel (show (4 * K_dec * C_tot) ≠ 0 by positivity)] at this
      linarith
    linarith
  -- Equivalent additive form of `M_seam`.
  have hM_eq : ∀ z : Euc4, M_seam z =
      z + (1 - Real.smoothTransition ((‖(euc4ToEuc2Prod z).1‖ - (1 + a_sh * δ)) / δ)) • G z := fun z => by
    dsimp only [M_seam, G, S_map]
    set s := Real.smoothTransition ((‖(euc4ToEuc2Prod z).1‖ - (1 + a_sh * δ)) / δ)
    rw [smul_sub, show (1 - s) • z = z - s • z by rw [sub_smul, one_smul]]
    abel
  -- Step 5: Define wide open shell `U_wide ⊇ U_sh` inside `K_box`.
  let U_wide : Set Euc4 :=
    {z : Euc4 | 1 - (3 + 8 * M_g) * δ < ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ < 1 + (3 + 8 * M_g) * δ ∧
      1 + ε / 2 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 + 3 * ε / 2}
  have hUwide_open : IsOpen U_wide :=
    (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      ((isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
        ((isOpen_lt continuous_const (continuous_norm.comp euc4SndCLM.continuous)).inter
          (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)))
  have hrad_wide : (3 + 8 * M_g) * δ ≤ 3 * ε / 16 := by
    have h1 : (3 + 8 * M_g) * δ ≤ 11 * (M_g * δ) := by nlinarith only [hMg_ge1, hδ0]
    linarith only [h1, hMgδ_le, hε0]
  have hUsh_Uwide : U_sh ⊆ U_wide := fun z hz => by
    refine ⟨?_, ?_, hz.2.2.1, hz.2.2.2⟩
    · nlinarith only [hz.1, hMg_ge1, hδ0, ha0]
    · nlinarith only [hz.2.1, hMg_ge1, hδ0, ha1]
  have hKsh_Ush : K_sh ⊆ U_sh := fun z hz =>
    ⟨by linarith [hz.1, hδ0], by linarith [hz.2.1, hδ0],
      by linarith [hz.2.2.1, hε0], by linarith [hz.2.2.2, hε0]⟩
  have hUwide_Kbox : U_wide ⊆ K_box := fun z hz =>
    ⟨by linarith [hz.1, hrad_wide, hε_rbox], by linarith [hz.2.1, hrad_wide, hε_rbox],
      by linarith [hz.2.2.2, hε_rbox]⟩
  have hUwide_norm_ge : ∀ z ∈ U_wide, (1 : ℝ) / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ 1 ≤ ‖(euc4ToEuc2Prod z).2‖ :=
    fun z hz => ⟨by linarith [hz.1, hrad_wide, hε_8], by linarith [hz.2.2.1, hε0]⟩
  -- Radial projection `projS z = (u / ‖u‖, v / ‖v‖) ∈ S_seam` on `U_wide`.
  let projS : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1,
      ‖(euc4ToEuc2Prod z).2‖⁻¹ • (euc4ToEuc2Prod z).2)
  have hprojS_mem : ∀ z ∈ U_wide, projS z ∈ S_seam := fun z hz => by
    have hge := hUwide_norm_ge z hz
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hge.1]
    have hv0 : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith [hge.2]
    refine ⟨?_, ?_⟩
    · simp only [projS, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hu0, inv_mul_cancel₀ hu0.ne']
    · simp only [projS, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hv0, inv_mul_cancel₀ hv0.ne', le_refl]
  have hprojS_dist : ∀ z ∈ U_wide, ‖z - projS z‖ ≤ 2 * ε := fun z hz => by
    have hge := hUwide_norm_ge z hz
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hge.1]
    have hv0 : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith [hge.2]
    have hdu : ‖(euc4ToEuc2Prod z).1 - (euc4ToEuc2Prod (projS z)).1‖ ≤ 3 * ε / 16 := by
      simp only [projS, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hsub : (euc4ToEuc2Prod z).1 - ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1 =
          (‖(euc4ToEuc2Prod z).1‖ - 1) • (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) := by
        rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hu0.ne', one_smul]
      rw [hsub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_inv, abs_of_pos hu0, inv_mul_cancel₀ hu0.ne', mul_one, abs_le]
      exact ⟨by linarith [hz.1, hrad_wide], by linarith [hz.2.1, hrad_wide]⟩
    have hdv : ‖(euc4ToEuc2Prod z).2 - (euc4ToEuc2Prod (projS z)).2‖ ≤ 3 * ε / 2 := by
      simp only [projS, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hsub : (euc4ToEuc2Prod z).2 - ‖(euc4ToEuc2Prod z).2‖⁻¹ • (euc4ToEuc2Prod z).2 =
          (‖(euc4ToEuc2Prod z).2‖ - 1) • (‖(euc4ToEuc2Prod z).2‖⁻¹ • (euc4ToEuc2Prod z).2) := by
        rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hv0.ne', one_smul]
      rw [hsub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_inv, abs_of_pos hv0, inv_mul_cancel₀ hv0.ne', mul_one, abs_of_nonneg (by linarith [hge.2])]
      linarith [hz.2.2.2]
    have hEq : z - projS z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - (euc4ToEuc2Prod (projS z)).1,
        (euc4ToEuc2Prod z).2 - (euc4ToEuc2Prod (projS z)).2) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (z - projS z)]; congr 1
      exact Prod.ext (map_sub euc4FstCLM z (projS z)) (map_sub euc4SndCLM z (projS z))
    rw [hEq]
    exact (norm_euc2ProdToEuc4_le _ _).trans (by linarith)
  have hprojS_seg : ∀ z ∈ U_wide, segment ℝ (projS z) z ⊆ K_box := fun z hz w hw => by
    have hge := hUwide_norm_ge z hz
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hge.1]
    have hv0 : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith [hge.2]
    rcases hw with ⟨s, t, hs, ht, hst, rfl⟩
    let uh := ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1
    let vh := ‖(euc4ToEuc2Prod z).2‖⁻¹ • (euc4ToEuc2Prod z).2
    have huh1 : ‖uh‖ = 1 := by dsimp only [uh]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu0, inv_mul_cancel₀ hu0.ne']
    have hvh1 : ‖vh‖ = 1 := by dsimp only [vh]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv0, inv_mul_cancel₀ hv0.ne']
    have hw1 : (euc4ToEuc2Prod (s • projS z + t • z)).1 = (s + t * ‖(euc4ToEuc2Prod z).1‖) • uh := by
      have hz1 : (euc4ToEuc2Prod z).1 = ‖(euc4ToEuc2Prod z).1‖ • uh := by
        dsimp only [uh]; rw [smul_smul, mul_inv_cancel₀ hu0.ne', one_smul]
      have hps1 : (euc4ToEuc2Prod (projS z)).1 = uh := by
        simp [uh, projS, euc4ToEuc2Prod_euc2ProdToEuc4]
      calc (euc4ToEuc2Prod (s • projS z + t • z)).1
          = s • (euc4ToEuc2Prod (projS z)).1 + t • (euc4ToEuc2Prod z).1 := by
            change euc4FstCLM (s • projS z + t • z) = _; rw [map_add, map_smul, map_smul]; rfl
        _ = s • uh + t • (‖(euc4ToEuc2Prod z).1‖ • uh) := by rw [hps1]; exact congrArg (fun x => s • uh + t • x) hz1
        _ = (s + t * ‖(euc4ToEuc2Prod z).1‖) • uh := by rw [add_smul, mul_smul]
    have hw2 : (euc4ToEuc2Prod (s • projS z + t • z)).2 = (s + t * ‖(euc4ToEuc2Prod z).2‖) • vh := by
      have hz2 : (euc4ToEuc2Prod z).2 = ‖(euc4ToEuc2Prod z).2‖ • vh := by
        dsimp only [vh]; rw [smul_smul, mul_inv_cancel₀ hv0.ne', one_smul]
      have hps2 : (euc4ToEuc2Prod (projS z)).2 = vh := by
        simp [vh, projS, euc4ToEuc2Prod_euc2ProdToEuc4]
      calc (euc4ToEuc2Prod (s • projS z + t • z)).2
          = s • (euc4ToEuc2Prod (projS z)).2 + t • (euc4ToEuc2Prod z).2 := by
            change euc4SndCLM (s • projS z + t • z) = _; rw [map_add, map_smul, map_smul]; rfl
        _ = s • vh + t • (‖(euc4ToEuc2Prod z).2‖ • vh) := by rw [hps2]; exact congrArg (fun x => s • vh + t • x) hz2
        _ = (s + t * ‖(euc4ToEuc2Prod z).2‖) • vh := by rw [add_smul, mul_smul]
    have hpos1 : 0 ≤ s + t * ‖(euc4ToEuc2Prod z).1‖ := by nlinarith only [hs, ht, hu0]
    have hpos2 : 0 ≤ s + t * ‖(euc4ToEuc2Prod z).2‖ := by nlinarith only [hs, ht, hv0]
    refine ⟨?_, ?_, ?_⟩
    · rw [hw1, norm_smul, huh1, mul_one, Real.norm_eq_abs, abs_of_nonneg hpos1]
      nlinarith only [hz.1, hrad_wide, hε_rbox, hε0, hrbox_pos, hs, ht, hst]
    · rw [hw1, norm_smul, huh1, mul_one, Real.norm_eq_abs, abs_of_nonneg hpos1]
      nlinarith only [hz.2.1, hrad_wide, hε_rbox, hε0, hrbox_pos, hs, ht, hst]
    · rw [hw2, norm_smul, hvh1, mul_one, Real.norm_eq_abs, abs_of_nonneg hpos2]
      nlinarith only [hz.2.2.2, hε_rbox, hε0, hrbox_pos, hs, ht, hst]
  -- Exact Taylor remainder for `G z` at `projS z`.
  have hG_taylor : ∀ z ∈ U_wide,
      ‖G z - (‖(euc4ToEuc2Prod z).1‖ - 1) •
        fderiv ℝ G (projS z) (euc2ProdToEuc4 ((euc4ToEuc2Prod (projS z)).1, 0))‖ ≤ 4 * C₂ * ε ^ 2 := fun z hz => by
    have hge := hUwide_norm_ge z hz
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hge.1]
    have hz0 := hprojS_mem z hz
    have hseg : segment ℝ (projS z) z ⊆ K_box := hprojS_seg z hz
    have htay := taylor2_norm_le_of_fderiv2_bound (by linarith [hC2_ge1]) hUG_open hG_cd
      (hseg.trans hKbox_UG) (fun w hw => hC2_le w (hseg hw))
    have hG0 : G (projS z) = 0 := hG_zero (projS z) hz0
    have hlin : fderiv ℝ G (projS z) (z - projS z) =
        (‖(euc4ToEuc2Prod z).1‖ - 1) •
          fderiv ℝ G (projS z) (euc2ProdToEuc4 ((euc4ToEuc2Prod (projS z)).1, 0)) := by
      rw [hG_decomp (projS z) hz0 (z - projS z)]
      congr 1
      have h1 : (euc4ToEuc2Prod (z - projS z)).1 =
          (‖(euc4ToEuc2Prod z).1‖ - 1) • (euc4ToEuc2Prod (projS z)).1 := by
        have hsub : (euc4ToEuc2Prod (z - projS z)).1 = (euc4ToEuc2Prod z).1 - (euc4ToEuc2Prod (projS z)).1 := by
          exact map_sub euc4FstCLM z (projS z)
        rw [hsub]
        simp only [projS, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hu0.ne', one_smul]
      rw [h1, real_inner_smul_right, real_inner_self_eq_norm_sq, hz0.1, one_pow, mul_one]
    rw [hG0, sub_zero, hlin] at htay
    have hd := hprojS_dist z hz
    have hd2 : ‖z - projS z‖ ^ 2 ≤ (2 * ε) ^ 2 := by nlinarith only [hd, norm_nonneg (z - projS z), hε0]
    calc ‖G z - (‖(euc4ToEuc2Prod z).1‖ - 1) • fderiv ℝ G (projS z) (euc2ProdToEuc4 ((euc4ToEuc2Prod (projS z)).1, 0))‖
        ≤ C₂ * ‖z - projS z‖ ^ 2 := htay
      _ ≤ C₂ * (2 * ε) ^ 2 := mul_le_mul_of_nonneg_left hd2 (by linarith [hC2_ge1])
      _ = 4 * C₂ * ε ^ 2 := by ring
  -- Uniform bound `‖G z‖ ≤ 2 * M_g * δ` on `K_sh`.
  have hG_Ksh : ∀ z ∈ K_sh, ‖G z‖ ≤ 4 * M_g * δ := fun z hz => by
    have hzw : z ∈ U_wide := hUsh_Uwide (hKsh_Ush hz)
    have hz0 : projS z ∈ S_seam := hprojS_mem z hzw
    have hlin_bd : ‖(‖(euc4ToEuc2Prod z).1‖ - 1) •
        fderiv ℝ G (projS z) (euc2ProdToEuc4 ((euc4ToEuc2Prod (projS z)).1, 0))‖ ≤ 3 * M_g * δ := by
      rw [norm_smul, Real.norm_eq_abs]
      have habs : |‖(euc4ToEuc2Prod z).1‖ - 1| ≤ 3 * δ := by
        rw [abs_le]; exact ⟨by nlinarith only [hz.1, hδ0, ha0], by nlinarith only [hz.2.1, hδ0, ha1]⟩
      have hfd : ‖fderiv ℝ G (projS z) (euc2ProdToEuc4 ((euc4ToEuc2Prod (projS z)).1, 0))‖ ≤ M_g := by
        calc ‖fderiv ℝ G (projS z) (euc2ProdToEuc4 ((euc4ToEuc2Prod (projS z)).1, 0))‖
            ≤ ‖fderiv ℝ G (projS z)‖ * ‖euc2ProdToEuc4 ((euc4ToEuc2Prod (projS z)).1, 0)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ G (projS z)‖ * 1 := by rw [norm_euc2ProdToEuc4_fst, hz0.1]
          _ ≤ M_g := by rw [mul_one]; exact hMg_le _ (hS_Kbox hz0)
      nlinarith only [habs, hfd, abs_nonneg (‖(euc4ToEuc2Prod z).1‖ - 1), hMg_ge1, hδ0]
    have htay := hG_taylor z hzw
    have htri := norm_add_le
      (G z - (‖(euc4ToEuc2Prod z).1‖ - 1) • fderiv ℝ G (projS z) (euc2ProdToEuc4 ((euc4ToEuc2Prod (projS z)).1, 0)))
      ((‖(euc4ToEuc2Prod z).1‖ - 1) • fderiv ℝ G (projS z) (euc2ProdToEuc4 ((euc4ToEuc2Prod (projS z)).1, 0)))
    rw [sub_add_cancel] at htri
    linarith [htri, htay, hlin_bd, h4C2ε]
  -- Step 6: `ContDiffOn ℝ ∞ M_seam U_wide` and exact `fderiv ℝ M_seam`.
  have hM_cd_wide : ContDiffOn ℝ ∞ M_seam U_wide := by
    have hEq : M_seam = fun z => z + (1 - Real.smoothTransition ((‖(euc4ToEuc2Prod z).1‖ - (1 + a_sh * δ)) / δ)) • G z :=
      funext hM_eq
    rw [hEq]
    have hβ_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => 1 - Real.smoothTransition ((‖(euc4ToEuc2Prod z).1‖ - (1 + a_sh * δ)) / δ)) U_wide := by
      intro z hz
      have hu_ne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp (by linarith [(hUwide_norm_ge z hz).1])
      have hn : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) z :=
        (contDiffAt_norm ℝ hu_ne).comp z euc4FstCLM.contDiff.contDiffAt
      have ht : ContDiffAt ℝ ∞ (fun w : Euc4 => (‖(euc4ToEuc2Prod w).1‖ - (1 + a_sh * δ)) / δ) z :=
        (hn.sub contDiffAt_const).div_const δ
      exact (contDiffAt_const.sub ((Real.smoothTransition.contDiff.contDiffAt).comp z ht)).contDiffWithinAt
    exact contDiffOn_id.add (hβ_cd.smul (hG_cd.mono (hUwide_Kbox.trans hKbox_UG)))
  have hM_fderiv : ∀ z ∈ U_wide, ∀ h : Euc4,
      let t := (‖(euc4ToEuc2Prod z).1‖ - (1 + a_sh * δ)) / δ
      let uh := (euc4ToEuc2Prod (projS z)).1
      fderiv ℝ M_seam z h = h + (1 - Real.smoothTransition t) • fderiv ℝ G z h -
        (deriv Real.smoothTransition t / δ * inner ℝ uh (euc4ToEuc2Prod h).1) • G z := fun z hz h => by
    have hge := hUwide_norm_ge z hz
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hge.1]
    have hu_ne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp hu0.ne'
    let t := (‖(euc4ToEuc2Prod z).1‖ - (1 + a_sh * δ)) / δ
    let uh := (euc4ToEuc2Prod (projS z)).1
    have huh_eq : uh = ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1 := by
      simp [uh, projS, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hn : HasFDerivAt (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖)
        ((innerSL ℝ uh).comp euc4FstCLM) z := by
      have h1 : HasFDerivAt (fun x : Euc2 => ‖x‖) (innerSL ℝ uh) (euc4ToEuc2Prod z).1 := by
        rw [huh_eq]; exact hasFDerivAt_norm_euc2 hu_ne
      exact h1.comp z euc4FstCLM.hasFDerivAt
    have ht_fd : HasFDerivAt (fun w : Euc4 => (‖(euc4ToEuc2Prod w).1‖ - (1 + a_sh * δ)) / δ)
        (δ⁻¹ • ((innerSL ℝ uh).comp euc4FstCLM)) z := by
      have h := (hn.sub_const (1 + a_sh * δ)).mul_const δ⁻¹
      refine h.congr_fderiv ?_
      · ext x; simp
    have hχ_d : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
      ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) t).hasDerivAt
    have hβ_fd : HasFDerivAt (fun w : Euc4 => 1 - Real.smoothTransition ((‖(euc4ToEuc2Prod w).1‖ - (1 + a_sh * δ)) / δ))
        (-(deriv Real.smoothTransition t / δ) • ((innerSL ℝ uh).comp euc4FstCLM)) z := by
      have h1 := hχ_d.comp_hasFDerivAt z ht_fd
      have h2 := (hasFDerivAt_const (1 : ℝ) z).sub h1
      refine h2.congr_fderiv ?_
      ext x; simp [div_eq_mul_inv]; ring
    have hG_fd : HasFDerivAt G (fderiv ℝ G z) z :=
      ((hG_cd.contDiffAt (hUG_open.mem_nhds (hKbox_UG (hUwide_Kbox hz)))).differentiableAt (by simp)).hasFDerivAt
    have htot := (hasFDerivAt_id z).add (hβ_fd.smul hG_fd)
    have hEq_fn : M_seam = id + (fun w => 1 - Real.smoothTransition ((‖(euc4ToEuc2Prod w).1‖ - (1 + a_sh * δ)) / δ)) • G :=
      funext hM_eq
    rw [hEq_fn, htot.fderiv]
    simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.id_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, euc4FstCLM_apply', innerSL_apply_apply,
      smul_eq_mul]
    dsimp only [t, uh]
    rw [neg_mul, neg_smul, ← sub_eq_add_neg, ← add_sub_assoc]
  -- Step 7: Unified derivative approximation `hDM_approx` on `U_wide`.
  have hDM_approx : ∀ z ∈ U_wide, ∀ z₁ ∈ U_wide, ‖z - z₁‖ ≤ ε / 8 → ∀ h : Euc4,
      let t := (‖(euc4ToEuc2Prod z).1‖ - (1 + a_sh * δ)) / δ
      let α := 1 - Real.smoothTransition t - (t + a_sh) * deriv Real.smoothTransition t
      let uh₁ := (euc4ToEuc2Prod (projS z₁)).1
      ‖fderiv ℝ M_seam z h -
        (h + (α * inner ℝ uh₁ (euc4ToEuc2Prod h).1) •
          fderiv ℝ G (projS z₁) (euc2ProdToEuc4 (uh₁, 0)))‖ ≤ C_tot * ε * ‖h‖ := fun z hz z₁ hz₁ hdist h => by
    let t := (‖(euc4ToEuc2Prod z).1‖ - (1 + a_sh * δ)) / δ
    let α := 1 - Real.smoothTransition t - (t + a_sh) * deriv Real.smoothTransition t
    let z₀ := projS z
    let uh := (euc4ToEuc2Prod z₀).1
    let z₁₀ := projS z₁
    let uh₁ := (euc4ToEuc2Prod z₁₀).1
    have hz₀ : z₀ ∈ S_seam := hprojS_mem z hz
    have hz₁₀ : z₁₀ ∈ S_seam := hprojS_mem z₁ hz₁
    let w₀ : Euc4 := fderiv ℝ G z₀ (euc2ProdToEuc4 (uh, 0))
    let w₁ : Euc4 := fderiv ℝ G z₁₀ (euc2ProdToEuc4 (uh₁, 0))
    -- Part A: Compare `fderiv M_seam z h` with `h + (α * inner uh h_u) • w₀`.
    have hA : ‖fderiv ℝ M_seam z h - (h + (α * inner ℝ uh (euc4ToEuc2Prod h).1) • w₀)‖ ≤
        (2 * C₂ + 4 * M_χ * C₂ / κ_δ) * ε * ‖h‖ := by
      have hfd := hM_fderiv z hz h
      have hdecomp : fderiv ℝ M_seam z h - (h + (α * inner ℝ uh (euc4ToEuc2Prod h).1) • w₀) =
          (1 - Real.smoothTransition t) • (fderiv ℝ G z h - fderiv ℝ G z₀ h) -
          (deriv Real.smoothTransition t / δ * inner ℝ uh (euc4ToEuc2Prod h).1) •
            (G z - (‖(euc4ToEuc2Prod z).1‖ - 1) • w₀) := by
        rw [hfd, hG_decomp z₀ hz₀ h]
        have hEq1 : (deriv Real.smoothTransition t / δ * inner ℝ uh (euc4ToEuc2Prod h).1) *
            (‖(euc4ToEuc2Prod z).1‖ - 1) =
            (t + a_sh) * deriv Real.smoothTransition t * inner ℝ uh (euc4ToEuc2Prod h).1 := by
          dsimp only [t]; field_simp [hδ0.ne']; ring
        change h + (1 - Real.smoothTransition t) • fderiv ℝ G z h -
          (deriv Real.smoothTransition t / δ * inner ℝ uh (euc4ToEuc2Prod h).1) • G z -
          (h + (α * inner ℝ uh (euc4ToEuc2Prod h).1) • w₀) =
          (1 - Real.smoothTransition t) • (fderiv ℝ G z h - inner ℝ uh (euc4ToEuc2Prod h).1 • w₀) -
          (deriv Real.smoothTransition t / δ * inner ℝ uh (euc4ToEuc2Prod h).1) •
            (G z - (‖(euc4ToEuc2Prod z).1‖ - 1) • w₀)
        simp only [smul_sub, smul_smul, hEq1]
        rw [show (α * inner ℝ uh (euc4ToEuc2Prod h).1) • w₀ =
            ((1 - Real.smoothTransition t) * inner ℝ uh (euc4ToEuc2Prod h).1) • w₀ -
            ((t + a_sh) * deriv Real.smoothTransition t * inner ℝ uh (euc4ToEuc2Prod h).1) • w₀ by
          dsimp only [α]; rw [sub_mul, sub_smul]]
        abel
      rw [hdecomp]
      -- Bound Term 1
      have hseg := hprojS_seg z hz
      have hDG_diff : ‖fderiv ℝ G z - fderiv ℝ G z₀‖ ≤ 2 * C₂ * ε := by
        have hmv := mvt_fderiv_sub_le_of_fderiv2_bound hUG_open hG_cd (hseg.trans hKbox_UG)
          (fun w hw => hC2_le w (hseg hw))
        exact hmv.trans (by nlinarith only [hprojS_dist z hz, hC2_ge1])
      have hT1 : ‖(1 - Real.smoothTransition t) • (fderiv ℝ G z h - fderiv ℝ G z₀ h)‖ ≤ 2 * C₂ * ε * ‖h‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [Real.smoothTransition.le_one t])]
        have h1 : 1 - Real.smoothTransition t ≤ 1 := by linarith [Real.smoothTransition.nonneg t]
        have h2 : ‖fderiv ℝ G z h - fderiv ℝ G z₀ h‖ ≤ 2 * C₂ * ε * ‖h‖ := by
          change ‖(fderiv ℝ G z - fderiv ℝ G z₀) h‖ ≤ _
          exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hDG_diff (norm_nonneg h))
        nlinarith only [h1, h2, norm_nonneg (fderiv ℝ G z h - fderiv ℝ G z₀ h)]
      -- Bound Term 2
      have hT2 : ‖(deriv Real.smoothTransition t / δ * inner ℝ uh (euc4ToEuc2Prod h).1) •
          (G z - (‖(euc4ToEuc2Prod z).1‖ - 1) • w₀)‖ ≤ (4 * M_χ * C₂ / κ_δ) * ε * ‖h‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div,
          abs_of_nonneg (hMχ_le t).1, abs_of_pos hδ0]
        have hcs : |inner ℝ uh (euc4ToEuc2Prod h).1| ≤ ‖h‖ := by
          calc |inner ℝ uh (euc4ToEuc2Prod h).1| ≤ ‖uh‖ * ‖(euc4ToEuc2Prod h).1‖ := abs_real_inner_le_norm _ _
            _ = ‖(euc4ToEuc2Prod h).1‖ := by rw [hz₀.1, one_mul]
            _ ≤ ‖h‖ := norm_euc4Fst_le h
        have hfac : deriv Real.smoothTransition t / δ * |inner ℝ uh (euc4ToEuc2Prod h).1| ≤ M_χ / δ * ‖h‖ := by
          have h1 : deriv Real.smoothTransition t / δ ≤ M_χ / δ := div_le_div_of_nonneg_right (hMχ_le t).2 hδ0.le
          exact mul_le_mul h1 hcs (abs_nonneg _) (by positivity)
        have htay := hG_taylor z hz
        have hprod := mul_le_mul hfac htay (norm_nonneg _) (by positivity)
        have hEq2 : M_χ / δ * ‖h‖ * (4 * C₂ * ε ^ 2) = 4 * M_χ * C₂ / κ_δ * ε * ‖h‖ := by
          dsimp only [δ]; field_simp [hκδ_pos.ne', hε0.ne']
        linarith [hprod, hEq2]
      exact (norm_sub_le _ _).trans (by linarith [hT1, hT2])
    -- Part B: Compare `(α * inner uh h_u) • w₀` with `(α * inner uh₁ h_u) • w₁`.
    have hB : ‖(α * inner ℝ uh (euc4ToEuc2Prod h).1) • w₀ - (α * inner ℝ uh₁ (euc4ToEuc2Prod h).1) • w₁‖ ≤
        2 * (1 + 2 * M_χ) * (C₂ + M_g) * ε * ‖h‖ := by
      have hα_bd : |α| ≤ 1 + 2 * M_χ := by
        dsimp only [α]
        by_cases ht0 : t ≤ 0
        · rw [Real.smoothTransition.zero_of_nonpos ht0, deriv_smoothTransition_eq_zero_of_nonpos ht0]
          simp; linarith [hMχ_nn]
        · by_cases ht1 : 1 ≤ t
          · rw [Real.smoothTransition.one_of_one_le ht1, deriv_smoothTransition_eq_zero_of_one_le ht1]
            simp; linarith [hMχ_nn]
          · push Not at ht0 ht1
            rw [abs_le]
            have hχ := Real.smoothTransition.le_one t
            have hχ0 := Real.smoothTransition.nonneg t
            have hd := hMχ_le t
            constructor <;> nlinarith only [ht0, ht1, ha0, ha1, hχ, hχ0, hd.1, hd.2, hMχ_nn]
      have hge := hUwide_norm_ge z hz
      have hge1 := hUwide_norm_ge z₁ hz₁
      have hu_diff : ‖uh - uh₁‖ ≤ ε / 2 := by
        have huh_d : uh = ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1 := by
          simp [uh, z₀, projS, euc4ToEuc2Prod_euc2ProdToEuc4]
        have huh1_d : uh₁ = ‖(euc4ToEuc2Prod z₁).1‖⁻¹ • (euc4ToEuc2Prod z₁).1 := by
          simp [uh₁, z₁₀, projS, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [huh_d, huh1_d]
        have h1 := norm_unit_sub_le (x := (euc4ToEuc2Prod z).1) (y := (euc4ToEuc2Prod z₁).1) hge.1 hge1.1
        have h2 : ‖(euc4ToEuc2Prod z).1 - (euc4ToEuc2Prod z₁).1‖ ≤ ‖z - z₁‖ := by
          rw [show (euc4ToEuc2Prod z).1 - (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod (z - z₁)).1 from
            (map_sub euc4FstCLM z z₁).symm]
          exact norm_euc4Fst_le _
        linarith only [h1, h2, hdist]
      have hv_diff : ‖(euc4ToEuc2Prod z₀).2 - (euc4ToEuc2Prod z₁₀).2‖ ≤ ε / 2 := by
        have hv_d : (euc4ToEuc2Prod z₀).2 = ‖(euc4ToEuc2Prod z).2‖⁻¹ • (euc4ToEuc2Prod z).2 := by
          simp [z₀, projS, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hv1_d : (euc4ToEuc2Prod z₁₀).2 = ‖(euc4ToEuc2Prod z₁).2‖⁻¹ • (euc4ToEuc2Prod z₁).2 := by
          simp [z₁₀, projS, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hv_d, hv1_d]
        have h1 := norm_unit_sub_le (x := (euc4ToEuc2Prod z).2) (y := (euc4ToEuc2Prod z₁).2)
          (by linarith only [hge.2]) (by linarith only [hge1.2])
        have h2 : ‖(euc4ToEuc2Prod z).2 - (euc4ToEuc2Prod z₁).2‖ ≤ ‖z - z₁‖ := by
          rw [show (euc4ToEuc2Prod z).2 - (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod (z - z₁)).2 from
            (map_sub euc4SndCLM z z₁).symm]
          exact norm_euc4Snd_le _
        linarith only [h1, h2, hdist]
      have hz0_diff : ‖z₀ - z₁₀‖ ≤ ε := by
        have hEq : z₀ - z₁₀ = euc2ProdToEuc4 (uh - uh₁, (euc4ToEuc2Prod z₀).2 - (euc4ToEuc2Prod z₁₀).2) := by
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod (z₀ - z₁₀)]; congr 1
          exact Prod.ext (map_sub euc4FstCLM z₀ z₁₀) (map_sub euc4SndCLM z₀ z₁₀)
        rw [hEq]; exact (norm_euc2ProdToEuc4_le _ _).trans (by linarith)
      have hseg0 : segment ℝ z₁₀ z₀ ⊆ K_box := by
        rintro p ⟨s, r, hs, hr, hsr, rfl⟩
        have hp1 : (euc4ToEuc2Prod (s • z₁₀ + r • z₀)).1 = uh₁ + r • (uh - uh₁) := by
          change euc4FstCLM (s • z₁₀ + r • z₀) = _
          rw [map_add, map_smul, map_smul, euc4FstCLM_apply', euc4FstCLM_apply']
          have hs' : s = 1 - r := by linarith
          rw [hs']; change (1 - r) • uh₁ + r • uh = _; rw [sub_smul, one_smul, smul_sub]; abel
        have hp2 : (euc4ToEuc2Prod (s • z₁₀ + r • z₀)).2 = s • (euc4ToEuc2Prod z₁₀).2 + r • (euc4ToEuc2Prod z₀).2 := by
          change euc4SndCLM (s • z₁₀ + r • z₀) = _; rw [map_add, map_smul, map_smul]; rfl
        have hdiff_p : ‖r • (uh - uh₁)‖ ≤ ε / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]; nlinarith only [hu_diff, hsr, hs, hr, hε0, norm_nonneg (uh - uh₁)]
        refine ⟨?_, ?_, ?_⟩
        · rw [hp1]
          have hrev := norm_add_le (uh₁ + r • (uh - uh₁)) (-(r • (uh - uh₁)))
          rw [add_neg_cancel_right, norm_neg, hz₁₀.1] at hrev
          linarith only [hrev, hdiff_p, hε_rbox, hrbox_pos]
        · rw [hp1]
          have := norm_add_le uh₁ (r • (uh - uh₁))
          rw [hz₁₀.1] at this; linarith only [this, hdiff_p, hε_rbox, hrbox_pos]
        · rw [hp2]
          have := norm_add_le (s • (euc4ToEuc2Prod z₁₀).2) (r • (euc4ToEuc2Prod z₀).2)
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg hr] at this
          nlinarith only [this, hz₁₀.2, hz₀.2, hs, hr, hsr, hrbox_pos]
      have hw_diff : ‖w₀ - w₁‖ ≤ (C₂ + M_g) * ε := by
        have hEq : w₀ - w₁ = (fderiv ℝ G z₀ - fderiv ℝ G z₁₀) (euc2ProdToEuc4 (uh, 0)) +
            fderiv ℝ G z₁₀ (euc2ProdToEuc4 (uh - uh₁, 0)) := by
          dsimp only [w₀, w₁]
          rw [FunLike.coe_sub, Pi.sub_apply]
          have hsub : euc2ProdToEuc4 (uh - uh₁, 0) = euc2ProdToEuc4 (uh, 0) - euc2ProdToEuc4 (uh₁, 0) := by
            change euc2ProdToEuc4CLM (uh - uh₁, 0) = euc2ProdToEuc4CLM (uh, 0) - euc2ProdToEuc4CLM (uh₁, 0)
            rw [← map_sub]; congr 1; ext <;> simp
          rw [hsub, map_sub]; abel
        rw [hEq]
        have h1 : ‖(fderiv ℝ G z₀ - fderiv ℝ G z₁₀) (euc2ProdToEuc4 (uh, 0))‖ ≤ C₂ * ε := by
          have hmv := mvt_fderiv_sub_le_of_fderiv2_bound hUG_open hG_cd (hseg0.trans hKbox_UG)
            (fun w hw => hC2_le w (hseg0 hw))
          calc ‖(fderiv ℝ G z₀ - fderiv ℝ G z₁₀) (euc2ProdToEuc4 (uh, 0))‖
              ≤ ‖fderiv ℝ G z₀ - fderiv ℝ G z₁₀‖ * ‖euc2ProdToEuc4 (uh, 0)‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ G z₀ - fderiv ℝ G z₁₀‖ * 1 := by rw [norm_euc2ProdToEuc4_fst, hz₀.1]
            _ ≤ C₂ * ‖z₀ - z₁₀‖ := by rw [mul_one]; exact hmv
            _ ≤ C₂ * ε := mul_le_mul_of_nonneg_left hz0_diff (by linarith [hC2_ge1])
        have h2 : ‖fderiv ℝ G z₁₀ (euc2ProdToEuc4 (uh - uh₁, 0))‖ ≤ M_g * (ε / 2) := by
          calc ‖fderiv ℝ G z₁₀ (euc2ProdToEuc4 (uh - uh₁, 0))‖
              ≤ ‖fderiv ℝ G z₁₀‖ * ‖euc2ProdToEuc4 (uh - uh₁, 0)‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ G z₁₀‖ * ‖uh - uh₁‖ := by rw [norm_euc2ProdToEuc4_fst]
            _ ≤ M_g * (ε / 2) := mul_le_mul (hMg_le _ (hS_Kbox hz₁₀)) hu_diff (norm_nonneg _) (by linarith [hMg_ge1])
        exact (norm_add_le _ _).trans (by nlinarith only [h1, h2, hMg_ge1, hε0])
      have hw0_bd : ‖w₀‖ ≤ M_g := by
        calc ‖w₀‖ ≤ ‖fderiv ℝ G z₀‖ * ‖euc2ProdToEuc4 (uh, 0)‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ G z₀‖ * 1 := by rw [norm_euc2ProdToEuc4_fst, hz₀.1]
          _ ≤ M_g := by rw [mul_one]; exact hMg_le _ (hS_Kbox hz₀)
      have hEq : (α * inner ℝ uh (euc4ToEuc2Prod h).1) • w₀ - (α * inner ℝ uh₁ (euc4ToEuc2Prod h).1) • w₁ =
          (α * inner ℝ (uh - uh₁) (euc4ToEuc2Prod h).1) • w₀ + (α * inner ℝ uh₁ (euc4ToEuc2Prod h).1) • (w₀ - w₁) := by
        rw [inner_sub_left, mul_sub, sub_smul, smul_sub]; abel
      rw [hEq]
      have hB1 : ‖(α * inner ℝ (uh - uh₁) (euc4ToEuc2Prod h).1) • w₀‖ ≤ (1 + 2 * M_χ) * (ε / 2) * M_g * ‖h‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have hcs : |inner ℝ (uh - uh₁) (euc4ToEuc2Prod h).1| ≤ (ε / 2) * ‖h‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul hu_diff (norm_euc4Fst_le h) (norm_nonneg _) (by linarith))
        have h1 : |α| * |inner ℝ (uh - uh₁) (euc4ToEuc2Prod h).1| ≤ (1 + 2 * M_χ) * ((ε / 2) * ‖h‖) :=
          mul_le_mul hα_bd hcs (abs_nonneg _) (by linarith [hMχ_nn])
        have h2 := mul_le_mul h1 hw0_bd (norm_nonneg _) (by positivity)
        linarith
      have hB2 : ‖(α * inner ℝ uh₁ (euc4ToEuc2Prod h).1) • (w₀ - w₁)‖ ≤ (1 + 2 * M_χ) * (C₂ + M_g) * ε * ‖h‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have hcs : |inner ℝ uh₁ (euc4ToEuc2Prod h).1| ≤ ‖h‖ := by
          calc |inner ℝ uh₁ (euc4ToEuc2Prod h).1| ≤ ‖uh₁‖ * ‖(euc4ToEuc2Prod h).1‖ := abs_real_inner_le_norm _ _
            _ = ‖(euc4ToEuc2Prod h).1‖ := by rw [hz₁₀.1, one_mul]
            _ ≤ ‖h‖ := norm_euc4Fst_le h
        have h1 : |α| * |inner ℝ uh₁ (euc4ToEuc2Prod h).1| ≤ (1 + 2 * M_χ) * ‖h‖ :=
          mul_le_mul hα_bd hcs (abs_nonneg _) (by linarith [hMχ_nn])
        have h2 := mul_le_mul h1 hw_diff (norm_nonneg _) (by positivity)
        linarith
      have hBsum : (1 + 2 * M_χ) * (ε / 2) * M_g * ‖h‖ + (1 + 2 * M_χ) * (C₂ + M_g) * ε * ‖h‖ ≤
          2 * (1 + 2 * M_χ) * (C₂ + M_g) * ε * ‖h‖ := by
        have hfac : 0 ≤ (1 + 2 * M_χ) * ε * ‖h‖ := by positivity
        have hlin : (1 / 2 : ℝ) * M_g + (C₂ + M_g) ≤ 2 * (C₂ + M_g) := by linarith only [hMg_ge1, hC2_ge1]
        have hmul := mul_le_mul_of_nonneg_left hlin hfac
        linarith only [hmul]
      exact (norm_add_le _ _).trans (by linarith only [hB1, hB2, hBsum])
    have htri : fderiv ℝ M_seam z h - (h + (α * inner ℝ uh₁ (euc4ToEuc2Prod h).1) • w₁) =
        (fderiv ℝ M_seam z h - (h + (α * inner ℝ uh (euc4ToEuc2Prod h).1) • w₀)) +
        ((α * inner ℝ uh (euc4ToEuc2Prod h).1) • w₀ - (α * inner ℝ uh₁ (euc4ToEuc2Prod h).1) • w₁) := by abel
    change ‖fderiv ℝ M_seam z h - (h + (α * inner ℝ uh₁ (euc4ToEuc2Prod h).1) • w₁)‖ ≤ _
    rw [htri]
    have hsum := (norm_add_le _ _).trans (add_le_add hA hB)
    dsimp only [C_tot]
    linarith [hsum]
  -- Step 8: Unified 4-point triangular vanishing lemma (gives BOTH bijective `fderiv` and global `InjOn`).
  have h_four_point_zero : ∀ z₁ ∈ U_wide, ∀ p₁ p₂ p₃ p₄ : Euc4,
      p₁ ∈ U_wide → ‖p₁ - z₁‖ ≤ ε / 8 →
      p₂ ∈ U_wide → ‖p₂ - z₁‖ ≤ ε / 8 →
      p₃ ∈ U_wide → ‖p₃ - z₁‖ ≤ ε / 8 →
      p₄ ∈ U_wide → ‖p₄ - z₁‖ ≤ ε / 8 →
      ∀ h : Euc4,
      let uh₁ := (euc4ToEuc2Prod (projS z₁)).1
      inner ℝ uh₁ (euc4ToEuc2Prod (fderiv ℝ M_seam p₁ h)).1 = 0 →
      inner ℝ (perp2D uh₁) (euc4ToEuc2Prod (fderiv ℝ M_seam p₂ h)).1 = 0 →
      (euc4ToEuc2Prod (fderiv ℝ M_seam p₃ h)).2 0 = 0 →
      (euc4ToEuc2Prod (fderiv ℝ M_seam p₄ h)).2 1 = 0 →
      h = 0 := by
    intro z₁ hz₁ p₁ p₂ p₃ p₄ hp₁ hd₁ hp₂ hd₂ hp₃ hd₃ hp₄ hd₄ h uh₁ h01 h02 h03 h04
    let z₁₀ := projS z₁
    have hz₁₀ : z₁₀ ∈ S_seam := hprojS_mem z₁ hz₁
    let w₁ : Euc4 := fderiv ℝ G z₁₀ (euc2ProdToEuc4 (uh₁, 0))
    have hw₁_bd : ‖w₁‖ ≤ M_g := by
      calc ‖w₁‖ ≤ ‖fderiv ℝ G z₁₀‖ * ‖euc2ProdToEuc4 (uh₁, 0)‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ G z₁₀‖ * 1 := by rw [norm_euc2ProdToEuc4_fst, hz₁₀.1]
        _ ≤ M_g := by rw [mul_one]; exact hMg_le _ (hS_Kbox hz₁₀)
    let αFn : Euc4 → ℝ := fun p =>
      let t := (‖(euc4ToEuc2Prod p).1‖ - (1 + a_sh * δ)) / δ
      1 - Real.smoothTransition t - (t + a_sh) * deriv Real.smoothTransition t
    have hα_props : ∀ p : Euc4, αFn p ≤ 1 ∧ |αFn p| ≤ 1 + 2 * M_χ := fun p => by
      dsimp only [αFn]
      set t := (‖(euc4ToEuc2Prod p).1‖ - (1 + a_sh * δ)) / δ
      by_cases ht0 : t ≤ 0
      · rw [Real.smoothTransition.zero_of_nonpos ht0, deriv_smoothTransition_eq_zero_of_nonpos ht0]
        simp; linarith [hMχ_nn]
      · by_cases ht1 : 1 ≤ t
        · rw [Real.smoothTransition.one_of_one_le ht1, deriv_smoothTransition_eq_zero_of_one_le ht1]
          simp; linarith [hMχ_nn]
        · push Not at ht0 ht1
          have hχ := Real.smoothTransition.le_one t
          have hχ0 := Real.smoothTransition.nonneg t
          have hd := hMχ_le t
          refine ⟨by nlinarith only [ht0, ht1, ha0, ha1, hχ, hχ0, hd.1, hd.2],
            abs_le.mpr ⟨by nlinarith only [ht0, ht1, ha0, ha1, hχ, hχ0, hd.1, hd.2, hMχ_nn],
              by nlinarith only [ht0, ht1, ha0, ha1, hχ, hχ0, hd.1, hd.2, hMχ_nn]⟩⟩
    let ρ : ℝ := C_tot * ε
    have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; positivity
    -- Coordinate 1 (radial at `p₁`): `|⟨uh₁, h_u⟩| ≤ (ρ / c_lo) * ‖h‖`.
    have hc1 : |inner ℝ uh₁ (euc4ToEuc2Prod h).1| ≤ ρ / c_lo * ‖h‖ := by
      let L₁ : Euc4 := h + (αFn p₁ * inner ℝ uh₁ (euc4ToEuc2Prod h).1) • w₁
      have hdiff1 : ‖fderiv ℝ M_seam p₁ h - L₁‖ ≤ ρ * ‖h‖ := hDM_approx p₁ hp₁ z₁ hz₁ hd₁ h
      have hL1_bd : |inner ℝ uh₁ (euc4ToEuc2Prod L₁).1| ≤ ρ * ‖h‖ := by
        have hEq : inner ℝ uh₁ (euc4ToEuc2Prod L₁).1 =
            -(inner ℝ uh₁ (euc4ToEuc2Prod (fderiv ℝ M_seam p₁ h - L₁)).1) := by
          have hsub : (euc4ToEuc2Prod (fderiv ℝ M_seam p₁ h - L₁)).1 =
              (euc4ToEuc2Prod (fderiv ℝ M_seam p₁ h)).1 - (euc4ToEuc2Prod L₁).1 :=
            map_sub euc4FstCLM _ _
          rw [hsub, inner_sub_right, h01]; ring
        rw [hEq, abs_neg]
        calc |inner ℝ uh₁ (euc4ToEuc2Prod (fderiv ℝ M_seam p₁ h - L₁)).1|
            ≤ ‖uh₁‖ * ‖(euc4ToEuc2Prod (fderiv ℝ M_seam p₁ h - L₁)).1‖ := abs_real_inner_le_norm _ _
          _ = ‖(euc4ToEuc2Prod (fderiv ℝ M_seam p₁ h - L₁)).1‖ := by rw [hz₁₀.1, one_mul]
          _ ≤ ‖fderiv ℝ M_seam p₁ h - L₁‖ := norm_euc4Fst_le _
          _ ≤ ρ * ‖h‖ := hdiff1
      have hw1_rad : inner ℝ uh₁ (euc4ToEuc2Prod w₁).1 = Λ * cFn z₁₀ - 1 := by
        have hEq := hG_drad_eq z₁₀ hz₁₀
        change inner ℝ uh₁ (euc4FstCLM w₁) = _
        dsimp only [w₁]; rw [hEq, map_sub, map_smul, inner_sub_right, real_inner_smul_right]
        simp only [euc4FstCLM_apply', euc4ToEuc2Prod_euc2ProdToEuc4]
        change Λ * cFn z₁₀ - inner ℝ (euc4ToEuc2Prod z₁₀).1 (euc4ToEuc2Prod z₁₀).1 = Λ * cFn z₁₀ - 1
        rw [real_inner_self_eq_norm_sq, hz₁₀.1, one_pow]
      have hL1_eq : inner ℝ uh₁ (euc4ToEuc2Prod L₁).1 =
          (1 + αFn p₁ * (Λ * cFn z₁₀ - 1)) * inner ℝ uh₁ (euc4ToEuc2Prod h).1 := by
        change inner ℝ uh₁ (euc4FstCLM (h + (αFn p₁ * inner ℝ uh₁ (euc4ToEuc2Prod h).1) • w₁)) = _
        rw [map_add, map_smul, inner_add_right, real_inner_smul_right, euc4FstCLM_apply', euc4FstCLM_apply', hw1_rad]
        ring
      have hF_ge : c_lo ≤ 1 + αFn p₁ * (Λ * cFn z₁₀ - 1) := by
        have hcb := hc_bounds z₁₀ hz₁₀
        have hΛc_lo : c_lo ≤ Λ * cFn z₁₀ := mul_le_mul_of_nonneg_left hcb.1 hΛ0.le
        have hΛc_hi : Λ * cFn z₁₀ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hcb.2 hΛ0.le).trans hΛ_cmax
        have hα1 := (hα_props p₁).1
        nlinarith only [hΛc_lo, hΛc_hi, hα1]
      rw [hL1_eq, abs_mul, abs_of_pos (lt_of_lt_of_le hclo_pos hF_ge)] at hL1_bd
      have hmul : c_lo * |inner ℝ uh₁ (euc4ToEuc2Prod h).1| ≤ ρ * ‖h‖ :=
        (mul_le_mul_of_nonneg_right hF_ge (abs_nonneg _)).trans hL1_bd
      rw [show ρ / c_lo * ‖h‖ = ρ * ‖h‖ / c_lo by ring, le_div_iff₀ hclo_pos]
      linarith only [hmul]
    -- Coordinate 2 (tangential at `p₂`): `|⟨perp2D uh₁, h_u⟩| ≤ K_dec * ρ * ‖h‖`.
    have hc2 : |inner ℝ (perp2D uh₁) (euc4ToEuc2Prod h).1| ≤ K_dec * ρ * ‖h‖ := by
      let L₂ : Euc4 := h + (αFn p₂ * inner ℝ uh₁ (euc4ToEuc2Prod h).1) • w₁
      have hdiff2 : ‖fderiv ℝ M_seam p₂ h - L₂‖ ≤ ρ * ‖h‖ := hDM_approx p₂ hp₂ z₁ hz₁ hd₂ h
      have hL2_bd : |inner ℝ (perp2D uh₁) (euc4ToEuc2Prod L₂).1| ≤ ρ * ‖h‖ := by
        have hEq : inner ℝ (perp2D uh₁) (euc4ToEuc2Prod L₂).1 =
            -(inner ℝ (perp2D uh₁) (euc4ToEuc2Prod (fderiv ℝ M_seam p₂ h - L₂)).1) := by
          have hsub : (euc4ToEuc2Prod (fderiv ℝ M_seam p₂ h - L₂)).1 =
              (euc4ToEuc2Prod (fderiv ℝ M_seam p₂ h)).1 - (euc4ToEuc2Prod L₂).1 :=
            map_sub euc4FstCLM _ _
          rw [hsub, inner_sub_right, h02]; ring
        rw [hEq, abs_neg]
        calc |inner ℝ (perp2D uh₁) (euc4ToEuc2Prod (fderiv ℝ M_seam p₂ h - L₂)).1|
            ≤ ‖perp2D uh₁‖ * ‖(euc4ToEuc2Prod (fderiv ℝ M_seam p₂ h - L₂)).1‖ := abs_real_inner_le_norm _ _
          _ = ‖(euc4ToEuc2Prod (fderiv ℝ M_seam p₂ h - L₂)).1‖ := by rw [norm_perp2D, hz₁₀.1, one_mul]
          _ ≤ ‖fderiv ℝ M_seam p₂ h - L₂‖ := norm_euc4Fst_le _
          _ ≤ ρ * ‖h‖ := hdiff2
      have hL2_eq : inner ℝ (perp2D uh₁) (euc4ToEuc2Prod h).1 =
          inner ℝ (perp2D uh₁) (euc4ToEuc2Prod L₂).1 -
          (αFn p₂ * inner ℝ uh₁ (euc4ToEuc2Prod h).1) * inner ℝ (perp2D uh₁) (euc4ToEuc2Prod w₁).1 := by
        change _ = inner ℝ (perp2D uh₁) (euc4FstCLM (h + (αFn p₂ * inner ℝ uh₁ (euc4ToEuc2Prod h).1) • w₁)) - _
        rw [map_add, map_smul, inner_add_right, real_inner_smul_right, euc4FstCLM_apply', euc4FstCLM_apply']; ring
      have hw1_p : |inner ℝ (perp2D uh₁) (euc4ToEuc2Prod w₁).1| ≤ M_g := by
        calc |inner ℝ (perp2D uh₁) (euc4ToEuc2Prod w₁).1|
            ≤ ‖perp2D uh₁‖ * ‖(euc4ToEuc2Prod w₁).1‖ := abs_real_inner_le_norm _ _
          _ = ‖(euc4ToEuc2Prod w₁).1‖ := by rw [norm_perp2D, hz₁₀.1, one_mul]
          _ ≤ ‖w₁‖ := norm_euc4Fst_le _
          _ ≤ M_g := hw₁_bd
      rw [hL2_eq]
      have htri := abs_sub (inner ℝ (perp2D uh₁) (euc4ToEuc2Prod L₂).1)
        ((αFn p₂ * inner ℝ uh₁ (euc4ToEuc2Prod h).1) * inner ℝ (perp2D uh₁) (euc4ToEuc2Prod w₁).1)
      rw [abs_mul, abs_mul] at htri
      have hprod : |αFn p₂| * |inner ℝ uh₁ (euc4ToEuc2Prod h).1| * |inner ℝ (perp2D uh₁) (euc4ToEuc2Prod w₁).1| ≤
          ((1 + 2 * M_χ) * M_g / c_lo) * ρ * ‖h‖ := by
        have h1 := mul_le_mul (hα_props p₂).2 hc1 (abs_nonneg _) (by linarith [hMχ_nn])
        have h2 := mul_le_mul h1 hw1_p (abs_nonneg _) (by positivity)
        have hEq2 : (1 + 2 * M_χ) * (ρ / c_lo * ‖h‖) * M_g = (1 + 2 * M_χ) * M_g / c_lo * ρ * ‖h‖ := by ring
        linarith [h2, hEq2]
      dsimp only [K_dec]; linarith [htri, hL2_bd, hprod]
    -- Coordinates 3 & 4 (normal `v 0` at `p₃`, `v 1` at `p₄`): `|(h_v) i| ≤ K_dec * ρ * ‖h‖`.
    have hc_v : ∀ (p : Euc4) (i : Fin 2), p ∈ U_wide → ‖p - z₁‖ ≤ ε / 8 →
        (euc4ToEuc2Prod (fderiv ℝ M_seam p h)).2 i = 0 →
        |(euc4ToEuc2Prod h).2 i| ≤ K_dec * ρ * ‖h‖ := fun p i hp hd h0i => by
      let Lp : Euc4 := h + (αFn p * inner ℝ uh₁ (euc4ToEuc2Prod h).1) • w₁
      have hdiffp : ‖fderiv ℝ M_seam p h - Lp‖ ≤ ρ * ‖h‖ := hDM_approx p hp z₁ hz₁ hd h
      have hLp_bd : |(euc4ToEuc2Prod Lp).2 i| ≤ ρ * ‖h‖ := by
        have hEq : (euc4ToEuc2Prod Lp).2 i = -((euc4ToEuc2Prod (fderiv ℝ M_seam p h - Lp)).2 i) := by
          have hsub : (euc4ToEuc2Prod (fderiv ℝ M_seam p h - Lp)).2 =
              (euc4ToEuc2Prod (fderiv ℝ M_seam p h)).2 - (euc4ToEuc2Prod Lp).2 :=
            map_sub euc4SndCLM _ _
          rw [hsub, PiLp.sub_apply, h0i]; ring
        rw [hEq, abs_neg]
        exact ((abs_coord_le_norm_euc2 _ i).trans (norm_euc4Snd_le _)).trans hdiffp
      have hLp_eq : (euc4ToEuc2Prod h).2 i =
          (euc4ToEuc2Prod Lp).2 i - (αFn p * inner ℝ uh₁ (euc4ToEuc2Prod h).1) * (euc4ToEuc2Prod w₁).2 i := by
        have hadd : (euc4ToEuc2Prod Lp).2 =
            (euc4ToEuc2Prod h).2 + (αFn p * inner ℝ uh₁ (euc4ToEuc2Prod h).1) • (euc4ToEuc2Prod w₁).2 := by
          change euc4SndCLM (h + (αFn p * inner ℝ uh₁ (euc4ToEuc2Prod h).1) • w₁) = _
          rw [map_add, map_smul]; rfl
        rw [hadd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hw1_i : |(euc4ToEuc2Prod w₁).2 i| ≤ M_g :=
        ((abs_coord_le_norm_euc2 _ i).trans (norm_euc4Snd_le _)).trans hw₁_bd
      rw [hLp_eq]
      have htri := abs_sub ((euc4ToEuc2Prod Lp).2 i)
        ((αFn p * inner ℝ uh₁ (euc4ToEuc2Prod h).1) * (euc4ToEuc2Prod w₁).2 i)
      rw [abs_mul, abs_mul] at htri
      have hprod : |αFn p| * |inner ℝ uh₁ (euc4ToEuc2Prod h).1| * |(euc4ToEuc2Prod w₁).2 i| ≤
          ((1 + 2 * M_χ) * M_g / c_lo) * ρ * ‖h‖ := by
        have h1 := mul_le_mul (hα_props p).2 hc1 (abs_nonneg _) (by linarith [hMχ_nn])
        have h2 := mul_le_mul h1 hw1_i (abs_nonneg _) (by positivity)
        have hEq2 : (1 + 2 * M_χ) * (ρ / c_lo * ‖h‖) * M_g = (1 + 2 * M_χ) * M_g / c_lo * ρ * ‖h‖ := by ring
        linarith [h2, hEq2]
      dsimp only [K_dec]; linarith [htri, hLp_bd, hprod]
    have hc3 := hc_v p₃ 0 hp₃ hd₃ h03
    have hc4 := hc_v p₄ 1 hp₄ hd₄ h04
    have hc1' : |inner ℝ uh₁ (euc4ToEuc2Prod h).1| ≤ K_dec * ρ * ‖h‖ := by
      have h1 : ρ / c_lo * ‖h‖ = (1 / c_lo) * (ρ * ‖h‖) := by ring
      have h2 : (1 / c_lo) * (ρ * ‖h‖) ≤ K_dec * (ρ * ‖h‖) :=
        mul_le_mul_of_nonneg_right hKdec_clo (mul_nonneg hρ0 (norm_nonneg h))
      linarith [hc1, h1, h2]
    have h4sq : ‖h‖ ^ 2 ≤ 4 * (K_dec * ρ) ^ 2 * ‖h‖ ^ 2 := by
      have hnorm : ‖h‖ ^ 2 = (inner ℝ uh₁ (euc4ToEuc2Prod h).1) ^ 2 +
          (inner ℝ (perp2D uh₁) (euc4ToEuc2Prod h).1) ^ 2 +
          ((euc4ToEuc2Prod h).2 0) ^ 2 + ((euc4ToEuc2Prod h).2 1) ^ 2 := by
        rw [euc4_norm_sq_eq, norm_sq_euc2_decomp_unit hz₁₀.1, euc2_norm_sq_expand]; ring
      have hq1 : (inner ℝ uh₁ (euc4ToEuc2Prod h).1) ^ 2 ≤ (K_dec * ρ * ‖h‖) ^ 2 := by
        nlinarith only [hc1', abs_nonneg (inner ℝ uh₁ (euc4ToEuc2Prod h).1), sq_abs (inner ℝ uh₁ (euc4ToEuc2Prod h).1)]
      have hq2 : (inner ℝ (perp2D uh₁) (euc4ToEuc2Prod h).1) ^ 2 ≤ (K_dec * ρ * ‖h‖) ^ 2 := by
        nlinarith only [hc2, abs_nonneg (inner ℝ (perp2D uh₁) (euc4ToEuc2Prod h).1), sq_abs (inner ℝ (perp2D uh₁) (euc4ToEuc2Prod h).1)]
      have hq3 : ((euc4ToEuc2Prod h).2 0) ^ 2 ≤ (K_dec * ρ * ‖h‖) ^ 2 := by
        nlinarith only [hc3, abs_nonneg ((euc4ToEuc2Prod h).2 0), sq_abs ((euc4ToEuc2Prod h).2 0)]
      have hq4 : ((euc4ToEuc2Prod h).2 1) ^ 2 ≤ (K_dec * ρ * ‖h‖) ^ 2 := by
        nlinarith only [hc4, abs_nonneg ((euc4ToEuc2Prod h).2 1), sq_abs ((euc4ToEuc2Prod h).2 1)]
      nlinarith only [hnorm, hq1, hq2, hq3, hq4]
    have hcoeff : 4 * (K_dec * ρ) ^ 2 ≤ 1 / 4 := by
      have hnn : 0 ≤ K_dec * ρ := mul_nonneg hKdec_pos.le hρ0
      nlinarith only [hKdec_err, hnn]
    have hnorm0 : ‖h‖ ^ 2 = 0 := by nlinarith only [h4sq, hcoeff, sq_nonneg ‖h‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  -- Step 9: Assemble all 7 conclusions.
  refine ⟨hM_cd_wide.mono hUsh_Uwide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (2) Bijective `fderiv ℝ M_seam z` on `U_sh`.
    intro z hz
    have hzw : z ∈ U_wide := hUsh_Uwide hz
    have hinj : Function.Injective (fderiv ℝ M_seam z) := by
      rw [injective_iff_map_eq_zero]
      intro h hh
      apply h_four_point_zero z hzw z z z z hzw (by simp; positivity)
        hzw (by simp; positivity) hzw (by simp; positivity) hzw (by simp; positivity) h
      · simp [hh, euc4ToEuc2Prod_zero]
      · simp [hh, euc4ToEuc2Prod_zero]
      · simp [hh, euc4ToEuc2Prod_zero]
      · simp [hh, euc4ToEuc2Prod_zero]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  · -- (3) Global injectivity `Set.InjOn M_seam K_sh` via 4 calls to Rolle's theorem.
    intro z₁ hz₁ z₂ hz₂ hEq
    have hdist12 : ‖z₂ - z₁‖ ≤ 8 * M_g * δ := by
      have hdiff : z₂ - z₁ = (1 - Real.smoothTransition ((‖(euc4ToEuc2Prod z₁).1‖ - (1 + a_sh * δ)) / δ)) • G z₁ -
          (1 - Real.smoothTransition ((‖(euc4ToEuc2Prod z₂).1‖ - (1 + a_sh * δ)) / δ)) • G z₂ := by
        have h1 := hM_eq z₁; have h2 := hM_eq z₂
        rw [hEq] at h1
        have h3 : z₁ + (1 - Real.smoothTransition ((‖(euc4ToEuc2Prod z₁).1‖ - (1 + a_sh * δ)) / δ)) • G z₁ =
            z₂ + (1 - Real.smoothTransition ((‖(euc4ToEuc2Prod z₂).1‖ - (1 + a_sh * δ)) / δ)) • G z₂ := h1.symm.trans h2
        apply eq_sub_of_add_eq
        calc (z₂ - z₁) + (1 - Real.smoothTransition ((‖(euc4ToEuc2Prod z₂).1‖ - (1 + a_sh * δ)) / δ)) • G z₂
            = (z₂ + (1 - Real.smoothTransition ((‖(euc4ToEuc2Prod z₂).1‖ - (1 + a_sh * δ)) / δ)) • G z₂) - z₁ := by abel
          _ = (z₁ + (1 - Real.smoothTransition ((‖(euc4ToEuc2Prod z₁).1‖ - (1 + a_sh * δ)) / δ)) • G z₁) - z₁ := by rw [← h3]
          _ = (1 - Real.smoothTransition ((‖(euc4ToEuc2Prod z₁).1‖ - (1 + a_sh * δ)) / δ)) • G z₁ := by abel
      rw [hdiff]
      have h1 : ‖(1 - Real.smoothTransition ((‖(euc4ToEuc2Prod z₁).1‖ - (1 + a_sh * δ)) / δ)) • G z₁‖ ≤ 4 * M_g * δ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [Real.smoothTransition.le_one ((‖(euc4ToEuc2Prod z₁).1‖ - (1 + a_sh * δ)) / δ)])]
        have hle1 : 1 - Real.smoothTransition ((‖(euc4ToEuc2Prod z₁).1‖ - (1 + a_sh * δ)) / δ) ≤ 1 := by
          linarith [Real.smoothTransition.nonneg ((‖(euc4ToEuc2Prod z₁).1‖ - (1 + a_sh * δ)) / δ)]
        nlinarith only [hle1, hG_Ksh z₁ hz₁, norm_nonneg (G z₁)]
      have h2 : ‖(1 - Real.smoothTransition ((‖(euc4ToEuc2Prod z₂).1‖ - (1 + a_sh * δ)) / δ)) • G z₂‖ ≤ 4 * M_g * δ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [Real.smoothTransition.le_one ((‖(euc4ToEuc2Prod z₂).1‖ - (1 + a_sh * δ)) / δ)])]
        have hle1 : 1 - Real.smoothTransition ((‖(euc4ToEuc2Prod z₂).1‖ - (1 + a_sh * δ)) / δ) ≤ 1 := by
          linarith [Real.smoothTransition.nonneg ((‖(euc4ToEuc2Prod z₂).1‖ - (1 + a_sh * δ)) / δ)]
        nlinarith only [hle1, hG_Ksh z₂ hz₂, norm_nonneg (G z₂)]
      exact (norm_sub_le _ _).trans (by linarith)
    let h : Euc4 := z₂ - z₁
    have hh_ε8 : ‖h‖ ≤ ε / 8 := by linarith [hdist12, hMgδ_le]
    let γ : ℝ → Euc4 := fun τ => z₁ + τ • h
    have hγ_mem : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ U_wide ∧ ‖γ τ - z₁‖ ≤ ε / 8 := fun τ hτ => by
      have hstep : ‖γ τ - z₁‖ ≤ 8 * M_g * δ := by
        have hsub : γ τ - z₁ = τ • h := by dsimp only [γ]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
        nlinarith only [hdist12, hτ.1, hτ.2, norm_nonneg h]
      have hstep_u : |‖(euc4ToEuc2Prod (γ τ)).1‖ - ‖(euc4ToEuc2Prod z₁).1‖| ≤ 8 * M_g * δ := by
        calc |‖(euc4ToEuc2Prod (γ τ)).1‖ - ‖(euc4ToEuc2Prod z₁).1‖|
            ≤ ‖(euc4ToEuc2Prod (γ τ)).1 - (euc4ToEuc2Prod z₁).1‖ := abs_norm_sub_norm_le _ _
          _ = ‖(euc4ToEuc2Prod (γ τ - z₁)).1‖ := congrArg norm (map_sub euc4FstCLM (γ τ) z₁).symm
          _ ≤ ‖γ τ - z₁‖ := norm_euc4Fst_le _
          _ ≤ 8 * M_g * δ := hstep
      have hstep_v : |‖(euc4ToEuc2Prod (γ τ)).2‖ - ‖(euc4ToEuc2Prod z₁).2‖| ≤ ε / 8 := by
        calc |‖(euc4ToEuc2Prod (γ τ)).2‖ - ‖(euc4ToEuc2Prod z₁).2‖|
            ≤ ‖(euc4ToEuc2Prod (γ τ)).2 - (euc4ToEuc2Prod z₁).2‖ := abs_norm_sub_norm_le _ _
          _ = ‖(euc4ToEuc2Prod (γ τ - z₁)).2‖ := congrArg norm (map_sub euc4SndCLM (γ τ) z₁).symm
          _ ≤ ‖γ τ - z₁‖ := norm_euc4Snd_le _
          _ ≤ 8 * M_g * δ := hstep
          _ ≤ ε / 8 := by linarith [hMgδ_le]
      rw [abs_le] at hstep_u hstep_v
      refine ⟨⟨by nlinarith only [hz₁.1, hstep_u.1, hδ0, ha0], by nlinarith only [hz₁.2.1, hstep_u.2, hδ0, ha1],
        by linarith [hz₁.2.2.1, hstep_v.1, hε0], by linarith [hz₁.2.2.2, hstep_v.2, hε0]⟩,
        by linarith [hstep, hMgδ_le]⟩
    have hrolle : ∀ (φ : Euc4 →L[ℝ] ℝ),
        ∃ p ∈ U_wide, ‖p - z₁‖ ≤ ε / 8 ∧ φ (fderiv ℝ M_seam p h) = 0 := fun φ => by
      let g : ℝ → ℝ := fun τ => φ (M_seam (γ τ))
      have hg_cont : ContinuousOn g (Icc 0 1) := by
        have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
        exact φ.continuous.comp_continuousOn (hM_cd_wide.continuousOn.comp hγ_cont.continuousOn fun τ hτ => (hγ_mem τ hτ).1)
      have hg_hd : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt g (φ (fderiv ℝ M_seam (γ τ) h)) τ := fun τ hτ => by
        have hγ_d : HasDerivAt γ h τ := by
          have h1 : HasDerivAt (fun x : ℝ => x • h) h τ := by
            simpa [one_smul] using (hasDerivAt_id τ).smul_const h
          exact h1.const_add z₁
        have hM_d : HasFDerivAt M_seam (fderiv ℝ M_seam (γ τ)) (γ τ) :=
          ((hM_cd_wide.contDiffAt (hUwide_open.mem_nhds (hγ_mem τ ⟨hτ.1.le, hτ.2.le⟩).1)).differentiableAt (by simp)).hasFDerivAt
        exact φ.hasFDerivAt.comp_hasDerivAt τ (hM_d.comp_hasDerivAt τ hγ_d)
      have hg_eq : g 0 = g 1 := by
        dsimp only [g, γ, h]; simp [hEq]
      obtain ⟨τ, hτ, hzero⟩ := exists_hasDerivAt_eq_zero zero_lt_one hg_cont hg_eq hg_hd
      exact ⟨γ τ, (hγ_mem τ ⟨hτ.1.le, hτ.2.le⟩).1, (hγ_mem τ ⟨hτ.1.le, hτ.2.le⟩).2, hzero⟩
    let uh₁ := (euc4ToEuc2Prod (projS z₁)).1
    obtain ⟨p₁, hp₁, hd₁, h01⟩ := hrolle ((innerSL ℝ uh₁).comp euc4FstCLM)
    obtain ⟨p₂, hp₂, hd₂, h02⟩ := hrolle ((innerSL ℝ (perp2D uh₁)).comp euc4FstCLM)
    obtain ⟨p₃, hp₃, hd₃, h03⟩ := hrolle ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM)
    obtain ⟨p₄, hp₄, hd₄, h04⟩ := hrolle ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)
    have hh0 : h = 0 := h_four_point_zero z₁ (hUsh_Uwide (hKsh_Ush hz₁)) p₁ p₂ p₃ p₄
      hp₁ hd₁ hp₂ hd₂ hp₃ hd₃ hp₄ hd₄ h h01 h02 h03 h04
    exact (sub_eq_zero.mp hh0).symm
  · -- (4) Agreement with `Ψ ∘ S_map` for `‖u‖ ≤ 1 + a_sh * δ`.
    intro z _ hu
    have ht0 : (‖(euc4ToEuc2Prod z).1‖ - (1 + a_sh * δ)) / δ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le
    dsimp only [M_seam]
    rw [Real.smoothTransition.zero_of_nonpos ht0]
    simp
  · -- (5) Agreement with `id` for `1 + (a_sh + 1) * δ ≤ ‖u‖`.
    intro z _ hu
    have ht1 : 1 ≤ (‖(euc4ToEuc2Prod z).1‖ - (1 + a_sh * δ)) / δ :=
      (one_le_div hδ0).mpr (by linarith)
    dsimp only [M_seam]
    rw [Real.smoothTransition.one_of_one_le ht1]
    simp
  · -- (6) Uniform normal deviation bound on ALL of `K_sh`.
    intro z hz
    set t := (‖(euc4ToEuc2Prod z).1‖ - (1 + a_sh * δ)) / δ
    have hχ0 : 0 ≤ Real.smoothTransition t := Real.smoothTransition.nonneg t
    have hχ1 : Real.smoothTransition t ≤ 1 := Real.smoothTransition.le_one t
    have hEq : (euc4ToEuc2Prod (M_seam z)).2 - (euc4ToEuc2Prod z).2 =
        (1 - Real.smoothTransition t) • (euc4ToEuc2Prod (G z)).2 := by
      change euc4SndCLM (M_seam z) - euc4SndCLM z = _
      rw [hM_eq z, map_add, map_smul]; abel
    rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hG2 : ‖(euc4ToEuc2Prod (G z)).2‖ ≤ 4 * M_g * δ := (norm_euc4Snd_le _).trans (hG_Ksh z hz)
    nlinarith only [hχ0, hχ1, hG2, hMgδ_le, norm_nonneg (euc4ToEuc2Prod (G z)).2]
  · -- (7) Linear radial lower bound on `K_sh ∩ {1 ≤ ‖u‖}`.
    intro z hz hu1
    have hzw : z ∈ U_wide := hUsh_Uwide (hKsh_Ush hz)
    have hz0 : projS z ∈ S_seam := hprojS_mem z hzw
    set t := (‖(euc4ToEuc2Prod z).1‖ - (1 + a_sh * δ)) / δ
    have hχ0 : 0 ≤ Real.smoothTransition t := Real.smoothTransition.nonneg t
    have hχ1 : Real.smoothTransition t ≤ 1 := Real.smoothTransition.le_one t
    let uh := (euc4ToEuc2Prod (projS z)).1
    let w₀ := fderiv ℝ G (projS z) (euc2ProdToEuc4 (uh, 0))
    let R := G z - (‖(euc4ToEuc2Prod z).1‖ - 1) • w₀
    have hR_bd : ‖R‖ ≤ 4 * C₂ * ε ^ 2 := hG_taylor z hzw
    have hu_ge : inner ℝ uh (euc4ToEuc2Prod (M_seam z)).1 ≤ ‖(euc4ToEuc2Prod (M_seam z)).1‖ := by
      calc inner ℝ uh (euc4ToEuc2Prod (M_seam z)).1
          ≤ |inner ℝ uh (euc4ToEuc2Prod (M_seam z)).1| := le_abs_self _
        _ ≤ ‖uh‖ * ‖(euc4ToEuc2Prod (M_seam z)).1‖ := abs_real_inner_le_norm _ _
        _ = ‖(euc4ToEuc2Prod (M_seam z)).1‖ := by rw [hz0.1, one_mul]
    have hu_in : inner ℝ uh (euc4ToEuc2Prod z).1 = ‖(euc4ToEuc2Prod z).1‖ := by
      have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
      change inner ℝ (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod z).1 = _
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hu0.ne']
    have hw0_in : inner ℝ uh (euc4ToEuc2Prod w₀).1 = Λ * cFn (projS z) - 1 := by
      have hEq := hG_drad_eq (projS z) hz0
      change inner ℝ uh (euc4FstCLM w₀) = _
      dsimp only [w₀]; rw [hEq, map_sub, map_smul, inner_sub_right, real_inner_smul_right]
      simp only [euc4FstCLM_apply', euc4ToEuc2Prod_euc2ProdToEuc4]
      change Λ * cFn (projS z) - inner ℝ (euc4ToEuc2Prod (projS z)).1 (euc4ToEuc2Prod (projS z)).1 = Λ * cFn (projS z) - 1
      rw [real_inner_self_eq_norm_sq, hz0.1, one_pow]
    have hM_in : inner ℝ uh (euc4ToEuc2Prod (M_seam z)).1 =
        1 + (‖(euc4ToEuc2Prod z).1‖ - 1) * (Real.smoothTransition t + (1 - Real.smoothTransition t) * (Λ * cFn (projS z))) +
        (1 - Real.smoothTransition t) * inner ℝ uh (euc4ToEuc2Prod R).1 := by
      have hGz : G z = (‖(euc4ToEuc2Prod z).1‖ - 1) • w₀ + R := by dsimp only [R]; abel
      change inner ℝ uh (euc4FstCLM (M_seam z)) = _
      rw [hM_eq z, hGz, map_add, map_smul, map_add, map_smul,
        inner_add_right, real_inner_smul_right, inner_add_right, real_inner_smul_right,
        euc4FstCLM_apply', euc4FstCLM_apply', euc4FstCLM_apply', hu_in, hw0_in]
      ring
    have hcoef_ge : c_lo ≤ Real.smoothTransition t + (1 - Real.smoothTransition t) * (Λ * cFn (projS z)) := by
      have hc_ge : c_lo ≤ Λ * cFn (projS z) := mul_le_mul_of_nonneg_left (hc_bounds (projS z) hz0).1 hΛ0.le
      nlinarith only [hχ0, hχ1, hc_ge, hclo_half]
    have hmid_ge : c_lo * (‖(euc4ToEuc2Prod z).1‖ - 1) ≤
        (‖(euc4ToEuc2Prod z).1‖ - 1) *
          (Real.smoothTransition t + (1 - Real.smoothTransition t) * (Λ * cFn (projS z))) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hcoef_ge (by linarith only [hu1])
    have hR_in : |inner ℝ uh (euc4ToEuc2Prod R).1| ≤ 4 * C₂ * ε ^ 2 := by
      calc |inner ℝ uh (euc4ToEuc2Prod R).1|
          ≤ ‖uh‖ * ‖(euc4ToEuc2Prod R).1‖ := abs_real_inner_le_norm _ _
        _ = ‖(euc4ToEuc2Prod R).1‖ := by rw [hz0.1, one_mul]
        _ ≤ ‖R‖ := norm_euc4Fst_le R
        _ ≤ 4 * C₂ * ε ^ 2 := hR_bd
    have hR_lo : -(4 * C₂ * ε ^ 2) ≤ (1 - Real.smoothTransition t) * inner ℝ uh (euc4ToEuc2Prod R).1 := by
      have hR_in_lo := (abs_le.mp hR_in).1
      have h4nn : 0 ≤ 4 * C₂ * ε ^ 2 := by positivity
      nlinarith only [hR_in_lo, hχ0, hχ1, h4nn]
    have h4nn : 0 ≤ 4 * C₂ * ε ^ 2 := by positivity
    linarith only [hu_ge, hM_in, hmid_ge, hR_lo, h4nn]

/-- Original `a_sh = 0` uniform exterior shell seam-blend theorem (with `K_sh` now covering the
full overlap band `[1 - δ/4, 1 + 5*δ/4]`). -/
theorem exists_exterior_shell_seam_blend_4d
    {U_Ψ : Set Euc4} (hU_open : IsOpen U_Ψ)
    (hSeam_sub : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_Ψ)
    {Ψ : Euc4 → Euc4} (hΨ_cd : ContDiffOn ℝ ∞ Ψ U_Ψ)
    (hΨ_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → Ψ z = z)
    (hΨ_rad : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      0 < inner ℝ (euc4ToEuc2Prod z).1
        ((euc4ToEuc2Prod (fderiv ℝ Ψ z (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)))).1)) :
    ∃ (Λ κ_δ ε_max C_u : ℝ),
      0 < Λ ∧ Λ ≤ 1 / 2 ∧ 0 < κ_δ ∧ κ_δ ≤ 1 / 16 ∧ 0 < ε_max ∧ ε_max ≤ 1 / 8 ∧ 0 ≤ C_u ∧
      {z : Euc4 | 1 - ε_max ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε_max ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * ε_max} ⊆ U_Ψ ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_max →
        let δ : ℝ := κ_δ * ε
        let M_seam : Euc4 → Euc4 := fun z =>
          let u := (euc4ToEuc2Prod z).1
          let v := (euc4ToEuc2Prod z).2
          let t := Real.smoothTransition ((‖u‖ - 1) / δ)
          (1 - t) • Ψ (euc2ProdToEuc4 (shellRadScale Λ u, v)) + t • z
        let U_sh : Set Euc4 :=
          {z : Euc4 | 1 - δ / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 + 3 * δ / 2 ∧
            1 + ε / 2 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 + 3 * ε / 2}
        let K_sh : Set Euc4 :=
          {z : Euc4 | 1 - δ / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 5 * δ / 4 ∧
            1 + 3 * ε / 4 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 5 * ε / 4}
        ContDiffOn ℝ ∞ M_seam U_sh ∧
        (∀ z ∈ U_sh, Function.Bijective (fderiv ℝ M_seam z)) ∧
        Set.InjOn M_seam K_sh ∧
        (∀ z ∈ U_sh, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
          M_seam z = Ψ (euc2ProdToEuc4 (shellRadScale Λ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))) ∧
        (∀ z ∈ U_sh, 1 + δ ≤ ‖(euc4ToEuc2Prod z).1‖ → M_seam z = z) ∧
        (∀ z ∈ K_sh,
          ‖(euc4ToEuc2Prod (M_seam z)).2 - (euc4ToEuc2Prod z).2‖ ≤ ε / 8) ∧
        (∀ z ∈ K_sh, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ →
          1 - C_u * ε ^ 2 ≤ ‖(euc4ToEuc2Prod (M_seam z)).1‖) := by
  obtain ⟨Λ, κ_δ, ε_max, c_lo, C_u, hΛ0, hΛh, hκ0, hκ16, hε0, hε8, hclo0, _, hCu0, hbox, hbody⟩ :=
    exists_exterior_shell_seam_blend_shifted_4d hU_open hSeam_sub hΨ_cd hΨ_id hΨ_rad
  refine ⟨Λ, κ_δ, ε_max, C_u, hΛ0, hΛh, hκ0, hκ16, hε0, hε8, hCu0, hbox, fun {ε} hεp hεle => ?_⟩
  have h := hbody (a_sh := 0) le_rfl (by norm_num) hεp hεle
  have hEqM : (fun z =>
      let t := Real.smoothTransition ((‖(euc4ToEuc2Prod z).1‖ - (1 + 0 * (κ_δ * ε))) / (κ_δ * ε))
      (1 - t) • Ψ (euc2ProdToEuc4 (shellRadScale Λ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) + t • z) =
      (fun z =>
      let t := Real.smoothTransition ((‖(euc4ToEuc2Prod z).1‖ - 1) / (κ_δ * ε))
      (1 - t) • Ψ (euc2ProdToEuc4 (shellRadScale Λ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) + t • z) := by
    funext z; simp
  have hEqU : {z : Euc4 | 1 + (0 - 1 / 2) * (κ_δ * ε) < ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ < 1 + (0 + 3 / 2) * (κ_δ * ε) ∧
      1 + ε / 2 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 + 3 * ε / 2} =
      {z : Euc4 | 1 - (κ_δ * ε) / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ < 1 + 3 * (κ_δ * ε) / 2 ∧
      1 + ε / 2 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 + 3 * ε / 2} := by
    ext z; constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨by linarith, by linarith, c, d⟩
  have hEqK : {z : Euc4 | 1 + (0 - 1 / 4) * (κ_δ * ε) ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + (0 + 5 / 4) * (κ_δ * ε) ∧
      1 + 3 * ε / 4 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 5 * ε / 4} =
      {z : Euc4 | 1 - (κ_δ * ε) / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 5 * (κ_δ * ε) / 4 ∧
      1 + 3 * ε / 4 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 5 * ε / 4} := by
    ext z; constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨by linarith, by linarith, c, d⟩
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  dsimp only at hEqM h1 h2 h3 h4 h5 h6 h7 ⊢
  refine ⟨by rwa [← hEqM, ← hEqU], by intro z hz; rw [← hEqM]; exact h2 z (hEqU.symm ▸ hz),
    by rwa [← hEqM, ← hEqK],
    fun z hz hu => by rw [← congrFun hEqM z]; exact h4 z (hEqU.symm ▸ hz) (by linarith),
    fun z hz hu => by rw [← congrFun hEqM z]; exact h5 z (hEqU.symm ▸ hz) (by linarith),
    fun z hz => by rw [← congrFun hEqM z]; exact h6 z (hEqK.symm ▸ hz),
    fun z hz hu => by
      rw [← congrFun hEqM z]
      have := h7 z (hEqK.symm ▸ hz) hu
      nlinarith only [this, hclo0, hu]⟩

/-- Strict-exterior (`a_sh = 1/2`) uniform shell seam-blend theorem: blends `Ψ ∘ S_map` (on
`[1 + δ/4, 1 + δ/2]`) into `id` (on `[1 + 3*δ/2, 1 + 7*δ/4]`) with **strict** radial clearance
`1 + c_u * ε ≤ ‖(M_seam z).1‖` (`c_u > 0`) AND `‖(M_seam z).2 - v‖ ≤ ε / 8` everywhere on `K_sh`! -/
theorem exists_exterior_shell_seam_blend_strict_4d
    {U_Ψ : Set Euc4} (hU_open : IsOpen U_Ψ)
    (hSeam_sub : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_Ψ)
    {Ψ : Euc4 → Euc4} (hΨ_cd : ContDiffOn ℝ ∞ Ψ U_Ψ)
    (hΨ_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → Ψ z = z)
    (hΨ_rad : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      0 < inner ℝ (euc4ToEuc2Prod z).1
        ((euc4ToEuc2Prod (fderiv ℝ Ψ z (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)))).1)) :
    ∃ (Λ κ_δ ε_max c_u : ℝ),
      0 < Λ ∧ Λ ≤ 1 / 2 ∧ 0 < κ_δ ∧ κ_δ ≤ 1 / 16 ∧ 0 < ε_max ∧ ε_max ≤ 1 / 8 ∧ 0 < c_u ∧
      {z : Euc4 | 1 - ε_max ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε_max ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * ε_max} ⊆ U_Ψ ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_max →
        let δ : ℝ := κ_δ * ε
        let M_seam : Euc4 → Euc4 := fun z =>
          let u := (euc4ToEuc2Prod z).1
          let v := (euc4ToEuc2Prod z).2
          let t := Real.smoothTransition ((‖u‖ - (1 + δ / 2)) / δ)
          (1 - t) • Ψ (euc2ProdToEuc4 (shellRadScale Λ u, v)) + t • z
        let U_sh : Set Euc4 :=
          {z : Euc4 | 1 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 + 2 * δ ∧
            1 + ε / 2 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 + 3 * ε / 2}
        let K_sh : Set Euc4 :=
          {z : Euc4 | 1 + δ / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 7 * δ / 4 ∧
            1 + 3 * ε / 4 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 5 * ε / 4}
        ContDiffOn ℝ ∞ M_seam U_sh ∧
        (∀ z ∈ U_sh, Function.Bijective (fderiv ℝ M_seam z)) ∧
        Set.InjOn M_seam K_sh ∧
        (∀ z ∈ U_sh, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ / 2 →
          M_seam z = Ψ (euc2ProdToEuc4 (shellRadScale Λ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))) ∧
        (∀ z ∈ U_sh, 1 + 3 * δ / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → M_seam z = z) ∧
        (∀ z ∈ K_sh,
          ‖(euc4ToEuc2Prod (M_seam z)).2 - (euc4ToEuc2Prod z).2‖ ≤ ε / 8 ∧
          1 + c_u * ε ≤ ‖(euc4ToEuc2Prod (M_seam z)).1‖) := by
  obtain ⟨Λ, κ_δ, ε_max0, c_lo, C_u, hΛ0, hΛh, hκ0, hκ16, hε0, hε8, hclo0, _, hCu0, hbox, hbody⟩ :=
    exists_exterior_shell_seam_blend_shifted_4d hU_open hSeam_sub hΨ_cd hΨ_id hΨ_rad
  let c_u : ℝ := c_lo * κ_δ / 8
  have hcu0 : 0 < c_u := by dsimp only [c_u]; positivity
  let ε_max : ℝ := min ε_max0 (c_lo * κ_δ / (8 * (C_u + 1)))
  have hεmax_pos : 0 < ε_max := lt_min hε0 (by positivity)
  have hεmax_le0 : ε_max ≤ ε_max0 := min_le_left _ _
  refine ⟨Λ, κ_δ, ε_max, c_u, hΛ0, hΛh, hκ0, hκ16, hεmax_pos, hεmax_le0.trans hε8, hcu0,
    fun z hz => hbox ⟨by linarith [hz.1, hεmax_le0], by linarith [hz.2.1, hεmax_le0],
      by linarith [hz.2.2, hεmax_le0]⟩, fun {ε} hεp hεle => ?_⟩
  have h := hbody (a_sh := 1 / 2) (by norm_num) (by norm_num) hεp (hεle.trans hεmax_le0)
  have hEqM : (fun z =>
      let t := Real.smoothTransition ((‖(euc4ToEuc2Prod z).1‖ - (1 + (1 / 2 : ℝ) * (κ_δ * ε))) / (κ_δ * ε))
      (1 - t) • Ψ (euc2ProdToEuc4 (shellRadScale Λ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) + t • z) =
      (fun z =>
      let t := Real.smoothTransition ((‖(euc4ToEuc2Prod z).1‖ - (1 + (κ_δ * ε) / 2)) / (κ_δ * ε))
      (1 - t) • Ψ (euc2ProdToEuc4 (shellRadScale Λ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) + t • z) := by
    funext z; have : (1 / 2 : ℝ) * (κ_δ * ε) = (κ_δ * ε) / 2 := by ring
    dsimp only; rw [this]
  have hEqU : {z : Euc4 | 1 + (1 / 2 - 1 / 2) * (κ_δ * ε) < ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ < 1 + (1 / 2 + 3 / 2) * (κ_δ * ε) ∧
      1 + ε / 2 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 + 3 * ε / 2} =
      {z : Euc4 | 1 < ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ < 1 + 2 * (κ_δ * ε) ∧
      1 + ε / 2 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 + 3 * ε / 2} := by
    ext z; constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨by linarith, by linarith, c, d⟩
  have hEqK : {z : Euc4 | 1 + (1 / 2 - 1 / 4) * (κ_δ * ε) ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + (1 / 2 + 5 / 4) * (κ_δ * ε) ∧
      1 + 3 * ε / 4 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 5 * ε / 4} =
      {z : Euc4 | 1 + (κ_δ * ε) / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 7 * (κ_δ * ε) / 4 ∧
      1 + 3 * ε / 4 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 5 * ε / 4} := by
    ext z; constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨by linarith, by linarith, c, d⟩
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  dsimp only at hEqM h1 h2 h3 h4 h5 h6 h7 ⊢
  have hδ0 : 0 < κ_δ * ε := mul_pos hκ0 hεp
  have hCu_le : C_u * ε ^ 2 ≤ c_lo * κ_δ / 8 * ε := by
    have h1' : ε ≤ c_lo * κ_δ / (8 * (C_u + 1)) := hεle.trans (min_le_right _ _)
    have h2' : 8 * (C_u + 1) * ε ≤ c_lo * κ_δ := (le_div_iff₀ (by positivity)).mp h1' |> fun h => by linarith
    have h3' : C_u * ε ≤ c_lo * κ_δ / 8 := by nlinarith only [h2', hεp, hCu0]
    nlinarith only [h3', hεp]
  refine ⟨by rwa [← hEqM, ← hEqU], by intro z hz; rw [← hEqM]; exact h2 z (hEqU.symm ▸ hz),
    by rwa [← hEqM, ← hEqK],
    fun z hz hu => by rw [← congrFun hEqM z]; exact h4 z (hEqU.symm ▸ hz) (by linarith),
    fun z hz hu => by rw [← congrFun hEqM z]; exact h5 z (hEqU.symm ▸ hz) (by linarith),
    fun z hz => ⟨by rw [← congrFun hEqM z]; exact h6 z (hEqK.symm ▸ hz), ?_⟩⟩
  rw [← congrFun hEqM z]
  have hrad := h7 z (hEqK.symm ▸ hz) (by linarith [hz.1, hδ0])
  have hlin : c_lo * ((κ_δ * ε) / 4) ≤ c_lo * (‖(euc4ToEuc2Prod z).1‖ - 1) :=
    mul_le_mul_of_nonneg_left (by linarith [hz.1]) hclo0.le
  dsimp only [c_u]; linarith only [hrad, hlin, hCu_le]

end ExteriorSeamBlend

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_exterior_shell_seam_blend_shifted_4d
#print axioms Poincare4DModern.Core.exists_exterior_shell_seam_blend_4d
#print axioms Poincare4DModern.Core.exists_exterior_shell_seam_blend_strict_4d
