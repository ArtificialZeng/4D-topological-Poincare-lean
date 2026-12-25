import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStraighten4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Local Transverse Product Straightening of Regular Framed Spheres (`SwarmTorusStraightenPatch4D`)

Combines the three engines from `BKKPR15_16Stage4_SwarmTorusStraighten4D` to prove
`exists_straightened_regular_sphere_in_chart`: given ANY everywhere-regular framed 2-sphere
`D₀ : CInfFramedSphere M K_ext` meeting a smooth regular chart `F_W(·, 0)` transversely at
`F_W (x_q, 0) = D₀.core x₀`, modifies `D₀` ONLY inside an arbitrarily small open neighborhood
`U_loc` of `F_W (x_q, 0)` (by a global `SmoothDiffeo4D M` preserving `F_W '' {v = 0}` plus a
local normal-frame straightening supported inside `U_loc` fixing the core identically) to obtain
an everywhere-regular `D₁ : CInfFramedSphere M K_ext` with an exact product patch
`D₁.framing (patch₁ u, v) = F_W (euc2ProdToEuc4 (x_q + r₁ • v.1, r₁ • u.1))`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Part 1 — Smooth Local Stereographic Inverse on `Euc 3` -/

section SphereLocalInv

/-- Smooth stereographic inverse `Euc 3 → Euc 2` adapted to `x₀ : SphereS2`. -/
def sphereLocalInv4D (x₀ : SphereS2) (q : Euc 3) : Euc 2 :=
  if 0 ≤ x₀.1 2 then
    WithLp.toLp 2 ![q 0 / (1 + q 2), q 1 / (1 + q 2)]
  else
    WithLp.toLp 2 ![q 0 / (1 - q 2), -(q 1 / (1 - q 2))]

/-- Open half-space domain in `Euc 3` on which `sphereLocalInv4D x₀` is `C^∞`. -/
def sphereLocalInvDom (x₀ : SphereS2) : Set (Euc 3) :=
  if 0 ≤ x₀.1 2 then {q : Euc 3 | -(1 / 2 : ℝ) < q 2} else {q : Euc 3 | q 2 < (1 / 2 : ℝ)}

lemma isOpen_sphereLocalInvDom (x₀ : SphereS2) : IsOpen (sphereLocalInvDom x₀) := by
  unfold sphereLocalInvDom; split_ifs
  · exact isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  · exact isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const

lemma mem_sphereLocalInvDom_self (x₀ : SphereS2) : x₀.1 ∈ sphereLocalInvDom x₀ := by
  unfold sphereLocalInvDom; split_ifs with h
  · change -(1 / 2 : ℝ) < x₀.1 2; linarith
  · change x₀.1 2 < (1 / 2 : ℝ); linarith [not_le.mp h]

lemma contDiffOn_sphereLocalInv4D (x₀ : SphereS2) :
    ContDiffOn ℝ ∞ (sphereLocalInv4D x₀) (sphereLocalInvDom x₀) := by
  unfold sphereLocalInv4D sphereLocalInvDom
  have hp0 : ContDiff ℝ ∞ (fun q : Euc 3 => q 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun q : Euc 3 => q 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have hp2 : ContDiff ℝ ∞ (fun q : Euc 3 => q 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  split_ifs with h
  · refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i => ?_)
    have hden : ∀ q ∈ {q : Euc 3 | -(1 / 2 : ℝ) < q 2}, (1 : ℝ) + q 2 ≠ 0 := fun q hq => by
      change -(1 / 2 : ℝ) < q 2 at hq; linarith
    fin_cases i
    · exact hp0.contDiffOn.div (contDiffOn_const.add hp2.contDiffOn) hden
    · exact hp1.contDiffOn.div (contDiffOn_const.add hp2.contDiffOn) hden
  · refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i => ?_)
    have hden : ∀ q ∈ {q : Euc 3 | q 2 < (1 / 2 : ℝ)}, (1 : ℝ) - q 2 ≠ 0 := fun q hq => by
      change q 2 < (1 / 2 : ℝ) at hq; linarith
    fin_cases i
    · exact hp0.contDiffOn.div (contDiffOn_const.sub hp2.contDiffOn) hden
    · exact (hp1.contDiffOn.div (contDiffOn_const.sub hp2.contDiffOn) hden).neg

lemma sphereLocalInv4D_self (x₀ : SphereS2) :
    sphereLocalInv4D x₀ x₀.1 = sphereLocalCoord4D x₀ := by
  unfold sphereLocalInv4D sphereLocalCoord4D; split_ifs <;> rfl

lemma contDiff_sphereLocalParam4D (x₀ : SphereS2) : ContDiff ℝ ∞ (sphereLocalParam4D x₀) := by
  unfold sphereLocalParam4D; split_ifs
  · exact contDiff_sphereS2HemispherePlus
  · exact contDiff_sphereS2HemisphereMinusOriented

lemma sphereLocalParam4D_mem_sphere_aux (x₀ : SphereS2) (u : Euc 2) :
    sphereLocalParam4D x₀ u ∈ SphereS2 := by
  unfold sphereLocalParam4D; split_ifs
  · exact sphereS2HemispherePlus_mem_sphere u
  · unfold sphereS2HemisphereMinusOriented
    exact sphereS2HemisphereMinus_mem_sphere _

lemma sphereLocalInv4D_sphereLocalParam4D (x₀ : SphereS2) (u : Euc 2) :
    sphereLocalInv4D x₀ (sphereLocalParam4D x₀ u) = u := by
  have hden : (0 : ℝ) < 1 + u 0 ^ 2 + u 1 ^ 2 := by positivity
  unfold sphereLocalInv4D sphereLocalParam4D
  split_ifs with h
  · ext i; fin_cases i
    · change (2 * u 0 / (1 + u 0 ^ 2 + u 1 ^ 2)) / (1 + (1 - u 0 ^ 2 - u 1 ^ 2) / (1 + u 0 ^ 2 + u 1 ^ 2)) = u 0
      field_simp [hden.ne']; ring
    · change (2 * u 1 / (1 + u 0 ^ 2 + u 1 ^ 2)) / (1 + (1 - u 0 ^ 2 - u 1 ^ 2) / (1 + u 0 ^ 2 + u 1 ^ 2)) = u 1
      field_simp [hden.ne']; ring
  · ext i; fin_cases i
    · change (2 * u 0 / (1 + u 0 ^ 2 + (-u 1) ^ 2)) / (1 - (u 0 ^ 2 + (-u 1) ^ 2 - 1) / (1 + u 0 ^ 2 + (-u 1) ^ 2)) = u 0
      have hden' : (0 : ℝ) < 1 + u 0 ^ 2 + (-u 1) ^ 2 := by positivity
      field_simp [hden'.ne']; ring
    · change -((2 * (-u 1) / (1 + u 0 ^ 2 + (-u 1) ^ 2)) / (1 - (u 0 ^ 2 + (-u 1) ^ 2 - 1) / (1 + u 0 ^ 2 + (-u 1) ^ 2))) = u 1
      have hden' : (0 : ℝ) < 1 + u 0 ^ 2 + (-u 1) ^ 2 := by positivity
      field_simp [hden'.ne']; ring

lemma sphereLocalParam4D_sphereLocalInv4D (x₀ : SphereS2) {q : Euc 3}
    (hqS : q ∈ SphereS2) (hqD : q ∈ sphereLocalInvDom x₀) :
    sphereLocalParam4D x₀ (sphereLocalInv4D x₀ q) = q := by
  have hqsq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by
    have h1 := mem_sphere_zero_iff_norm.mp hqS
    have h2 : ‖q‖ ^ 2 = 1 := by rw [h1, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  unfold sphereLocalInvDom at hqD
  unfold sphereLocalParam4D sphereLocalInv4D
  split_ifs with h
  · rw [ite_eq_left h] at hqD
    have hden : 0 < 1 + q 2 := by change -(1 / 2 : ℝ) < q 2 at hqD; linarith
    have hst : stereoDenom (WithLp.toLp 2 ![q 0 / (1 + q 2), q 1 / (1 + q 2)]) = 2 / (1 + q 2) := by
      unfold stereoDenom
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have h01 : q 0 ^ 2 + q 1 ^ 2 = 1 - q 2 ^ 2 := by linarith
      field_simp [hden.ne']; nlinarith [h01]
    ext i; fin_cases i
    · change 2 * (q 0 / (1 + q 2)) / stereoDenom (WithLp.toLp 2 ![q 0 / (1 + q 2), q 1 / (1 + q 2)]) = q 0
      rw [hst]; field_simp [hden.ne']
    · change 2 * (q 1 / (1 + q 2)) / stereoDenom (WithLp.toLp 2 ![q 0 / (1 + q 2), q 1 / (1 + q 2)]) = q 1
      rw [hst]; field_simp [hden.ne']
    · change (1 - (q 0 / (1 + q 2)) ^ 2 - (q 1 / (1 + q 2)) ^ 2) /
        stereoDenom (WithLp.toLp 2 ![q 0 / (1 + q 2), q 1 / (1 + q 2)]) = q 2
      rw [hst]; have h01 : q 0 ^ 2 + q 1 ^ 2 = 1 - q 2 ^ 2 := by linarith
      field_simp [hden.ne']; nlinarith [h01]
  · rw [ite_eq_right h] at hqD
    have hden : 0 < 1 - q 2 := by change q 2 < (1 / 2 : ℝ) at hqD; linarith
    have hst : stereoDenom (WithLp.toLp 2 ![q 0 / (1 - q 2), -(-(q 1 / (1 - q 2)))]) = 2 / (1 - q 2) := by
      unfold stereoDenom
      simp only [neg_neg, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h01 : q 0 ^ 2 + q 1 ^ 2 = 1 - q 2 ^ 2 := by linarith
      field_simp [hden.ne']; nlinarith [h01]
    ext i; fin_cases i
    · change 2 * (q 0 / (1 - q 2)) / stereoDenom (WithLp.toLp 2 ![q 0 / (1 - q 2), -(-(q 1 / (1 - q 2)))]) = q 0
      rw [hst]; field_simp [hden.ne']
    · change 2 * (-(-(q 1 / (1 - q 2)))) / stereoDenom (WithLp.toLp 2 ![q 0 / (1 - q 2), -(-(q 1 / (1 - q 2)))]) = q 1
      rw [hst]; field_simp [hden.ne']
    · change ((q 0 / (1 - q 2)) ^ 2 + (-(-(q 1 / (1 - q 2)))) ^ 2 - 1) /
        stereoDenom (WithLp.toLp 2 ![q 0 / (1 - q 2), -(-(q 1 / (1 - q 2)))]) = q 2
      rw [hst]; have h01 : q 0 ^ 2 + q 1 ^ 2 = 1 - q 2 ^ 2 := by linarith
      field_simp [hden.ne']; nlinarith [h01]

end SphereLocalInv

/-! ## Part 2 — Local Bijectivity, Openness of Bijective Linear Maps, & Local Injectivity -/

section LocalLinearHelpers

/-- Local injectivity in `Euc4` of any smooth map with bijective `fderiv` at a point. -/
lemma locally_injective_of_bijective_fderiv_euc4
    {F : Euc4 → Euc4} {z₀ : Euc4}
    (hF_cd : ContDiffAt ℝ ∞ F z₀) (hF_bij : Function.Bijective (fderiv ℝ F z₀)) :
    ∃ U ∈ 𝓝 z₀, Set.InjOn F U := by
  let eL : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ F z₀)
    (LinearMap.ker_eq_bot.mpr hF_bij.1) (LinearMap.range_eq_top.mpr hF_bij.2)
  have hsf : HasStrictFDerivAt F (eL : Euc4 →L[ℝ] Euc4) z₀ :=
    hF_cd.hasStrictFDerivAt_fderiv (by simp)
  let loc := hsf.toOpenPartialHomeomorph F
  exact ⟨loc.source, loc.open_source.mem_nhds hsf.mem_toOpenPartialHomeomorph_source, loc.injOn⟩

/-- Perturbation stability of bijective linear endomorphisms on a finite-dimensional normed space:
if `L₀ : E →L[ℝ] E` is bijective, there is `δ > 0` such that every `L` with `‖L - L₀‖ < δ`
is bijective. -/
lemma bijective_of_near_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L₀ : E →L[ℝ] E) (hL₀ : Function.Bijective L₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : E →L[ℝ] E, ‖L - L₀‖ < δ → Function.Bijective L := by
  let e₀ : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective L₀
    (LinearMap.ker_eq_bot.mpr hL₀.1) (LinearMap.range_eq_top.mpr hL₀.2)
  let C : ℝ := ‖(e₀.symm : E →L[ℝ] E)‖
  let δ : ℝ := 1 / (2 * (C + 1))
  refine ⟨δ, by positivity, fun L hL => ?_⟩
  have hinj : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have heq : v = e₀.symm ((L₀ - L) v) := by
      have : (L₀ - L) v = L₀ v := by simp [hv]
      rw [this]; exact (e₀.symm_apply_apply v).symm
    have hn : ‖v‖ ≤ C * ‖L₀ - L‖ * ‖v‖ := by
      calc ‖v‖ = ‖e₀.symm ((L₀ - L) v)‖ := congrArg norm heq
        _ ≤ C * ‖(L₀ - L) v‖ := ContinuousLinearMap.le_opNorm (e₀.symm : E →L[ℝ] E) _
        _ ≤ C * (‖L₀ - L‖ * ‖v‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg _)
        _ = C * ‖L₀ - L‖ * ‖v‖ := by ring
    have hdiff : ‖L₀ - L‖ < δ := by rw [norm_sub_rev]; exact hL
    have hCδ : C * δ < 1 / 2 := by
      dsimp only [δ]
      have hpos : 0 < 2 * (C + 1) := by positivity
      rw [mul_one_div, div_lt_iff₀ hpos]; linarith [norm_nonneg (e₀.symm : E →L[ℝ] E)]
    have hmul : C * ‖L₀ - L‖ ≤ 1 / 2 := by
      have : C * ‖L₀ - L‖ ≤ C * δ := mul_le_mul_of_nonneg_left hdiff.le (norm_nonneg _)
      linarith
    have hv0 : ‖v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := hn.trans (mul_le_mul_of_nonneg_right hmul (norm_nonneg v))
    exact norm_eq_zero.mp (by linarith [norm_nonneg v])
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Openness of `{L : Euc4 →L[ℝ] Euc4 | Bijective L}` in the operator-norm topology. -/
lemma isOpen_bijective_clm_euc4 :
    IsOpen {L : Euc4 →L[ℝ] Euc4 | Function.Bijective L} := by
  rw [Metric.isOpen_iff]
  intro L₀ hL₀
  obtain ⟨δ, hδ, hnear⟩ := bijective_of_near_linear L₀ hL₀
  exact ⟨δ, hδ, fun L hL => hnear L (by simpa [Metric.mem_ball, dist_eq_norm] using hL)⟩

/-- Smooth radial clamp on `Euc 2` equal to `id` on `closedBall 0 r` and strictly bounded in norm
by `2 * r` everywhere. -/
def swarmScaledClamp2D (r : ℝ) (v : Euc 2) : Euc 2 :=
  Real.smoothTransition (3 - ‖r⁻¹ • v‖ ^ 2) • v

lemma contDiff_swarmScaledClamp2D (r : ℝ) : ContDiff ℝ ∞ (swarmScaledClamp2D r) := by
  unfold swarmScaledClamp2D
  have hsq : ContDiff ℝ ∞ (fun v : Euc 2 => ‖r⁻¹ • v‖ ^ 2) := by
    have hEq : (fun v : Euc 2 => ‖r⁻¹ • v‖ ^ 2) = fun v => (r⁻¹ * v 0) ^ 2 + (r⁻¹ * v 1) ^ 2 := by
      funext v; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hEq]
    exact ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).pow 2).add
      ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).pow 2)
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub hsq)).smul contDiff_id

lemma swarmScaledClamp2D_eq_self {r : ℝ} (hr : 0 < r) {v : Euc 2} (hv : ‖v‖ ≤ r) :
    swarmScaledClamp2D r v = v := by
  unfold swarmScaledClamp2D
  have hn : ‖r⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_eq_div, div_le_one hr]; exact hv
  have hge : (1 : ℝ) ≤ 3 - ‖r⁻¹ • v‖ ^ 2 := by nlinarith [norm_nonneg (r⁻¹ • v)]
  rw [Real.smoothTransition.one_of_one_le hge, one_smul]

lemma swarmScaledClamp2D_norm_lt {r : ℝ} (hr : 0 < r) (v : Euc 2) :
    ‖swarmScaledClamp2D r v‖ < 2 * r := by
  unfold swarmScaledClamp2D
  by_cases h : ‖r⁻¹ • v‖ ^ 2 < 3
  · rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    have hle := Real.smoothTransition.le_one (3 - ‖r⁻¹ • v‖ ^ 2)
    have hlt : ‖r⁻¹ • v‖ < 2 := by nlinarith [norm_nonneg (r⁻¹ • v)]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_eq_div, div_lt_iff₀ hr] at hlt
    nlinarith [norm_nonneg v]
  · push Not at h
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, norm_zero]
    linarith

/-- Smooth 3D radial bump on `Euc 3` around `c` with radius `ρ`: values in `[0, 1]`,
`= 1` on `‖q - c‖ ≤ ρ / 4`, `= 0` for `‖q - c‖ ≥ ρ / 2`. -/
def swarmBump3D (c : Euc 3) (ρ : ℝ) (q : Euc 3) : ℝ :=
  Real.smoothTransition (2 - (4 / ρ) ^ 2 * ‖q - c‖ ^ 2)

lemma contDiff_swarmBump3D (c : Euc 3) (ρ : ℝ) : ContDiff ℝ ∞ (swarmBump3D c ρ) := by
  unfold swarmBump3D
  have hsq : ContDiff ℝ ∞ (fun q : Euc 3 => ‖q - c‖ ^ 2) := by
    have hEq : (fun q : Euc 3 => ‖q - c‖ ^ 2) =
        fun q => (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 + (q 2 - c 2) ^ 2 := by
      funext q; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hEq]
    have h0 : ContDiff ℝ ∞ (fun q : Euc 3 => (q 0 - c 0) ^ 2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.sub contDiff_const).pow 2
    have h1 : ContDiff ℝ ∞ (fun q : Euc 3 => (q 1 - c 1) ^ 2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.sub contDiff_const).pow 2
    have h2 : ContDiff ℝ ∞ (fun q : Euc 3 => (q 2 - c 2) ^ 2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.sub contDiff_const).pow 2
    exact (h0.add h1).add h2
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul hsq))

lemma swarmBump3D_mem_Icc (c : Euc 3) (ρ : ℝ) (q : Euc 3) :
    swarmBump3D c ρ q ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma swarmBump3D_eq_one {c : Euc 3} {ρ : ℝ} (hρ : 0 < ρ) {q : Euc 3}
    (hq : ‖q - c‖ ≤ ρ / 4) : swarmBump3D c ρ q = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h1 : (4 / ρ) * ‖q - c‖ ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hρ]; linarith
  have hnn : 0 ≤ (4 / ρ) * ‖q - c‖ := mul_nonneg (div_nonneg (by norm_num) hρ.le) (norm_nonneg _)
  have hsq : ((4 / ρ) * ‖q - c‖) ^ 2 ≤ 1 := by nlinarith
  rw [mul_pow] at hsq; linarith

lemma swarmBump3D_eq_zero {c : Euc 3} {ρ : ℝ} (hρ : 0 < ρ) {q : Euc 3}
    (hq : ρ / 2 ≤ ‖q - c‖) : swarmBump3D c ρ q = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h1 : 2 ≤ (4 / ρ) * ‖q - c‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]; linarith
  have hsq : 4 ≤ ((4 / ρ) * ‖q - c‖) ^ 2 := by nlinarith
  rw [mul_pow] at hsq; linarith

end LocalLinearHelpers

/-! ## Part 3 — Core + Normal Frame Straightening (`exists_straightened_regular_sphere_in_chart`) -/

section LocalProductStraightening

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Helper: if `L : Euc4 →L[ℝ] Euc4` maps `Euc2 × {0}` onto `{0} × Euc2` (`L (u, 0) = (0, A u)`
with `A` bijective) and `v ↦ euc4FstCLM (L (0, v))` is bijective, then `L` is bijective! -/
private lemma bijective_euc4_of_block_swap
    {L : Euc4 →L[ℝ] Euc4}
    (h1 : ∀ u : Euc 2, euc4FstCLM (L (euc2ProdToEuc4 (u, 0))) = 0)
    (h2 : Function.Bijective (fun u : Euc 2 => euc4SndCLM (L (euc2ProdToEuc4 (u, 0)))))
    (h3 : Function.Bijective (fun v : Euc 2 => euc4FstCLM (L (euc2ProdToEuc4 (0, v))))) :
    Function.Bijective L := by
  have hinj : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    let u := euc4FstCLM z
    let v := euc4SndCLM z
    have hsplit : z = euc2ProdToEuc4 (u, 0) + euc2ProdToEuc4 (0, v) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
      change euc2ProdToEuc4CLM (u, v) = euc2ProdToEuc4CLM (u, 0) + euc2ProdToEuc4CLM (0, v)
      rw [← map_add]; congr 1; ext <;> simp
    have hLz : L (euc2ProdToEuc4 (u, 0)) + L (euc2ProdToEuc4 (0, v)) = 0 := by
      rw [← map_add, ← hsplit, hz]
    have hfst : euc4FstCLM (L (euc2ProdToEuc4 (0, v))) = 0 := by
      have := congrArg euc4FstCLM hLz
      rw [map_add, map_zero, h1 u, zero_add] at this
      exact this
    have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    have hv0 : v = 0 := h3.1 (by
      change euc4FstCLM (L (euc2ProdToEuc4 (0, v))) = euc4FstCLM (L (euc2ProdToEuc4 (0, 0)))
      rw [hfst, h00, map_zero, map_zero])
    rw [hv0, h00, map_zero, add_zero] at hLz
    have hu0 : u = 0 := h2.1 (by
      change euc4SndCLM (L (euc2ProdToEuc4 (u, 0))) = euc4SndCLM (L (euc2ProdToEuc4 (0, 0)))
      rw [hLz, h00, map_zero, map_zero, map_zero])
    rw [hsplit, hu0, hv0, h00, add_zero]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Helper: if `L : Euc4 →L[ℝ] Euc4` is bijective and `euc4FstCLM (L (u, 0)) = 0` for all `u`,
then `v ↦ euc4FstCLM (L (0, v))` is bijective! -/
private lemma bijective_fst_of_bijective_euc4_and_core_vertical
    {L : Euc4 →L[ℝ] Euc4} (hL : Function.Bijective L)
    (h1 : ∀ u : Euc 2, euc4FstCLM (L (euc2ProdToEuc4 (u, 0))) = 0) :
    Function.Bijective (euc4FstCLM.comp (L.comp (euc2ProdToEuc4CLM.comp
      ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))))) := by
  let M : Euc 2 →L[ℝ] Euc 2 := euc4FstCLM.comp (L.comp (euc2ProdToEuc4CLM.comp
    ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))))
  have hsurj : Surjective M := fun w => by
    obtain ⟨z, hz⟩ := hL.2 (euc2ProdToEuc4 (w, 0))
    let u := euc4FstCLM z
    let v := euc4SndCLM z
    have hsplit : z = euc2ProdToEuc4 (u, 0) + euc2ProdToEuc4 (0, v) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
      change euc2ProdToEuc4CLM (u, v) = euc2ProdToEuc4CLM (u, 0) + euc2ProdToEuc4CLM (0, v)
      rw [← map_add]; congr 1; ext <;> simp
    refine ⟨v, ?_⟩
    change euc4FstCLM (L (euc2ProdToEuc4 (0, v))) = w
    have hEq := congrArg euc4FstCLM hz
    rw [hsplit, map_add, map_add, h1 u, zero_add] at hEq
    simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hEq
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩

/-- Helper: chart-transversality of `F_W(·, 0)` and `sphereLocalCoreMap4D D₀ x₀` implies bijectivity
of the second-coordinate derivative `fderiv ℝ (euc4SndCLM ∘ inv_Φ ∘ sphereLocalCoreMap4D D₀ x₀) u₀`. -/
private lemma bijective_snd_of_transverse_in_chart
    {U_Φ : Set Euc4} {Φ : Euc4 → M} {inv_Φ : M → Euc4} {W_Φ : Set Euc4}
    (hU_open : IsOpen U_Φ) (hW_open : IsOpen W_Φ) (h0_W : (0 : Euc4) ∈ W_Φ) (hW_U : W_Φ ⊆ U_Φ)
    (hΦW_open : IsOpen (Φ '' W_Φ))
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ U_Φ)
    (hΦ_bij : ∀ z ∈ U_Φ, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z))
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_Φ (Φ '' W_Φ))
    (hleft : ∀ z ∈ W_Φ, inv_Φ (Φ z) = z)
    (_hright : ∀ y ∈ Φ '' W_Φ, Φ (inv_Φ y) = y)
    {γ : Euc 2 → M} {u₀ : Euc 2}
    (hγ_cd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ γ u₀)
    (hγ0 : γ u₀ = Φ 0)
    (htr : IsManifoldTransverseAt 4 (fun u : Euc 2 => Φ (euc2ProdToEuc4 (u, 0))) γ 0 u₀) :
    Function.Bijective (fderiv ℝ (fun u : Euc 2 => euc4SndCLM (inv_Φ (γ u))) u₀) := by
  let e := chartAt Euc4 (Φ 0)
  have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by
    ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  have htop_raw := htr (by change Φ (euc2ProdToEuc4 (0, 0)) = γ u₀; rw [h00, hγ0])
  let A : Euc 2 →L[ℝ] Euc4 := fderiv ℝ (e ∘ fun u : Euc 2 => Φ (euc2ProdToEuc4 (u, 0))) 0
  let B : Euc 2 →L[ℝ] Euc4 := fderiv ℝ (e ∘ γ) u₀
  have htop : LinearMap.range A.toLinearMap ⊔ LinearMap.range B.toLinearMap = ⊤ := by
    have he_eq : chartAt Euc4 ((fun u : Euc 2 => Φ (euc2ProdToEuc4 (u, 0))) 0) = e := by
      dsimp only [e]; rw [h00]
    simpa only [he_eq, A, B] using htop_raw
  let T : Euc4 → Euc4 := e ∘ Φ
  have hT_cd : ContDiffAt ℝ ∞ T 0 :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Φ 0))
        (mem_chart_source Euc4 (Φ 0))).comp 0 (hΦ_cd.contMDiffAt (hU_open.mem_nhds (hW_U h0_W))))
  have hT_bij : Function.Bijective (fderiv ℝ T 0) := hΦ_bij 0 (hW_U h0_W)
  let eT : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ T 0)
    (LinearMap.ker_eq_bot.mpr hT_bij.1) (LinearMap.range_eq_top.mpr hT_bij.2)
  let inc : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp
    ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  have hA_eq : A = (fderiv ℝ T 0).comp inc := by
    have hinc : HasFDerivAt (fun u : Euc 2 => euc2ProdToEuc4 (u, (0 : Euc 2))) inc 0 :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp 0 ((hasFDerivAt_id (0 : Euc 2)).prodMk (hasFDerivAt_const 0 0))
    have hT0 : HasFDerivAt T (fderiv ℝ T 0) ((fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) 0) := by
      change HasFDerivAt T (fderiv ℝ T 0) (euc2ProdToEuc4 (0, 0))
      rw [h00]; exact (hT_cd.differentiableAt (by simp)).hasFDerivAt
    exact (hT0.comp (0 : Euc 2) hinc).fderiv
  -- Compute `fderiv (inv_Φ ∘ γ) u₀ = eT.symm ∘ B`:
  have hinv_e_cd : ContDiffAt ℝ ∞ (inv_Φ ∘ e.symm) (e (Φ 0)) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm (e (Φ 0)) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Φ 0))
        (e.map_source (mem_chart_source Euc4 (Φ 0)))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_Φ (Φ 0) :=
      hinv_cd.contMDiffAt (hΦW_open.mem_nhds ⟨0, h0_W, rfl⟩)
    exact contMDiffAt_iff_contDiffAt.mp
      ((by rw [e.left_inv (mem_chart_source Euc4 (Φ 0))]; exact h2 :
        ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_Φ (e.symm (e (Φ 0)))).comp _ h1)
  have hinv_T_ev : ((inv_Φ ∘ e.symm) ∘ T) =ᶠ[𝓝 (0 : Euc4)] id := by
    have hopen : IsOpen (W_Φ ∩ Φ ⁻¹' e.source) :=
      (hΦ_cd.continuousOn.mono hW_U).isOpen_inter_preimage hW_open e.open_source
    filter_upwards [hopen.mem_nhds ⟨h0_W, mem_chart_source Euc4 (Φ 0)⟩] with z hz
    change inv_Φ (e.symm (e (Φ z))) = z
    rw [e.left_inv hz.2, hleft z hz.1]
  have hinv_e_fderiv : fderiv ℝ (inv_Φ ∘ e.symm) (e (Φ 0)) = (eT.symm : Euc4 →L[ℝ] Euc4) := by
    have hcomp : (fderiv ℝ (inv_Φ ∘ e.symm) (T 0)).comp (fderiv ℝ T 0) =
        ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp 0 (hinv_e_cd.differentiableAt (by simp)) (hT_cd.differentiableAt (by simp)),
        hinv_T_ev.fderiv_eq, fderiv_id]
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨z, rfl⟩ := hT_bij.2 v
    have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L z) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    change fderiv ℝ (inv_Φ ∘ e.symm) (T 0) (fderiv ℝ T 0 z) = eT.symm (eT z)
    rw [h1, eT.symm_apply_apply]
  have hγ_inv_ev : (inv_Φ ∘ γ) =ᶠ[𝓝 u₀] ((inv_Φ ∘ e.symm) ∘ (e ∘ γ)) := by
    have hmem : γ u₀ ∈ e.source := hγ0 ▸ mem_chart_source Euc4 (Φ 0)
    filter_upwards [hγ_cd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hmem)] with u hu
    change inv_Φ (γ u) = inv_Φ (e.symm (e (γ u)))
    rw [e.left_inv hu]
  have heγ_cd : ContDiffAt ℝ ∞ (e ∘ γ) u₀ := by
    have hmem : γ u₀ ∈ e.source := hγ0 ▸ mem_chart_source Euc4 (Φ 0)
    exact contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Φ 0)) hmem).comp u₀ hγ_cd)
  have heγ0 : (e ∘ γ) u₀ = e (Φ 0) := congrArg e hγ0
  have hf_invγ : fderiv ℝ (inv_Φ ∘ γ) u₀ = (eT.symm : Euc4 →L[ℝ] Euc4).comp B := by
    rw [hγ_inv_ev.fderiv_eq,
      fderiv_comp u₀ (by rw [heγ0]; exact hinv_e_cd.differentiableAt (by simp))
        (heγ_cd.differentiableAt (by simp)),
      heγ0, hinv_e_fderiv]
  have hγ_inv_diff : DifferentiableAt ℝ (inv_Φ ∘ γ) u₀ := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hγ_inv_ev
    exact (show DifferentiableAt ℝ (inv_Φ ∘ e.symm) ((e ∘ γ) u₀) by
      rw [heγ0]; exact hinv_e_cd.differentiableAt (by simp)).comp u₀ (heγ_cd.differentiableAt (by simp))
  have hcomp_snd : fderiv ℝ (fun u : Euc 2 => euc4SndCLM (inv_Φ (γ u))) u₀ =
      euc4SndCLM.comp ((eT.symm : Euc4 →L[ℝ] Euc4).comp B) := by
    rw [show (fun u : Euc 2 => euc4SndCLM (inv_Φ (γ u))) = euc4SndCLM ∘ (inv_Φ ∘ γ) from rfl,
      fderiv_comp u₀ euc4SndCLM.differentiableAt hγ_inv_diff, euc4SndCLM.fderiv, hf_invγ]
  rw [hcomp_snd]
  have hsurj : Surjective (euc4SndCLM.comp ((eT.symm : Euc4 →L[ℝ] Euc4).comp B)) := fun w => by
    let z : Euc4 := eT (euc2ProdToEuc4 (0, w))
    have hz_mem : z ∈ LinearMap.range A.toLinearMap ⊔ LinearMap.range B.toLinearMap := by
      rw [htop]; trivial
    rcases Submodule.mem_sup.mp hz_mem with ⟨a, ⟨u₁, rfl⟩, b, ⟨u₂, rfl⟩, hab⟩
    refine ⟨u₂, ?_⟩
    have hAu : eT.symm (A u₁) = inc u₁ := by
      rw [hA_eq, ContinuousLinearMap.comp_apply]
      exact eT.symm_apply_apply (inc u₁)
    have hinc_snd : euc4SndCLM (inc u₁) = 0 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (u₁, 0))).2 = 0
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsum : euc4SndCLM (eT.symm (A u₁)) + euc4SndCLM (eT.symm (B u₂)) = euc4SndCLM (eT.symm z) := by
      rw [← map_add, ← map_add]; exact congrArg (fun x : Euc4 => euc4SndCLM (eT.symm x)) hab
    rw [hAu, hinc_snd, zero_add] at hsum
    have hzs : euc4SndCLM (eT.symm z) = w := by
      dsimp only [z]
      rw [eT.symm_apply_apply]
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, w))).2 = w
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact hsum.trans hzs
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩

/-- Chart-change invariance of `Bijective (fderiv ℝ (e ∘ F) z)` for two charts in the maximal atlas. -/
lemma bijective_fderiv_chart_change
    {e₁ e₂ : OpenPartialHomeomorph M Euc4}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {F : Euc4 → M} {z : Euc4}
    (hF_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F z)
    (h1 : F z ∈ e₁.source) (h2 : F z ∈ e₂.source) :
    Function.Bijective (fderiv ℝ (e₁ ∘ F) z) ↔ Function.Bijective (fderiv ℝ (e₂ ∘ F) z) := by
  have hfwd : ∀ (c₁ c₂ : OpenPartialHomeomorph M Euc4),
      c₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M →
      c₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M →
      F z ∈ c₁.source → F z ∈ c₂.source →
      Function.Bijective (fderiv ℝ (c₁ ∘ F) z) → Function.Bijective (fderiv ℝ (c₂ ∘ F) z) := by
    intro c₁ c₂ hc₁ hc₂ hF1 hF2 hbij1
    let T : Euc4 → Euc4 := c₂ ∘ c₁.symm
    let Tinv : Euc4 → Euc4 := c₁ ∘ c₂.symm
    have hT_cd : ContDiffAt ℝ ∞ T (c₁ (F z)) := contMDiffAt_iff_contDiffAt.mp
      ((by rw [c₁.left_inv hF1]; exact contMDiffAt_of_mem_maximalAtlas hc₂ hF2 :
          ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c₂ (c₁.symm (c₁ (F z)))).comp _
        (contMDiffAt_symm_of_mem_maximalAtlas hc₁ (c₁.map_source hF1)))
    have hTinv_cd : ContDiffAt ℝ ∞ Tinv (c₂ (F z)) := contMDiffAt_iff_contDiffAt.mp
      ((by rw [c₂.left_inv hF2]; exact contMDiffAt_of_mem_maximalAtlas hc₁ hF1 :
          ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c₁ (c₂.symm (c₂ (F z)))).comp _
        (contMDiffAt_symm_of_mem_maximalAtlas hc₂ (c₂.map_source hF2)))
    have hTeq : T (c₁ (F z)) = c₂ (F z) := congrArg c₂ (c₁.left_inv hF1)
    have hT_ev : (Tinv ∘ T) =ᶠ[𝓝 (c₁ (F z))] id := by
      have hopen : IsOpen (c₁.target ∩ c₁.symm ⁻¹' c₂.source) :=
        c₁.continuousOn_symm.isOpen_inter_preimage c₁.open_target c₂.open_source
      filter_upwards [hopen.mem_nhds ⟨c₁.map_source hF1,
        show c₁.symm (c₁ (F z)) ∈ c₂.source by rw [c₁.left_inv hF1]; exact hF2⟩] with u hu
      change c₁ (c₂.symm (c₂ (c₁.symm u))) = u
      rw [c₂.left_inv hu.2, c₁.right_inv hu.1]
    have hT_bij : Function.Bijective (fderiv ℝ T (c₁ (F z))) := by
      have hcomp : (fderiv ℝ Tinv (T (c₁ (F z)))).comp (fderiv ℝ T (c₁ (F z))) =
          ContinuousLinearMap.id ℝ Euc4 := by
        rw [← fderiv_comp (c₁ (F z)) (hTeq.symm ▸ hTinv_cd.differentiableAt (by simp))
          (hT_cd.differentiableAt (by simp)), hT_ev.fderiv_eq, fderiv_id]
      have hinj : Injective (fderiv ℝ T (c₁ (F z))) := fun a b hab => by
        have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
        have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
        rw [← ha, hab, hb]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hc1F_cd : ContDiffAt ℝ ∞ (c₁ ∘ F) z :=
      contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas hc₁ hF1).comp z hF_cd)
    have hev : (c₂ ∘ F) =ᶠ[𝓝 z] (T ∘ (c₁ ∘ F)) := by
      filter_upwards [hF_cd.continuousAt.preimage_mem_nhds (c₁.open_source.mem_nhds hF1)] with w hw
      change c₂ (F w) = c₂ (c₁.symm (c₁ (F w)))
      rw [c₁.left_inv hw]
    rw [hev.fderiv_eq, fderiv_comp z (hT_cd.differentiableAt (by simp)) (hc1F_cd.differentiableAt (by simp))]
    exact hT_bij.comp hbij1
  exact ⟨hfwd e₁ e₂ he₁ he₂ h1 h2, hfwd e₂ e₁ he₂ he₁ h2 h1⟩

/-- Raw local framed map `Euc4 → M` associated to any `extM : Euc 3 × Euc 2 → M` and `q : SphereS2`. -/
def rawSphereLocalMap {M' : Type} (extM : Euc 3 × Euc 2 → M') (q : SphereS2) (z : Euc4) : M' :=
  extM (sphereLocalParam4D q (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)

/-- Change of sphere stereographic parameter preserves bijectivity of `fderiv`. -/
lemma bijective_fderiv_sphereLocal_change
    {M' : Type} [TopologicalSpace M'] [ChartedSpace Euc4 M'] [IsManifold (𝓘(ℝ, Euc4)) ∞ M']
    {extM : Euc 3 × Euc 2 → M'}
    (hext_cd : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extM)
    {x₀ q : SphereS2} (hqD : q.1 ∈ sphereLocalInvDom x₀) (v : Euc 2)
    {e : OpenPartialHomeomorph M' Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M')
    (hmem : extM (q.1, v) ∈ e.source) :
    Function.Bijective (fderiv ℝ (e ∘ rawSphereLocalMap extM q)
        (euc2ProdToEuc4 (sphereLocalCoord4D q, v))) ↔
      Function.Bijective (fderiv ℝ (e ∘ rawSphereLocalMap extM x₀)
        (euc2ProdToEuc4 (sphereLocalInv4D x₀ q.1, v))) := by
  let uq : Euc 2 := sphereLocalCoord4D q
  let sq : Euc 2 := sphereLocalInv4D x₀ q.1
  let τ : Euc 2 → Euc 2 := fun u => sphereLocalInv4D x₀ (sphereLocalParam4D q u)
  let τinv : Euc 2 → Euc 2 := fun s => sphereLocalInv4D q (sphereLocalParam4D x₀ s)
  have hq_param : sphereLocalParam4D q uq = q.1 := sphereLocalParam4D_sphereLocalCoord4D q
  have hsq_param : sphereLocalParam4D x₀ sq = q.1 := sphereLocalParam4D_sphereLocalInv4D x₀ q.2 hqD
  have hτ_uq : τ uq = sq := by dsimp only [τ, sq]; rw [hq_param]
  have hτinv_sq : τinv sq = uq := by
    dsimp only [τinv, uq]; rw [hsq_param]; exact sphereLocalInv4D_self q
  have hτ_cd : ContDiffAt ℝ ∞ τ uq :=
    ((contDiffOn_sphereLocalInv4D x₀).contDiffAt
      ((isOpen_sphereLocalInvDom x₀).mem_nhds (hq_param.symm ▸ hqD))).comp uq
      (contDiff_sphereLocalParam4D q).contDiffAt
  have hτinv_cd : ContDiffAt ℝ ∞ τinv sq :=
    ((contDiffOn_sphereLocalInv4D q).contDiffAt
      ((isOpen_sphereLocalInvDom q).mem_nhds (hsq_param.symm ▸ mem_sphereLocalInvDom_self q))).comp sq
      (contDiff_sphereLocalParam4D x₀).contDiffAt
  have hτ_inv_ev : (τinv ∘ τ) =ᶠ[𝓝 uq] id := by
    have hopen : IsOpen ((sphereLocalParam4D q) ⁻¹' sphereLocalInvDom x₀) :=
      (isOpen_sphereLocalInvDom x₀).preimage (contDiff_sphereLocalParam4D q).continuous
    filter_upwards [hopen.mem_nhds (show sphereLocalParam4D q uq ∈ sphereLocalInvDom x₀ by rw [hq_param]; exact hqD)] with u hu
    change sphereLocalInv4D q (sphereLocalParam4D x₀ (sphereLocalInv4D x₀ (sphereLocalParam4D q u))) = u
    rw [sphereLocalParam4D_sphereLocalInv4D x₀ (sphereLocalParam4D_mem_sphere_aux q u) hu,
      sphereLocalInv4D_sphereLocalParam4D q u]
  have hτ_bij : Function.Bijective (fderiv ℝ τ uq) := by
    have hcomp : (fderiv ℝ τinv (τ uq)).comp (fderiv ℝ τ uq) = ContinuousLinearMap.id ℝ (Euc 2) := by
      rw [← fderiv_comp uq (hτ_uq.symm ▸ hτinv_cd.differentiableAt (by simp))
        (hτ_cd.differentiableAt (by simp)), hτ_inv_ev.fderiv_eq, fderiv_id]
    have hinj : Injective (fderiv ℝ τ uq) := fun a b hab => by
      have ha := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a) hcomp
      have hb := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L b) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let Φτ : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (τ (euc4FstCLM z), euc4SndCLM z)
  let zq : Euc4 := euc2ProdToEuc4 (uq, v)
  let zs : Euc4 := euc2ProdToEuc4 (sq, v)
  have hzq_fst : euc4FstCLM zq = uq := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (uq, v))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hzq_snd : euc4SndCLM zq = v := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (uq, v))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hΦτ_zq : Φτ zq = zs := by
    dsimp only [Φτ, zs]; rw [hzq_fst, hzq_snd, hτ_uq]
  have hΦτ_cd : ContDiffAt ℝ ∞ Φτ zq := by
    have hτ_at : ContDiffAt ℝ ∞ τ (euc4FstCLM zq) := by rw [hzq_fst]; exact hτ_cd
    have h1 : ContDiffAt ℝ ∞ (τ ∘ euc4FstCLM) zq := hτ_at.comp zq euc4FstCLM.contDiff.contDiffAt
    exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp zq (h1.prodMk euc4SndCLM.contDiff.contDiffAt)
  have hΦτ_bij : Function.Bijective (fderiv ℝ Φτ zq) := by
    have hfd : fderiv ℝ Φτ zq =
        euc2ProdToEuc4CLM.comp (((fderiv ℝ τ uq).comp euc4FstCLM).prod euc4SndCLM) := by
      have hτ_fd : HasFDerivAt τ (fderiv ℝ τ uq) (euc4FstCLM zq) := by
        rw [hzq_fst]; exact (hτ_cd.differentiableAt (by simp)).hasFDerivAt
      have h1 : HasFDerivAt (fun z => τ (euc4FstCLM z)) ((fderiv ℝ τ uq).comp euc4FstCLM) zq :=
        hτ_fd.comp zq euc4FstCLM.hasFDerivAt
      exact (euc2ProdToEuc4CLM.hasFDerivAt.comp zq (h1.prodMk euc4SndCLM.hasFDerivAt)).fderiv
    rw [hfd]
    have hinj : Injective (euc2ProdToEuc4CLM.comp (((fderiv ℝ τ uq).comp euc4FstCLM).prod euc4SndCLM)) := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      have hz' : euc2ProdToEuc4 (fderiv ℝ τ uq (euc4FstCLM z), euc4SndCLM z) = 0 := hz
      have h0 : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
        apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod])
      have hf0 : fderiv ℝ τ uq (euc4FstCLM z) = 0 := by
        have := congrArg euc4FstCLM hz'
        simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4, h0] using this
      have hs0 : euc4SndCLM z = 0 := by
        have := congrArg euc4SndCLM hz'
        simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, h0] using this
      have hu0 : euc4FstCLM z = 0 := hτ_bij.1 (hf0.trans (map_zero _).symm)
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
      change euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = 0
      rw [hu0, hs0]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hraw0_cd : ContDiffAt ℝ ∞ (e ∘ rawSphereLocalMap extM x₀) zs := by
    have hrm_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (rawSphereLocalMap extM x₀) :=
      hext_cd.comp (((contDiff_sphereLocalParam4D x₀).comp euc4FstCLM.contDiff).prodMk
        euc4SndCLM.contDiff).contMDiff
    have hval : rawSphereLocalMap extM x₀ zs = extM (q.1, v) := by
      dsimp only [rawSphereLocalMap, zs]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hsq_param]
    exact contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas he (hval.symm ▸ hmem)).comp zs hrm_cd.contMDiffAt)
  have hev : (e ∘ rawSphereLocalMap extM q) =ᶠ[𝓝 zq] ((e ∘ rawSphereLocalMap extM x₀) ∘ Φτ) := by
    have hopen : IsOpen ((fun z : Euc4 => sphereLocalParam4D q (euc4FstCLM z)) ⁻¹' sphereLocalInvDom x₀) :=
      (isOpen_sphereLocalInvDom x₀).preimage ((contDiff_sphereLocalParam4D q).continuous.comp euc4FstCLM.continuous)
    have hzq_mem : zq ∈ (fun z : Euc4 => sphereLocalParam4D q (euc4FstCLM z)) ⁻¹' sphereLocalInvDom x₀ := by
      change sphereLocalParam4D q (euc4FstCLM zq) ∈ sphereLocalInvDom x₀
      have hf : euc4FstCLM zq = uq := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (uq, v))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf, hq_param]; exact hqD
    filter_upwards [hopen.mem_nhds hzq_mem] with z hz
    change e (extM (sphereLocalParam4D q (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) =
      e (extM (sphereLocalParam4D x₀ (euc4ToEuc2Prod (euc2ProdToEuc4 (τ (euc4FstCLM z), euc4SndCLM z))).1,
        (euc4ToEuc2Prod (euc2ProdToEuc4 (τ (euc4FstCLM z), euc4SndCLM z))).2))
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only [τ]
    rw [sphereLocalParam4D_sphereLocalInv4D x₀ (sphereLocalParam4D_mem_sphere_aux q _) hz]
    rfl
  rw [hev.fderiv_eq, fderiv_comp zq (hΦτ_zq.symm ▸ hraw0_cd.differentiableAt (by simp))
    (hΦτ_cd.differentiableAt (by simp)), hΦτ_zq]
  change Function.Bijective ((fderiv ℝ (e ∘ rawSphereLocalMap extM x₀) zs).comp (fderiv ℝ Φτ zq)) ↔ _
  constructor
  · intro hcomp
    have hsurj : Surjective (fderiv ℝ (e ∘ rawSphereLocalMap extM x₀) zs) := fun y => by
      obtain ⟨x, hx⟩ := hcomp.2 y
      exact ⟨fderiv ℝ Φτ zq x, hx⟩
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
  · intro hbij; exact hbij.comp hΦτ_bij

/-- Every globally smooth `extM : Euc 3 × Euc 2 → M` that is regular at all `(q, v) ∈ SphereS2 × ClosedD2`
is locally injective on `SphereS2 × ClosedD2`. -/
lemma locally_injective_of_regular_extMap
    {extM : Euc 3 × Euc 2 → M}
    (hext_cd : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extM)
    (hreg : ∀ (q : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (extM (q.1, v.1)) ∘ rawSphereLocalMap extM q)
        (euc2ProdToEuc4 (sphereLocalCoord4D q, v.1)))) :
    ∀ p : SphereS2 × ClosedD2, ∃ V ∈ 𝓝 p,
      Set.InjOn (fun r : SphereS2 × ClosedD2 => extM (r.1.1, r.2.1)) V := by
  rintro ⟨q, v⟩
  let e := chartAt Euc4 (extM (q.1, v.1))
  let F : Euc4 → Euc4 := e ∘ rawSphereLocalMap extM q
  let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D q, v.1)
  have hraw_val : rawSphereLocalMap extM q z₀ = extM (q.1, v.1) := by
    dsimp only [rawSphereLocalMap, z₀]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]
  have hF_cd : ContDiffAt ℝ ∞ F z₀ := by
    have hrm_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (rawSphereLocalMap extM q) :=
      hext_cd.comp (((contDiff_sphereLocalParam4D q).comp euc4FstCLM.contDiff).prodMk
        euc4SndCLM.contDiff).contMDiff
    exact contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
        (hraw_val.symm ▸ mem_chart_source Euc4 _)).comp z₀ hrm_cd.contMDiffAt)
  obtain ⟨U, hU_nhds, hU_inj⟩ := locally_injective_of_bijective_fderiv_euc4 hF_cd (hreg q v)
  let π : SphereS2 × ClosedD2 → Euc4 := fun r => euc2ProdToEuc4 (sphereLocalInv4D q r.1.1, r.2.1)
  let V_dom : Set (SphereS2 × ClosedD2) := {r | r.1.1 ∈ sphereLocalInvDom q}
  have hVdom_open : IsOpen V_dom :=
    (isOpen_sphereLocalInvDom q).preimage (continuous_subtype_val.comp continuous_fst)
  have hVdom_mem : (q, v) ∈ V_dom := mem_sphereLocalInvDom_self q
  have hπ_cont : ContinuousOn π V_dom :=
    euc2ProdToEuc4CLM.continuous.comp_continuousOn
      (((contDiffOn_sphereLocalInv4D q).continuousOn.comp
        (continuous_subtype_val.comp continuous_fst).continuousOn (fun _ hr => hr)).prodMk
        (continuous_subtype_val.comp continuous_snd).continuousOn)
  have hπ_0 : π (q, v) = z₀ := by
    dsimp only [π, z₀]; rw [sphereLocalInv4D_self]
  have hπ_nhds : π ⁻¹' U ∈ 𝓝 (q, v) :=
    (hπ_cont.continuousAt (hVdom_open.mem_nhds hVdom_mem)).preimage_mem_nhds (hπ_0.symm ▸ hU_nhds)
  have hsrc_nhds : (fun r : SphereS2 × ClosedD2 => extM (r.1.1, r.2.1)) ⁻¹' e.source ∈ 𝓝 (q, v) :=
    (hext_cd.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds (mem_chart_source Euc4 _))
  refine ⟨(V_dom ∩ π ⁻¹' U) ∩ (fun r : SphereS2 × ClosedD2 => extM (r.1.1, r.2.1)) ⁻¹' e.source,
    Filter.inter_mem (Filter.inter_mem (hVdom_open.mem_nhds hVdom_mem) hπ_nhds) hsrc_nhds, ?_⟩
  rintro r₁ ⟨⟨hr1_dom, hr1_U⟩, -⟩ r₂ ⟨⟨hr2_dom, hr2_U⟩, -⟩ hEq
  have hraw1 : rawSphereLocalMap extM q (π r₁) = extM (r₁.1.1, r₁.2.1) := by
    dsimp only [rawSphereLocalMap, π]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalInv4D q r₁.1.2 hr1_dom]
  have hraw2 : rawSphereLocalMap extM q (π r₂) = extM (r₂.1.1, r₂.2.1) := by
    dsimp only [rawSphereLocalMap, π]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalInv4D q r₂.1.2 hr2_dom]
  have hF_eq : F (π r₁) = F (π r₂) := by
    change e (rawSphereLocalMap extM q (π r₁)) = e (rawSphereLocalMap extM q (π r₂))
    rw [hraw1, hraw2]; exact congrArg e hEq
  have hπ_eq : π r₁ = π r₂ := hU_inj hr1_U hr2_U hF_eq
  have hf_eq : sphereLocalInv4D q r₁.1.1 = sphereLocalInv4D q r₂.1.1 := by
    have := congrArg euc4FstCLM hπ_eq
    simpa [π, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
  have hs_eq : r₁.2.1 = r₂.2.1 := by
    have := congrArg euc4SndCLM hπ_eq
    simpa [π, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext hs_eq)
  rw [← sphereLocalParam4D_sphereLocalInv4D q r₁.1.2 hr1_dom,
    ← sphereLocalParam4D_sphereLocalInv4D q r₂.1.2 hr2_dom, hf_eq]

/-- Local germ-level core + normal-frame straightening datum around a single transverse hit
`γ_framed (x₀.1, 0) = F_W (euc2ProdToEuc4 (x_q, 0))`. Depends ONLY on the local germ `(F_W, γ_framed)`
inside `U_loc` (independent of any global caps attached elsewhere on `SphereS2`!). -/
structure SwarmGermStraighteningData
    (F_W : Euc4 → M) (x_q : Euc 2) (U_loc : Set M)
    (x₀ : SphereS2) (ρ_germ r_germ : ℝ) (γ_framed : Euc 3 × Euc 2 → M) where
  R_chart : ℝ
  hR_pos : 0 < R_chart
  Φ : Euc4 → M
  hΦ_eq : ∀ z, Φ z = F_W (euc2ProdToEuc4 (x_q, 0) + z)
  hΦ_U : ∀ z ∈ ball (0 : Euc4) R_chart, Φ z ∈ U_loc
  hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (ball (0 : Euc4) R_chart)
  hΦ_bij : ∀ z ∈ ball (0 : Euc4) R_chart, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)
  hΦ_inj : Set.InjOn Φ (ball (0 : Euc4) R_chart)
  W_Φ : Set Euc4
  inv_Φ : M → Euc4
  hW_open : IsOpen W_Φ
  h0_W : (0 : Euc4) ∈ W_Φ
  hW_sub : W_Φ ⊆ ball (0 : Euc4) R_chart
  hΦW_open : IsOpen (Φ '' W_Φ)
  hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_Φ (Φ '' W_Φ)
  hleft : ∀ z ∈ W_Φ, inv_Φ (Φ z) = z
  hright : ∀ y ∈ Φ '' W_Φ, Φ (inv_Φ y) = y
  Ψ : SmoothDiffeo4D M
  hΨ_supp : ∀ y : M, y ∉ Φ '' W_Φ → Ψ y = y
  hΨ_maps : MapsTo Ψ (Φ '' W_Φ) (Φ '' W_Φ)
  hΨ_snd : ∀ z ∈ W_Φ, euc4SndCLM (inv_Φ (Ψ (Φ z))) = euc4SndCLM z
  r_patch : ℝ
  hr_patch : 0 < r_patch
  ρ_blend : ℝ
  hρ_blend : 0 < ρ_blend
  hρ_lt_germ : ρ_blend < ρ_germ
  hblend_dom : ball x₀.1 ρ_blend ⊆ sphereLocalInvDom x₀
  hγ_in_W : ∀ q ∈ ball x₀.1 ρ_blend, Ψ (γ_framed (q, 0)) ∈ Φ '' W_Φ
  patch₀ : Euc 2 → Euc 3
  hpatch₀_cd : ContDiffOn ℝ ∞ patch₀ (ball (0 : Euc 2) (2 * r_patch))
  hpatch₀_0 : patch₀ 0 = x₀.1
  hpatch₀_S2 : ∀ u ∈ closedBall (0 : Euc 2) r_patch, patch₀ u ∈ SphereS2
  hpatch₀_in_blend : ∀ u ∈ closedBall (0 : Euc 2) r_patch, patch₀ u ∈ ball x₀.1 (ρ_blend / 4)
  hpatch₀_core : ∀ u ∈ closedBall (0 : Euc 2) r_patch,
    Ψ (γ_framed (patch₀ u, 0)) = Φ (euc2ProdToEuc4 (0, u))
  hu_in_W : ∀ u ∈ closedBall (0 : Euc 2) r_patch, euc2ProdToEuc4 (0, u) ∈ W_Φ
  hpatch₀_inj : Set.InjOn patch₀ (closedBall (0 : Euc 2) r_patch)
  flip : Bool
  M₀_inv : Euc 2 →L[ℝ] Euc 2
  hM₀_inv_bij : Function.Bijective M₀_inv
  γ_gl2 : ℝ → (Euc 2 →L[ℝ] Euc 2)
  hγ_gl2_cd : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => γ_gl2 p.1 p.2)
  hγ_gl2_0 : γ_gl2 0 = ContinuousLinearMap.id ℝ (Euc 2)
  hγ_gl2_1 : γ_gl2 1 = M₀_inv
  hγ_gl2_bij : ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Bijective (γ_gl2 t)
  hblend_bij : ∀ q : SphereS2, q.1 ∈ ball x₀.1 ρ_blend → ∀ t ∈ Set.Icc (0 : ℝ) 1,
    let refL : Euc 2 →L[ℝ] Euc 2 :=
      if flip then fderiv ℝ swarmNormalReflect2D.toEquiv 0 else ContinuousLinearMap.id ℝ (Euc 2)
    let H1 : Euc 2 × Euc 2 → Euc4 := fun p =>
      inv_Φ (Ψ (γ_framed (sphereLocalParam4D x₀ p.1, refL (M₀_inv p.2))))
    let uq : Euc 2 := sphereLocalInv4D x₀ q.1
    Function.Bijective (fderiv ℝ (fun z : Euc4 =>
      H1 (euc4FstCLM z, 0) + (1 - t) • (H1 (euc4FstCLM z, euc4SndCLM z) - H1 (euc4FstCLM z, 0)) +
        t • euc2ProdToEuc4 (euc4SndCLM z, 0)) (euc2ProdToEuc4 (uq, 0)))

/-- Existence of a local core + normal-frame straightening datum from ANY local regular framed
germ `γ_framed` transverse to `F_W(·, 0)` at `(x₀.1, 0) ↦ F_W (x_q, 0)`. -/
theorem exists_core_and_blend_germ_in_chart
    {F_W : Euc4 → M} {UF_W : Set Euc4} {x_q : Euc 2}
    (hUF_open : IsOpen UF_W) (hxq_mem : euc2ProdToEuc4 (x_q, 0) ∈ UF_W)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_W UF_W)
    (hF_bij : ∀ z ∈ UF_W, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_W z) ∘ F_W) z))
    {U_loc : Set M} (hU_open : IsOpen U_loc) (hU_mem : F_W (euc2ProdToEuc4 (x_q, 0)) ∈ U_loc)
    (x₀ : SphereS2) {ρ_germ r_germ : ℝ} (hρ_germ : 0 < ρ_germ) (hr_germ : 0 < r_germ)
    {γ_framed : Euc 3 × Euc 2 → M}
    (hγ_cd : ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ γ_framed
      (ball x₀.1 ρ_germ ×ˢ ball (0 : Euc 2) r_germ))
    (hγ0 : γ_framed (x₀.1, 0) = F_W (euc2ProdToEuc4 (x_q, 0)))
    (hγ_reg : Function.Bijective (fderiv ℝ
      (chartAt Euc4 (γ_framed (x₀.1, 0)) ∘ fun z : Euc4 =>
        γ_framed (sphereLocalParam4D x₀ (euc4FstCLM z), euc4SndCLM z))
      (euc2ProdToEuc4 (sphereLocalCoord4D x₀, 0))))
    (htr : IsManifoldTransverseAt 4
      (fun u : Euc 2 => F_W (euc2ProdToEuc4 (x_q + u, 0)))
      (fun u : Euc 2 => γ_framed (sphereLocalParam4D x₀ u, 0))
      0 (sphereLocalCoord4D x₀)) :
    Nonempty (SwarmGermStraighteningData F_W x_q U_loc x₀ ρ_germ r_germ γ_framed) := by
  classical
  -- Step 1: Center chart `Φ(z) = F_W((x_q, 0) + z)` and extract open ball `ball 0 R_chart`
  -- on which `Φ` is regular, injective, and maps into `U_loc`.
  let base : Euc4 := euc2ProdToEuc4 (x_q, 0)
  let Φ : Euc4 → M := fun z => F_W (base + z)
  have hΦ0 : Φ 0 = F_W base := by simp [Φ]
  have hShift_cd : ContDiff ℝ ∞ (fun z : Euc4 => base + z) := contDiff_const.add contDiff_id
  have hU_pre : IsOpen ((fun z : Euc4 => base + z) ⁻¹' UF_W) :=
    hUF_open.preimage hShift_cd.continuous
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.isOpen_iff.mp hU_pre 0 (by simpa [base] using hxq_mem)
  have hΦ_cd0 : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (ball (0 : Euc4) R₀) :=
    hF_cd.comp hShift_cd.contMDiff.contMDiffOn (fun z hz => hR₀_sub hz)
  have hΦ_bij0 : ∀ z ∈ ball (0 : Euc4) R₀, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z) := by
    intro z hz
    change Function.Bijective (fderiv ℝ (fun w : Euc4 => (chartAt Euc4 (F_W (base + z)) ∘ F_W) (base + w)) z)
    rw [fderiv_comp_add_left]
    exact hF_bij (base + z) (hR₀_sub hz)
  have hΦ_loc_inj : ∃ U ∈ 𝓝 (0 : Euc4), Set.InjOn Φ U := by
    let e := chartAt Euc4 (Φ 0)
    have hcd : ContDiffAt ℝ ∞ (e ∘ Φ) 0 := contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)).comp 0
        (hΦ_cd0.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR₀_pos))))
    obtain ⟨V, hV_nhds, hV_inj⟩ := locally_injective_of_bijective_fderiv_euc4 hcd (hΦ_bij0 0 (mem_ball_self hR₀_pos))
    exact ⟨V, hV_nhds, fun a ha b hb hab => hV_inj ha hb (congrArg e hab)⟩
  obtain ⟨V_inj, hV_nhds, hV_inj⟩ := hΦ_loc_inj
  obtain ⟨R_inj, hR_inj, hB_inj⟩ := Metric.mem_nhds_iff.mp hV_nhds
  have hΦ_U_open : IsOpen (ball (0 : Euc4) R₀ ∩ Φ ⁻¹' U_loc) :=
    hΦ_cd0.continuousOn.isOpen_inter_preimage isOpen_ball hU_open
  obtain ⟨R_U, hR_U, hB_U⟩ := Metric.isOpen_iff.mp hΦ_U_open 0
    ⟨mem_ball_self hR₀_pos, show Φ 0 ∈ U_loc by rw [hΦ0]; exact hU_mem⟩
  let R_chart : ℝ := min R₀ (min R_inj R_U)
  have hR_pos : 0 < R_chart := lt_min hR₀_pos (lt_min hR_inj hR_U)
  have hB_R0 : ball (0 : Euc4) R_chart ⊆ ball (0 : Euc4) R₀ := ball_subset_ball (min_le_left _ _)
  have hΦ_U : ∀ z ∈ ball (0 : Euc4) R_chart, Φ z ∈ U_loc := fun z hz =>
    (hB_U (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz)).2
  have hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (ball (0 : Euc4) R_chart) :=
    hΦ_cd0.mono hB_R0
  have hΦ_bij : ∀ z ∈ ball (0 : Euc4) R_chart, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z) :=
    fun z hz => hΦ_bij0 z (hB_R0 hz)
  have hΦ_inj : Set.InjOn Φ (ball (0 : Euc4) R_chart) :=
    hV_inj.mono (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) |>.trans hB_inj)
  -- Extract smooth inverse `(W_Φ, inv_Φ)` on `closedBall 0 (R_chart / 2) ⊆ W_Φ ⊆ ball 0 R_chart`:
  let R_sh : ℝ := R_chart / 2
  have hR_sh : 0 < R_sh := half_pos hR_pos
  have hCB_sub : closedBall (0 : Euc4) R_sh ⊆ ball (0 : Euc4) R_chart :=
    closedBall_subset_ball (by dsimp only [R_sh]; linarith)
  obtain ⟨W_Φ, inv_Φ, hW_open, hCB_W, hW_sub, _, hΦW_open, hinv_cd, hleft, hright⟩ :=
    exists_open_diffeo_of_compact_injOn isOpen_ball (isCompact_closedBall (0 : Euc4) R_sh)
      hCB_sub hΦ_cd hΦ_bij (hΦ_inj.mono hCB_sub)
  have h0_W : (0 : Euc4) ∈ W_Φ := hCB_W (mem_closedBall_self hR_sh.le)
  -- Step 2: Invert the second coordinate of the core curve in `Φ`-coordinates and apply horizontal shear!
  let u₀ : Euc 2 := sphereLocalCoord4D x₀
  let γ_core_param : Euc 2 → M := fun u => γ_framed (sphereLocalParam4D x₀ u, 0)
  have hγp_cd_at : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ γ_core_param u₀ := by
    have hsp0 : (sphereLocalParam4D x₀ u₀, (0 : Euc 2)) = (x₀.1, 0) := by
      rw [sphereLocalParam4D_sphereLocalCoord4D]
    have hmem : (sphereLocalParam4D x₀ u₀, (0 : Euc 2)) ∈ ball x₀.1 ρ_germ ×ˢ ball (0 : Euc 2) r_germ := by
      rw [hsp0]; exact ⟨mem_ball_self hρ_germ, mem_ball_self hr_germ⟩
    exact (hγ_cd.contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hmem)).comp u₀
      (((contDiff_sphereLocalParam4D x₀).contDiffAt.prodMk contDiffAt_const).contMDiffAt)
  have hγp0 : γ_core_param u₀ = Φ 0 := by
    dsimp only [γ_core_param]; rw [sphereLocalParam4D_sphereLocalCoord4D, hγ0, hΦ0]
  have htr' : IsManifoldTransverseAt 4 (fun u : Euc 2 => Φ (euc2ProdToEuc4 (u, 0))) γ_core_param 0 u₀ := by
    have hEq : (fun u : Euc 2 => Φ (euc2ProdToEuc4 (u, 0))) =
        fun u : Euc 2 => F_W (euc2ProdToEuc4 (x_q + u, 0)) := by
      funext u; dsimp only [Φ, base]
      congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hEq]; exact htr
  let α : Euc 2 → Euc4 := fun w => inv_Φ (γ_core_param (u₀ + w))
  let α₂ : Euc 2 → Euc 2 := fun w => euc4SndCLM (α w)
  have hα_cd_at : ContDiffAt ℝ ∞ α 0 := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun w : Euc 2 => γ_core_param (u₀ + w)) 0 := by
      have hadd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc 2)) ∞ (fun w : Euc 2 => u₀ + w) 0 :=
        (contDiff_const.add contDiff_id : ContDiff ℝ ∞ (fun w : Euc 2 => u₀ + w)).contMDiff.contMDiffAt
      exact (by simpa using hγp_cd_at :
        ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ γ_core_param (u₀ + 0)).comp 0 hadd
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_Φ (γ_core_param (u₀ + 0)) := by
      rw [add_zero, hγp0]; exact hinv_cd.contMDiffAt (hΦW_open.mem_nhds ⟨0, h0_W, rfl⟩)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp 0 h1)
  have hα0 : α 0 = 0 := by
    dsimp only [α]; rw [add_zero, hγp0, hleft 0 h0_W]
  have hα₂_bij : Function.Bijective (fderiv ℝ α₂ 0) := by
    have hfd_eq : fderiv ℝ α₂ 0 = fderiv ℝ (fun u : Euc 2 => euc4SndCLM (inv_Φ (γ_core_param u))) u₀ := by
      change fderiv ℝ (fun w : Euc 2 => (fun u : Euc 2 => euc4SndCLM (inv_Φ (γ_core_param u))) (u₀ + w)) 0 = _
      rw [fderiv_comp_add_left (f := fun u : Euc 2 => euc4SndCLM (inv_Φ (γ_core_param u))), add_zero]
    rw [hfd_eq]
    exact bijective_snd_of_transverse_in_chart isOpen_ball hW_open h0_W hW_sub hΦW_open hΦ_cd hΦ_bij
      hinv_cd hleft hright hγp_cd_at hγp0 htr'
  let eα₂ : Euc 2 ≃L[ℝ] Euc 2 := ContinuousLinearEquiv.ofBijective (fderiv ℝ α₂ 0)
    (LinearMap.ker_eq_bot.mpr hα₂_bij.1) (LinearMap.range_eq_top.mpr hα₂_bij.2)
  have hα₂_cd : ContDiffAt ℝ ∞ α₂ 0 := euc4SndCLM.contDiff.contDiffAt.comp 0 hα_cd_at
  have hα₂_sf : HasStrictFDerivAt α₂ (eα₂ : Euc 2 →L[ℝ] Euc 2) 0 := hα₂_cd.hasStrictFDerivAt_fderiv (by simp)
  let loc_α₂ := hα₂_sf.toOpenPartialHomeomorph α₂
  let σ : Euc 2 → Euc 2 := loc_α₂.symm
  have hα₂_0 : α₂ 0 = 0 := by dsimp only [α₂]; rw [hα0, map_zero]
  have hσ0 : σ 0 = 0 := by
    have h1 := loc_α₂.left_inv hα₂_sf.mem_toOpenPartialHomeomorph_source
    change σ (α₂ 0) = 0 at h1; rwa [hα₂_0] at h1
  have hσ_cd_at : ContDiffAt ℝ ∞ σ 0 := by
    have h1 : ContDiffAt ℝ ∞ loc_α₂.symm (α₂ 0) := hα₂_cd.to_localInverse hα₂_sf.hasFDerivAt (by simp)
    rwa [hα₂_0] at h1
  -- Choose `r_φ > 0` where `σ`, `α ∘ σ`, `γ_core_param (u₀ + σ ·) ∈ Φ '' W_Φ`, and `α₂ (σ v) = v` all hold:
  have hφ_dom_nhds : {v : Euc 2 | v ∈ loc_α₂.target ∧
      sphereLocalParam4D x₀ (u₀ + σ v) ∈ ball x₀.1 ρ_germ ∧
      γ_core_param (u₀ + σ v) ∈ Φ '' W_Φ} ∈ 𝓝 (0 : Euc 2) := by
    have h1 : loc_α₂.target ∈ 𝓝 (0 : Euc 2) := by
      have hm := loc_α₂.map_source hα₂_sf.mem_toOpenPartialHomeomorph_source
      change α₂ 0 ∈ loc_α₂.target at hm; rw [hα₂_0] at hm
      exact loc_α₂.open_target.mem_nhds hm
    have hσ_cont : ContinuousAt σ 0 := hσ_cd_at.continuousAt
    have h2 : (fun v => sphereLocalParam4D x₀ (u₀ + σ v)) ⁻¹' ball x₀.1 ρ_germ ∈ 𝓝 (0 : Euc 2) := by
      have hc : ContinuousAt (fun v => sphereLocalParam4D x₀ (u₀ + σ v)) 0 :=
        (contDiff_sphereLocalParam4D x₀).continuous.continuousAt.comp (continuousAt_const.add hσ_cont)
      exact hc.preimage_mem_nhds (isOpen_ball.mem_nhds (by
        rw [hσ0, add_zero, sphereLocalParam4D_sphereLocalCoord4D]; exact mem_ball_self hρ_germ))
    have h3 : (fun v => γ_core_param (u₀ + σ v)) ⁻¹' (Φ '' W_Φ) ∈ 𝓝 (0 : Euc 2) := by
      have hadd : ContinuousAt (fun v : Euc 2 => u₀ + σ v) 0 := continuousAt_const.add hσ_cont
      have hγc : ContinuousAt γ_core_param (u₀ + σ 0) := by
        rw [hσ0, add_zero]; exact hγp_cd_at.continuousAt
      have hc : ContinuousAt (fun v => γ_core_param (u₀ + σ v)) 0 := hγc.comp (f := fun v => u₀ + σ v) hadd
      exact hc.preimage_mem_nhds (hΦW_open.mem_nhds (by rw [hσ0, add_zero, hγp0]; exact ⟨0, h0_W, rfl⟩))
    exact Filter.inter_mem h1 (Filter.inter_mem h2 h3)
  obtain ⟨r_φ₀, hr_φ₀, hB_φ₀⟩ := Metric.mem_nhds_iff.mp hφ_dom_nhds
  -- Prove `ContDiffOn ℝ ∞ σ (ball 0 r_φ1)` using `ContDiffOn ℝ ∞ α₂` near `0` + `bijective_of_near_linear`:
  have hα_dom_nhds : {w : Euc 2 | sphereLocalParam4D x₀ (u₀ + w) ∈ ball x₀.1 ρ_germ ∧
      γ_core_param (u₀ + w) ∈ Φ '' W_Φ} ∈ 𝓝 (0 : Euc 2) := by
    have h1 : (fun w => sphereLocalParam4D x₀ (u₀ + w)) ⁻¹' ball x₀.1 ρ_germ ∈ 𝓝 (0 : Euc 2) :=
      ((contDiff_sphereLocalParam4D x₀).continuous.continuousAt.comp
        (continuousAt_const.add continuousAt_id)).preimage_mem_nhds
        (isOpen_ball.mem_nhds (by
          change sphereLocalParam4D x₀ (u₀ + 0) ∈ ball x₀.1 ρ_germ
          rw [add_zero, sphereLocalParam4D_sphereLocalCoord4D]; exact mem_ball_self hρ_germ))
    have h2 : (fun w => γ_core_param (u₀ + w)) ⁻¹' (Φ '' W_Φ) ∈ 𝓝 (0 : Euc 2) := by
      have hadd : ContinuousAt (fun w : Euc 2 => u₀ + w) 0 := continuousAt_const.add continuousAt_id
      have hγc : ContinuousAt γ_core_param (u₀ + 0) := by rw [add_zero]; exact hγp_cd_at.continuousAt
      exact (hγc.comp (f := fun w => u₀ + w) hadd).preimage_mem_nhds
        (hΦW_open.mem_nhds (by
          change γ_core_param (u₀ + 0) ∈ Φ '' W_Φ
          rw [add_zero, hγp0]; exact ⟨0, h0_W, rfl⟩))
    exact Filter.inter_mem h1 h2
  obtain ⟨r_α, hr_α, hB_α⟩ := Metric.mem_nhds_iff.mp hα_dom_nhds
  have hα₂_cd_on : ContDiffOn ℝ ∞ α₂ (ball (0 : Euc 2) r_α) := by
    have hγ_on : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun w : Euc 2 => γ_core_param (u₀ + w))
        (ball (0 : Euc 2) r_α) := by
      refine hγ_cd.comp ?_ (fun w hw => ⟨(hB_α hw).1, mem_ball_self hr_germ⟩)
      exact (((contDiff_sphereLocalParam4D x₀).comp (contDiff_const.add contDiff_id)).prodMk
        contDiff_const).contMDiff.contMDiffOn
    exact euc4SndCLM.contDiff.comp_contDiffOn
      (contMDiffOn_iff_contDiffOn.mp (hinv_cd.comp hγ_on (fun w hw => (hB_α hw).2)))
  obtain ⟨δ_bij, hδ_bij, hnear_bij⟩ := bijective_of_near_linear (fderiv ℝ α₂ 0) hα₂_bij
  have hα₂_fd_cont : ContinuousAt (fderiv ℝ α₂) 0 :=
    (hα₂_cd_on.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self hr_α))
  have hbij_nhds : {w : Euc 2 | w ∈ ball (0 : Euc 2) r_α ∧ w ∈ loc_α₂.source ∧
      Function.Bijective (fderiv ℝ α₂ w)} ∈ 𝓝 (0 : Euc 2) := by
    have h1 : ball (0 : Euc 2) r_α ∈ 𝓝 (0 : Euc 2) := isOpen_ball.mem_nhds (mem_ball_self hr_α)
    have h2 : loc_α₂.source ∈ 𝓝 (0 : Euc 2) :=
      loc_α₂.open_source.mem_nhds hα₂_sf.mem_toOpenPartialHomeomorph_source
    have h3 : (fderiv ℝ α₂) ⁻¹' ball (fderiv ℝ α₂ 0) δ_bij ∈ 𝓝 (0 : Euc 2) :=
      hα₂_fd_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ_bij))
    exact Filter.mem_of_superset (Filter.inter_mem h1 (Filter.inter_mem h2 h3))
      fun w ⟨hw1, hw2, hw3⟩ => ⟨hw1, hw2, hnear_bij _ (by simpa [Metric.mem_ball, dist_eq_norm] using hw3)⟩
  have hσ_open_nhds : {v : Euc 2 | v ∈ loc_α₂.target ∧ σ v ∈ ball (0 : Euc 2) r_α ∧
      σ v ∈ loc_α₂.source ∧ Function.Bijective (fderiv ℝ α₂ (σ v))} ∈ 𝓝 (0 : Euc 2) := by
    have h1 : loc_α₂.target ∈ 𝓝 (0 : Euc 2) := by
      have hm := loc_α₂.map_source hα₂_sf.mem_toOpenPartialHomeomorph_source
      change α₂ 0 ∈ loc_α₂.target at hm; rw [hα₂_0] at hm
      exact loc_α₂.open_target.mem_nhds hm
    have h2 : σ ⁻¹' {w : Euc 2 | w ∈ ball (0 : Euc 2) r_α ∧ w ∈ loc_α₂.source ∧
        Function.Bijective (fderiv ℝ α₂ w)} ∈ 𝓝 (0 : Euc 2) :=
      hσ_cd_at.continuousAt.preimage_mem_nhds (hσ0.symm ▸ hbij_nhds)
    exact Filter.inter_mem h1 h2
  obtain ⟨r_φ1, hr_φ1, hB_φ1⟩ := Metric.mem_nhds_iff.mp hσ_open_nhds
  have hσ_cd_on : ContDiffOn ℝ ∞ σ (ball (0 : Euc 2) r_φ1) := by
    intro v hv
    obtain ⟨hv_tgt, hσ_ball, hσ_src, hσ_bij⟩ := hB_φ1 hv
    let w := σ v
    have hαw_v : α₂ w = v := loc_α₂.right_inv hv_tgt
    have hcd_w : ContDiffAt ℝ ∞ α₂ w := hα₂_cd_on.contDiffAt (isOpen_ball.mem_nhds hσ_ball)
    let eLw : Euc 2 ≃L[ℝ] Euc 2 := ContinuousLinearEquiv.ofBijective (fderiv ℝ α₂ w)
      (LinearMap.ker_eq_bot.mpr hσ_bij.1) (LinearMap.range_eq_top.mpr hσ_bij.2)
    have hsf_w : HasStrictFDerivAt α₂ (eLw : Euc 2 →L[ℝ] Euc 2) w := hcd_w.hasStrictFDerivAt_fderiv (by simp)
    let loc_w := hsf_w.toOpenPartialHomeomorph α₂
    have hloc_cd : ContDiffAt ℝ ∞ loc_w.symm (α₂ w) := hcd_w.to_localInverse hsf_w.hasFDerivAt (by simp)
    have hev_w : σ =ᶠ[𝓝 v] loc_w.symm := by
      have h1 : loc_w.target ∈ 𝓝 v :=
        hαw_v ▸ loc_w.open_target.mem_nhds (loc_w.map_source hsf_w.mem_toOpenPartialHomeomorph_source)
      have h2 : loc_w.symm ⁻¹' loc_α₂.source ∈ 𝓝 v :=
        (hαw_v ▸ hloc_cd.continuousAt).preimage_mem_nhds
          (loc_α₂.open_source.mem_nhds (by
            have hinv_v : loc_w.symm v = w := by
              have := loc_w.left_inv hsf_w.mem_toOpenPartialHomeomorph_source
              change loc_w.symm (α₂ w) = w at this
              rwa [hαw_v] at this
            rw [hinv_v]; exact hσ_src))
      filter_upwards [Filter.inter_mem h1 h2] with y ⟨hy1, hy2⟩
      have hαy : α₂ (loc_w.symm y) = y := loc_w.right_inv hy1
      have hleft_y := loc_α₂.left_inv hy2
      change σ (α₂ (loc_w.symm y)) = loc_w.symm y at hleft_y
      rwa [hαy] at hleft_y
    exact ((hαw_v ▸ hloc_cd).congr_of_eventuallyEq hev_w).contDiffWithinAt
  let r_φ : ℝ := min r_φ₀ r_φ1
  have hr_φ : 0 < r_φ := lt_min hr_φ₀ hr_φ1
  let φ : Euc 2 → Euc 2 := fun v => euc4FstCLM (α (σ v))
  have hφ0 : φ 0 = 0 := by dsimp only [φ]; rw [hσ0, hα0, map_zero]
  have hφ_cd : ContDiffOn ℝ ∞ φ (ball (0 : Euc 2) r_φ) := by
    have hsub1 : ball (0 : Euc 2) r_φ ⊆ ball (0 : Euc 2) r_φ1 := ball_subset_ball (min_le_right _ _)
    have hsub0 : ball (0 : Euc 2) r_φ ⊆ ball (0 : Euc 2) r_φ₀ := ball_subset_ball (min_le_left _ _)
    have hγσ_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun v => γ_core_param (u₀ + σ v))
        (ball (0 : Euc 2) r_φ) := by
      refine hγ_cd.comp ?_ (fun v hv => ⟨(hB_φ₀ (hsub0 hv)).2.1, mem_ball_self hr_germ⟩)
      exact (((contDiff_sphereLocalParam4D x₀).comp_contDiffOn
        (contDiffOn_const.add (hσ_cd_on.mono hsub1))).prodMk contDiffOn_const).contMDiffOn
    have hασ_cd : ContDiffOn ℝ ∞ (fun v => α (σ v)) (ball (0 : Euc 2) r_φ) :=
      contMDiffOn_iff_contDiffOn.mp (hinv_cd.comp hγσ_cd (fun v hv => (hB_φ₀ (hsub0 hv)).2.2))
    exact euc4FstCLM.contDiff.comp_contDiffOn hασ_cd
  -- Build horizontal shear `S₁` supported in `ball 0 R_sh`, and lift to global `Ψ : SmoothDiffeo4D M`:
  obtain ⟨S₁, r_core, hr_core, hr_core_lt, hS₁_snd, hS₁_supp, hS₁_core⟩ :=
    exists_horizontal_shear_straighten_core φ hr_φ hR_sh hφ_cd hφ0
  obtain ⟨Ψ, hΨ_chart, hΨ_supp_ball, hΨ_maps_ball⟩ :=
    exists_smoothDiffeo4D_of_chart_supported hR_sh isOpen_ball hCB_sub hΦ_cd hΦ_bij hΦ_inj S₁ hS₁_supp
  have hΨ_supp : ∀ y : M, y ∉ Φ '' W_Φ → Ψ y = y := fun y hy =>
    hΨ_supp_ball y (fun hb => hy (Set.image_mono (ball_subset_closedBall.trans hCB_W) hb))
  have hΨ_maps : MapsTo Ψ (Φ '' W_Φ) (Φ '' W_Φ) := fun y hy => by
    by_cases hyB : y ∈ Φ '' ball (0 : Euc4) R_sh
    · exact Set.image_mono (ball_subset_closedBall.trans hCB_W) (hΨ_maps_ball hyB)
    · rw [hΨ_supp_ball y hyB]; exact hy
  have hΨ_snd : ∀ z ∈ W_Φ, euc4SndCLM (inv_Φ (Ψ (Φ z))) = euc4SndCLM z := fun z hzW => by
    by_cases hzB : z ∈ closedBall (0 : Euc4) R_sh
    · rw [hΨ_chart z hzB]
      by_cases hz_ball : z ∈ ball (0 : Euc4) R_sh
      · have hS1_mem : S₁.toEquiv z ∈ closedBall (0 : Euc4) R_sh := by
          by_contra hnot
          have hz_not : S₁.toEquiv z ∉ ball (0 : Euc4) R_sh := fun h => hnot (ball_subset_closedBall h)
          have heq := S₁.toEquiv.injective (hS₁_supp (S₁.toEquiv z) hz_not)
          exact hnot (ball_subset_closedBall (heq.symm ▸ hz_ball))
        rw [hleft _ (hCB_W hS1_mem), hS₁_snd z]
      · rw [hS₁_supp z hz_ball, hleft z hzW]
    · have hnot : Φ z ∉ Φ '' ball (0 : Euc4) R_sh := by
        rintro ⟨w, hwB, hwEq⟩
        exact hzB (ball_subset_closedBall
          ((hΦ_inj (hW_sub hzW) (hCB_sub (ball_subset_closedBall hwB)) hwEq.symm) ▸ hwB))
      rw [hΨ_supp_ball (Φ z) hnot, hleft z hzW]
  -- Step 3: Compute normal derivative `M₀` of `inv_Φ ∘ Ψ ∘ γ_framed` at `(x₀.1, 0)` and extract
  -- `flip`, `M₀_inv`, `γ_gl2`, and `ρ_blend > 0` where the blended Jacobian is bijective!
  let γ_a : Euc 2 × Euc 2 → Euc4 := fun p => inv_Φ (Ψ (γ_framed (sphereLocalParam4D x₀ p.1, p.2)))
  have hγa_cd_at : ContDiffAt ℝ ∞ (fun z : Euc4 => γ_a (euc4FstCLM z, euc4SndCLM z))
      (euc2ProdToEuc4 (u₀, 0)) := by
    let z₀ : Euc4 := euc2ProdToEuc4 (u₀, 0)
    have hsp0 : (sphereLocalParam4D x₀ (euc4FstCLM z₀), euc4SndCLM z₀) = (x₀.1, 0) := by
      have hf : euc4FstCLM z₀ = u₀ := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀, 0))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hs : euc4SndCLM z₀ = 0 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀, 0))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf, hs, sphereLocalParam4D_sphereLocalCoord4D]
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (fun z : Euc4 => γ_framed (sphereLocalParam4D x₀ (euc4FstCLM z), euc4SndCLM z)) z₀ := by
      have hmem : (sphereLocalParam4D x₀ (euc4FstCLM z₀), euc4SndCLM z₀) ∈
          ball x₀.1 ρ_germ ×ˢ ball (0 : Euc 2) r_germ := by
        rw [hsp0]; exact ⟨mem_ball_self hρ_germ, mem_ball_self hr_germ⟩
      exact (hγ_cd.contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hmem)).comp z₀
        (((contDiff_sphereLocalParam4D x₀).comp euc4FstCLM.contDiff).prodMk
          euc4SndCLM.contDiff).contMDiff.contMDiffAt
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun z : Euc4 => Ψ (γ_framed (sphereLocalParam4D x₀ (euc4FstCLM z), euc4SndCLM z))) z₀ :=
      Ψ.contMDiff_fwd.contMDiffAt.comp z₀ h1
    have hval : Ψ (γ_framed (sphereLocalParam4D x₀ (euc4FstCLM z₀), euc4SndCLM z₀)) ∈ Φ '' W_Φ := by
      rw [hsp0, hγ0, ← hΦ0]; exact hΨ_maps ⟨0, h0_W, rfl⟩
    exact contMDiffAt_iff_contDiffAt.mp ((hinv_cd.contMDiffAt (hΦW_open.mem_nhds hval)).comp z₀ h2)
  have hγa_bij0 : Function.Bijective (fderiv ℝ (fun z : Euc4 => γ_a (euc4FstCLM z, euc4SndCLM z))
      (euc2ProdToEuc4 (u₀, 0))) := by
    let z₀ : Euc4 := euc2ProdToEuc4 (u₀, 0)
    let rawG : Euc4 → M := fun z => γ_framed (sphereLocalParam4D x₀ (euc4FstCLM z), euc4SndCLM z)
    have hrawG0 : rawG z₀ = Φ 0 := by
      dsimp only [rawG, z₀]
      have hf : euc4FstCLM (euc2ProdToEuc4 (u₀, 0)) = u₀ := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀, 0))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hs : euc4SndCLM (euc2ProdToEuc4 (u₀, 0)) = 0 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀, 0))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf, hs, sphereLocalParam4D_sphereLocalCoord4D, hγ0, hΦ0]
    have hΨ0 : Ψ (Φ 0) = Φ 0 := by
      have h00' : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      have hS0 : S₁.toEquiv 0 = 0 := by
        have h := hS₁_core 0 (by simp [hr_core.le])
        rw [hφ0, h00'] at h; exact h
      rw [hΨ_chart 0 (mem_closedBall_self hR_sh.le), hS0]
    have hrawG_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ rawG z₀ := by
      have hmem : (sphereLocalParam4D x₀ (euc4FstCLM z₀), euc4SndCLM z₀) ∈
          ball x₀.1 ρ_germ ×ˢ ball (0 : Euc 2) r_germ := by
        have hf : euc4FstCLM z₀ = u₀ := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀, 0))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hs : euc4SndCLM z₀ = 0 := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀, 0))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hf, hs, sphereLocalParam4D_sphereLocalCoord4D]
        exact ⟨mem_ball_self hρ_germ, mem_ball_self hr_germ⟩
      exact (hγ_cd.contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hmem)).comp z₀
        (((contDiff_sphereLocalParam4D x₀).comp euc4FstCLM.contDiff).prodMk
          euc4SndCLM.contDiff).contMDiff.contMDiffAt
    let e := chartAt Euc4 (Φ 0)
    let T : Euc4 → Euc4 := inv_Φ ∘ Ψ ∘ e.symm
    let Tinv : Euc4 → Euc4 := e ∘ Ψ.symm ∘ Φ
    have hT_cd : ContDiffAt ℝ ∞ T (e (Φ 0)) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm (e (Φ 0)) :=
        contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
          (e.map_source (mem_chart_source Euc4 _))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv_Φ ∘ Ψ) (Φ 0) :=
        (hinv_cd.contMDiffAt (hΦW_open.mem_nhds (hΨ0.symm ▸ ⟨0, h0_W, rfl⟩))).comp _
          Ψ.contMDiff_fwd.contMDiffAt
      exact contMDiffAt_iff_contDiffAt.mp
        ((by rw [e.left_inv (mem_chart_source Euc4 _)]; exact h2 :
          ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv_Φ ∘ Ψ) (e.symm (e (Φ 0)))).comp _ h1)
    have hTinv_cd : ContDiffAt ℝ ∞ Tinv 0 := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ.symm ∘ Φ) 0 :=
        Ψ.contMDiff_bwd.contMDiffAt.comp 0 (hΦ_cd.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR_pos)))
      have hval : (Ψ.symm ∘ Φ) 0 = Φ 0 := by
        change Ψ.toHomeomorph.symm (Φ 0) = Φ 0; conv_lhs => rw [← hΨ0]; exact Ψ.toHomeomorph.symm_apply_apply _
      exact contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
          (hval.symm ▸ mem_chart_source Euc4 _)).comp 0 h1)
    have hTeq : T (e (Φ 0)) = 0 := by
      change inv_Φ (Ψ (e.symm (e (Φ 0)))) = 0
      rw [e.left_inv (mem_chart_source Euc4 _), hΨ0, hleft 0 h0_W]
    have hT_ev : (Tinv ∘ T) =ᶠ[𝓝 (e (Φ 0))] id := by
      have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (Φ '' W_Φ)) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target hΦW_open
      filter_upwards [hopen.mem_nhds ⟨e.map_source (mem_chart_source Euc4 _),
        show e.symm (e (Φ 0)) ∈ Φ '' W_Φ by rw [e.left_inv (mem_chart_source Euc4 _)]; exact ⟨0, h0_W, rfl⟩⟩] with w hw
      change e (Ψ.toHomeomorph.symm (Φ (inv_Φ (Ψ.toHomeomorph (e.symm w))))) = w
      rw [hright _ (hΨ_maps hw.2), Ψ.toHomeomorph.symm_apply_apply, e.right_inv hw.1]
    have hT_bij : Function.Bijective (fderiv ℝ T (e (Φ 0))) := by
      have hcomp : (fderiv ℝ Tinv (T (e (Φ 0)))).comp (fderiv ℝ T (e (Φ 0))) =
          ContinuousLinearMap.id ℝ Euc4 := by
        rw [← fderiv_comp (e (Φ 0)) (hTeq.symm ▸ hTinv_cd.differentiableAt (by simp))
          (hT_cd.differentiableAt (by simp)), hT_ev.fderiv_eq, fderiv_id]
      have hinj : Injective (fderiv ℝ T (e (Φ 0))) := fun a b hab => by
        have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
        have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
        rw [← ha, hab, hb]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hev : (fun z : Euc4 => γ_a (euc4FstCLM z, euc4SndCLM z)) =ᶠ[𝓝 z₀] (T ∘ (e ∘ rawG)) := by
      filter_upwards [hrawG_cd.continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds (hrawG0.symm ▸ mem_chart_source Euc4 _))] with z hz
      change inv_Φ (Ψ (rawG z)) = inv_Φ (Ψ (e.symm (e (rawG z))))
      rw [e.left_inv hz]
    have heraw_cd : ContDiffAt ℝ ∞ (e ∘ rawG) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
          (hrawG0.symm ▸ mem_chart_source Euc4 _)).comp z₀ hrawG_cd)
    have hreg0 : Function.Bijective (fderiv ℝ (e ∘ rawG) z₀) := by
      simpa only [e, rawG, z₀, hγ0, hΦ0] using hγ_reg
    rw [hev.fderiv_eq, fderiv_comp z₀ (by change DifferentiableAt ℝ T (e (rawG z₀)); rw [hrawG0]; exact hT_cd.differentiableAt (by simp))
      (heraw_cd.differentiableAt (by simp)), show (e ∘ rawG) z₀ = e (Φ 0) from congrArg e hrawG0]
    exact hT_bij.comp hreg0
  -- Choose `r_cb > 0` (`r_cb ≤ min r_core r_φ`) so that on `closedBall 0 r_cb`,
  -- `α (σ v) ∈ ball 0 R_sh` (and hence `Ψ (γ_core_param (u₀ + σ v)) = Φ (0, v)`):
  have hασ_cont0 : ContinuousAt (fun v : Euc 2 => α (σ v)) 0 := by
    have h1 : ContinuousAt (fun v : Euc 2 => α (σ v)) 0 :=
      (by rw [hσ0]; exact hα_cd_at.continuousAt : ContinuousAt α (σ 0)).comp hσ_cd_at.continuousAt
    exact h1
  have hασ_mem_nhds : (fun v : Euc 2 => α (σ v)) ⁻¹' ball (0 : Euc4) R_sh ∈ 𝓝 (0 : Euc 2) :=
    hασ_cont0.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hσ0, hα0]; exact mem_ball_self hR_sh))
  obtain ⟨r_cb0, hr_cb0, hB_cb0⟩ := Metric.mem_nhds_iff.mp hασ_mem_nhds
  let r_cb : ℝ := min (r_core / 2) (min (r_φ / 2) (r_cb0 / 2))
  have hr_cb : 0 < r_cb := lt_min (half_pos hr_core) (lt_min (half_pos hr_φ) (half_pos hr_cb0))
  have hcb_lt_rφ : r_cb < r_φ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_φ))
  have hcb_le_core : r_cb ≤ r_core := (min_le_left _ _).trans (half_lt_self hr_core).le
  have hcb_lt_cb0 : r_cb < r_cb0 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_cb0))
  have hΨ_line : ∀ v ∈ closedBall (0 : Euc 2) r_cb,
      Ψ (γ_framed (sphereLocalParam4D x₀ (u₀ + σ v), 0)) = Φ (euc2ProdToEuc4 (0, v)) := fun v hv => by
    have hv_norm : ‖v‖ ≤ r_cb := mem_closedBall_zero_iff.mp hv
    have hv_φ : v ∈ ball (0 : Euc 2) r_φ := mem_ball_zero_iff.mpr (hv_norm.trans_lt hcb_lt_rφ)
    have hv_φ0 : v ∈ ball (0 : Euc 2) r_φ₀ := ball_subset_ball (min_le_left _ _) hv_φ
    have hα_ball : α (σ v) ∈ ball (0 : Euc4) R_sh := hB_cb0 (mem_ball_zero_iff.mpr (hv_norm.trans_lt hcb_lt_cb0))
    have hα_eq : α (σ v) = euc2ProdToEuc4 (φ v, v) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (α (σ v))]
      congr 1; apply Prod.ext
      · rfl
      · exact loc_α₂.right_inv (hB_φ₀ hv_φ0).1
    have hγ_eq : γ_framed (sphereLocalParam4D x₀ (u₀ + σ v), 0) = Φ (α (σ v)) :=
      (hright _ (hB_φ₀ hv_φ0).2.2).symm
    rw [hγ_eq, hΨ_chart _ (ball_subset_closedBall hα_ball), hα_eq,
      hS₁_core v (hv_norm.trans hcb_le_core)]
  have h0v_in_W : ∀ v ∈ closedBall (0 : Euc 2) r_cb, euc2ProdToEuc4 (0, v) ∈ W_Φ := fun v hv => by
    apply hCB_W
    rw [mem_closedBall_zero_iff]
    have hnorm : ‖euc2ProdToEuc4 ((0 : Euc 2), v)‖ = ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    exact (mem_closedBall_zero_iff.mp hv).trans (hcb_le_core.trans (hr_core_lt.le.trans (min_le_right _ _)))
  have hγa_line : ∀ v ∈ closedBall (0 : Euc 2) r_cb, γ_a (u₀ + σ v, 0) = euc2ProdToEuc4 (0, v) := fun v hv => by
    dsimp only [γ_a]
    rw [hΨ_line v hv, hleft _ (h0v_in_W v hv)]
  -- Compute core derivative: `euc4FstCLM ∘ fderiv γ_a (u₀, 0) ∘ inc₁ = 0` and `euc4SndCLM ∘ ...` is bijective!
  let z₀ : Euc4 := euc2ProdToEuc4 (u₀, 0)
  let inc₁ : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp
    ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  let inc₂ : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp
    ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
  have hσ_fderiv_bij : Function.Bijective (fderiv ℝ σ 0) := by
    have hcomp : (fderiv ℝ α₂ (σ 0)).comp (fderiv ℝ σ 0) = ContinuousLinearMap.id ℝ (Euc 2) := by
      have hev : (α₂ ∘ σ) =ᶠ[𝓝 (0 : Euc 2)] id := by
        filter_upwards [(isOpen_ball (x := (0 : Euc 2)) (ε := r_cb)).mem_nhds (mem_ball_self hr_cb)] with v hv
        have hv0 : v ∈ ball (0 : Euc 2) r_φ₀ :=
          ball_subset_ball (min_le_left _ _) (ball_subset_ball hcb_lt_rφ.le hv)
        exact loc_α₂.right_inv (hB_φ₀ hv0).1
      rw [← fderiv_comp 0 (hσ0.symm ▸ hα₂_cd.differentiableAt (by simp)) (hσ_cd_at.differentiableAt (by simp)),
        hev.fderiv_eq, fderiv_id]
    have hinj : Injective (fderiv ℝ σ 0) := fun a b hab => by
      have ha := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a) hcomp
      have hb := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L b) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hline_fderiv : ((fderiv ℝ (fun z : Euc4 => γ_a (euc4FstCLM z, euc4SndCLM z)) z₀).comp inc₁).comp
      (fderiv ℝ σ 0) = inc₂ := by
    have h1 : HasFDerivAt (fun v : Euc 2 => euc2ProdToEuc4 (u₀ + σ v, 0))
        (inc₁.comp (fderiv ℝ σ 0)) 0 := by
      have hadd : HasFDerivAt (fun v : Euc 2 => u₀ + σ v) (fderiv ℝ σ 0) 0 :=
        ((hσ_cd_at.differentiableAt (by simp)).hasFDerivAt).const_add u₀
      exact (euc2ProdToEuc4CLM.hasFDerivAt.comp 0 (hadd.prodMk (hasFDerivAt_const 0 0)))
    have hval0 : euc2ProdToEuc4 (u₀ + σ 0, 0) = z₀ := by dsimp only [z₀]; rw [hσ0, add_zero]
    have h2 : HasFDerivAt (fun z : Euc4 => γ_a (euc4FstCLM z, euc4SndCLM z))
        (fderiv ℝ (fun z : Euc4 => γ_a (euc4FstCLM z, euc4SndCLM z)) z₀) (euc2ProdToEuc4 (u₀ + σ 0, 0)) := by
      rw [hval0]; exact (hγa_cd_at.differentiableAt (by simp)).hasFDerivAt
    have hcomp_fd : fderiv ℝ ((fun z : Euc4 => γ_a (euc4FstCLM z, euc4SndCLM z)) ∘
        fun v : Euc 2 => euc2ProdToEuc4 (u₀ + σ v, 0)) 0 =
        (fderiv ℝ (fun z : Euc4 => γ_a (euc4FstCLM z, euc4SndCLM z)) z₀).comp (inc₁.comp (fderiv ℝ σ 0)) :=
      (h2.comp 0 h1).fderiv
    have hev : (fun v : Euc 2 => γ_a (euc4FstCLM (euc2ProdToEuc4 (u₀ + σ v, 0)),
        euc4SndCLM (euc2ProdToEuc4 (u₀ + σ v, 0)))) =ᶠ[𝓝 (0 : Euc 2)] fun v : Euc 2 => inc₂ v := by
      filter_upwards [(isOpen_ball (x := (0 : Euc 2)) (ε := r_cb)).mem_nhds (mem_ball_self hr_cb)] with v hv
      have hf : euc4FstCLM (euc2ProdToEuc4 (u₀ + σ v, 0)) = u₀ + σ v := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀ + σ v, 0))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hs : euc4SndCLM (euc2ProdToEuc4 (u₀ + σ v, 0)) = 0 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀ + σ v, 0))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf, hs, hγa_line v (ball_subset_closedBall hv)]
      rfl
    have hfd_eq : fderiv ℝ (fun v : Euc 2 => γ_a (euc4FstCLM (euc2ProdToEuc4 (u₀ + σ v, 0)),
        euc4SndCLM (euc2ProdToEuc4 (u₀ + σ v, 0)))) 0 = inc₂ := by
      rw [hev.fderiv_eq, inc₂.fderiv]
    rw [ContinuousLinearMap.comp_assoc, ← hcomp_fd]; exact hfd_eq
  have hcore_fst0 : ∀ u : Euc 2,
      euc4FstCLM (fderiv ℝ (fun z : Euc4 => γ_a (euc4FstCLM z, euc4SndCLM z)) z₀
        (euc2ProdToEuc4 (u, 0))) = 0 := fun u => by
    obtain ⟨v, hv⟩ := hσ_fderiv_bij.2 u
    have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc4 => euc4FstCLM (L v)) hline_fderiv
    simp only [ContinuousLinearMap.comp_apply, hv] at h1
    change euc4FstCLM (fderiv ℝ (fun z : Euc4 => γ_a (euc4FstCLM z, euc4SndCLM z)) z₀
      (euc2ProdToEuc4 (u, 0))) = euc4FstCLM (euc2ProdToEuc4 (0, v)) at h1
    rw [h1]; change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, v))).1 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hcore_snd_bij : Function.Bijective (fun u : Euc 2 =>
      euc4SndCLM (fderiv ℝ (fun z : Euc4 => γ_a (euc4FstCLM z, euc4SndCLM z)) z₀
        (euc2ProdToEuc4 (u, 0)))) := by
    let L : Euc 2 →L[ℝ] Euc 2 := euc4SndCLM.comp
      ((fderiv ℝ (fun z : Euc4 => γ_a (euc4FstCLM z, euc4SndCLM z)) z₀).comp inc₁)
    have hsurj : Surjective L := fun v => by
      refine ⟨fderiv ℝ σ 0 v, ?_⟩
      have h1 := congrArg (fun T : Euc 2 →L[ℝ] Euc4 => euc4SndCLM (T v)) hline_fderiv
      simp only [ContinuousLinearMap.comp_apply] at h1
      change euc4SndCLM (fderiv ℝ (fun z : Euc4 => γ_a (euc4FstCLM z, euc4SndCLM z)) z₀
        (euc2ProdToEuc4 (fderiv ℝ σ 0 v, 0))) = euc4SndCLM (euc2ProdToEuc4 (0, v)) at h1
      change euc4SndCLM (fderiv ℝ (fun z : Euc4 => γ_a (euc4FstCLM z, euc4SndCLM z)) z₀
        (euc2ProdToEuc4 (fderiv ℝ σ 0 v, 0))) = v
      rw [h1]; change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, v))).2 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) rfl).mpr hsurj, hsurj⟩
  -- Step 4: Extract `M_raw`, `flip`, `M₀_inv`, and `GL⁺(2, ℝ)` path `γ_gl2`:
  let M_raw : Euc 2 →L[ℝ] Euc 2 := euc4FstCLM.comp
    ((fderiv ℝ (fun z : Euc4 => γ_a (euc4FstCLM z, euc4SndCLM z)) z₀).comp inc₂)
  have hM_raw_bij : Function.Bijective M_raw :=
    bijective_fst_of_bijective_euc4_and_core_vertical hγa_bij0 hcore_fst0
  have hdet_raw_ne : det2D M_raw ≠ 0 := det2D_ne_zero_of_bijective hM_raw_bij
  let flip : Bool := decide (det2D M_raw < 0)
  let refL : Euc 2 →L[ℝ] Euc 2 :=
    if flip then fderiv ℝ swarmNormalReflect2D.toEquiv 0 else ContinuousLinearMap.id ℝ (Euc 2)
  have hrefL_bij : Function.Bijective refL := by
    dsimp only [refL]; split_ifs
    · exact swarmNormalReflect2D.bijective_fderiv 0
    · exact Function.bijective_id
  let M₀ : Euc 2 →L[ℝ] Euc 2 := M_raw.comp refL
  have hM₀_bij : Function.Bijective M₀ := hM_raw_bij.comp hrefL_bij
  have hdet_M₀_pos : 0 < det2D M₀ := by
    by_cases hneg : det2D M_raw < 0
    · have href : refL = fderiv ℝ swarmNormalReflect2D.toEquiv 0 := by
        dsimp only [refL, flip]; simp [hneg]
      dsimp only [M₀]; rw [href, det2D_comp_reflect]; linarith
    · have href : refL = ContinuousLinearMap.id ℝ (Euc 2) := by
        dsimp only [refL, flip]; simp [hneg]
      dsimp only [M₀]; rw [href, ContinuousLinearMap.comp_id]
      exact lt_of_le_of_ne (not_lt.mp hneg) hdet_raw_ne.symm
  let eM₀ : Euc 2 ≃L[ℝ] Euc 2 := ContinuousLinearEquiv.ofBijective M₀
    (LinearMap.ker_eq_bot.mpr hM₀_bij.1) (LinearMap.range_eq_top.mpr hM₀_bij.2)
  let M₀_inv : Euc 2 →L[ℝ] Euc 2 := (eM₀.symm : Euc 2 →L[ℝ] Euc 2)
  have hM₀_inv_bij : Function.Bijective M₀_inv := eM₀.symm.bijective
  have hdet_comp : ∀ A B : Euc 2 →L[ℝ] Euc 2, det2D (A.comp B) = det2D A * det2D B := fun A B => by
    have hBe0 : A (B euc2E0) = B euc2E0 0 • A euc2E0 + B euc2E0 1 • A euc2E1 := by
      conv_lhs => rw [euc2_decomp (B euc2E0)]
      simp [map_add, map_smul]
    have hBe1 : A (B euc2E1) = B euc2E1 0 • A euc2E0 + B euc2E1 1 • A euc2E1 := by
      conv_lhs => rw [euc2_decomp (B euc2E1)]
      simp [map_add, map_smul]
    unfold det2D
    simp only [ContinuousLinearMap.comp_apply, hBe0, hBe1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdet_inv_pos : 0 < det2D M₀_inv := by
    have hmul : det2D M₀ * det2D M₀_inv = 1 := by
      rw [← hdet_comp]
      have hid : M₀.comp M₀_inv = ContinuousLinearMap.id ℝ (Euc 2) :=
        ContinuousLinearMap.ext fun v => eM₀.apply_symm_apply v
      rw [hid]; unfold det2D; norm_num [euc2E0, euc2E1]
    nlinarith
  obtain ⟨γ_gl2, hγ_gl2_cd, hγ_gl2_0, hγ_gl2_1, hγ_gl2_bij⟩ :=
    exists_gl2_pos_path_to_id M₀_inv hdet_inv_pos
  -- Step 5: Openness of bijectivity of the blended Jacobian around `(u₀, t)` for all `t ∈ [0, 1]`!
  let H1 : Euc 2 × Euc 2 → Euc4 := fun p =>
    inv_Φ (Ψ (γ_framed (sphereLocalParam4D x₀ p.1, refL (M₀_inv p.2))))
  let g1 : Euc4 → Euc4 := fun z => H1 (euc4FstCLM z, euc4SndCLM z)
  let g1_0 : Euc4 → Euc4 := fun z => H1 (euc4FstCLM z, 0)
  let Tlin : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((refL.comp M₀_inv).comp euc4SndCLM))
  have hg1_eq : g1 = (fun z : Euc4 => γ_a (euc4FstCLM z, euc4SndCLM z)) ∘ Tlin := by
    funext z
    have hT_z : Tlin z = euc2ProdToEuc4 (euc4FstCLM z, refL (M₀_inv (euc4SndCLM z))) := rfl
    change inv_Φ (Ψ (γ_framed (sphereLocalParam4D x₀ (euc4FstCLM z), refL (M₀_inv (euc4SndCLM z))))) =
      inv_Φ (Ψ (γ_framed (sphereLocalParam4D x₀ (euc4FstCLM (Tlin z)), euc4SndCLM (Tlin z))))
    rw [hT_z]
    have hf : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z, refL (M₀_inv (euc4SndCLM z)))) = euc4FstCLM z := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hs : euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM z, refL (M₀_inv (euc4SndCLM z)))) =
        refL (M₀_inv (euc4SndCLM z)) := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hf, hs]
  have hTlin_z0 : Tlin z₀ = z₀ := by
    dsimp only [Tlin, z₀]
    have hf : euc4FstCLM (euc2ProdToEuc4 (u₀, 0)) = u₀ := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀, 0))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hs : euc4SndCLM (euc2ProdToEuc4 (u₀, 0)) = 0 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀, 0))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    change euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 (u₀, 0)),
      refL (M₀_inv (euc4SndCLM (euc2ProdToEuc4 (u₀, 0))))) = euc2ProdToEuc4 (u₀, 0)
    rw [hf, hs, map_zero, map_zero]
  have hg1_cd_at : ContDiffAt ℝ ∞ g1 z₀ := by
    rw [hg1_eq]
    have hγa_at : ContDiffAt ℝ ∞ (fun z : Euc4 => γ_a (euc4FstCLM z, euc4SndCLM z)) (Tlin z₀) := by
      rw [hTlin_z0]; exact hγa_cd_at
    exact hγa_at.comp z₀ Tlin.contDiff.contDiffAt
  obtain ⟨s_g1, hs_g1, hg1_cd_s⟩ := hg1_cd_at.contDiffOn (m := (2 : WithTop ℕ∞)) (by simp) (by simp)
  obtain ⟨r_g1, hr_g1, hbr_g1⟩ := Metric.mem_nhds_iff.mp hs_g1
  have hg1_cd_on : ContDiffOn ℝ 2 g1 (ball z₀ r_g1) := hg1_cd_s.mono hbr_g1
  let P₁ : Euc4 →L[ℝ] Euc4 := inc₁.comp euc4FstCLM
  let P₂ : Euc4 →L[ℝ] Euc4 := inc₂.comp euc4SndCLM
  let J : Euc 2 × ℝ → (Euc4 →L[ℝ] Euc4) := fun ut =>
    (fderiv ℝ g1 (euc2ProdToEuc4 (ut.1, 0))).comp P₁ +
      (1 - ut.2) • ((fderiv ℝ g1 (euc2ProdToEuc4 (ut.1, 0))).comp P₂) +
      ut.2 • (inc₁.comp euc4SndCLM)
  have hJ_eq_fderiv : ∀ u ∈ ball u₀ r_g1, ∀ t : ℝ,
      fderiv ℝ (fun z : Euc4 =>
        H1 (euc4FstCLM z, 0) + (1 - t) • (H1 (euc4FstCLM z, euc4SndCLM z) - H1 (euc4FstCLM z, 0)) +
          t • euc2ProdToEuc4 (euc4SndCLM z, 0)) (euc2ProdToEuc4 (u, 0)) = J (u, t) := by
    intro u hu t
    let zu : Euc4 := euc2ProdToEuc4 (u, 0)
    have hzu_mem : zu ∈ ball z₀ r_g1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
      have hsub : zu - z₀ = euc2ProdToEuc4 (u - u₀, 0) := by
        ext i; fin_cases i <;> simp [zu, z₀, euc2ProdToEuc4]
      rw [hsub]
      have hn : ‖euc2ProdToEuc4 (u - u₀, (0 : Euc 2))‖ = ‖u - u₀‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      rwa [hn]
    have hg1_diff : DifferentiableAt ℝ g1 zu :=
      (hg1_cd_on.contDiffAt (isOpen_ball.mem_nhds hzu_mem)).differentiableAt (by simp)
    have hP1_zu : P₁ zu = zu := by
      dsimp only [P₁, inc₁, zu]
      change euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 (u, 0)), 0) = euc2ProdToEuc4 (u, 0)
      have hf : euc4FstCLM (euc2ProdToEuc4 (u, 0)) = u := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf]
    have hg1_0_eq : g1_0 = g1 ∘ P₁ := by
      funext z
      have hPz : P₁ z = euc2ProdToEuc4 (euc4FstCLM z, 0) := rfl
      change H1 (euc4FstCLM z, 0) = H1 (euc4FstCLM (P₁ z), euc4SndCLM (P₁ z))
      rw [hPz]
      have hf : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z, 0)) = euc4FstCLM z := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hs : euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM z, 0)) = 0 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf, hs]
    have hfd_g1_0 : HasFDerivAt g1_0 ((fderiv ℝ g1 zu).comp P₁) zu := by
      rw [hg1_0_eq]; exact (hP1_zu.symm ▸ hg1_diff.hasFDerivAt).comp zu P₁.hasFDerivAt
    have hsub_P : ContinuousLinearMap.id ℝ Euc4 - P₁ = P₂ := by
      ext z i
      have hsplit : z = P₁ z + P₂ z := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
        change euc2ProdToEuc4CLM (euc4FstCLM z, euc4SndCLM z) =
          euc2ProdToEuc4CLM (euc4FstCLM z, 0) + euc2ProdToEuc4CLM (0, euc4SndCLM z)
        rw [← map_add]; congr 1; apply Prod.ext <;> simp
      have hEq : z - P₁ z = P₂ z := sub_eq_of_eq_add' hsplit
      exact congrArg (fun x : Euc4 => x i) hEq
    have hfd_diff : HasFDerivAt (fun z => g1 z - g1_0 z) ((fderiv ℝ g1 zu).comp P₂) zu := by
      have h1 := hg1_diff.hasFDerivAt.sub hfd_g1_0
      have hL : fderiv ℝ g1 zu - (fderiv ℝ g1 zu).comp P₁ = (fderiv ℝ g1 zu).comp P₂ := by
        rw [← hsub_P, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
      rwa [hL] at h1
    have hfd_lin : HasFDerivAt (fun z : Euc4 => euc2ProdToEuc4 (euc4SndCLM z, 0))
        (inc₁.comp euc4SndCLM) zu :=
      (inc₁.comp euc4SndCLM).hasFDerivAt
    exact ((hfd_g1_0.add (hfd_diff.const_smul (1 - t))).add (hfd_lin.const_smul t)).fderiv
  have hJ_bij0 : ∀ t : ℝ, Function.Bijective (J (u₀, t)) := fun t => by
    have hfd_g1_0 : fderiv ℝ g1 z₀ =
        (fderiv ℝ (fun z : Euc4 => γ_a (euc4FstCLM z, euc4SndCLM z)) z₀).comp Tlin := by
      rw [hg1_eq, fderiv_comp z₀ (hTlin_z0.symm ▸ hγa_cd_at.differentiableAt (by simp))
        Tlin.differentiableAt, hTlin_z0, Tlin.fderiv]
    have hP1_inc1 : ∀ u : Euc 2, P₁ (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := fun u => by
      dsimp only [P₁, inc₁]
      change euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 (u, 0)), 0) = euc2ProdToEuc4 (u, 0)
      have hf : euc4FstCLM (euc2ProdToEuc4 (u, 0)) = u := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf]
    have hP2_inc1 : ∀ u : Euc 2, P₂ (euc2ProdToEuc4 (u, 0)) = 0 := fun u => by
      dsimp only [P₂, inc₂]
      change euc2ProdToEuc4 (0, euc4SndCLM (euc2ProdToEuc4 (u, 0))) = 0
      have hs : euc4SndCLM (euc2ProdToEuc4 (u, 0)) = 0 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hs]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    have hP1_inc2 : ∀ v : Euc 2, P₁ (euc2ProdToEuc4 (0, v)) = 0 := fun v => by
      dsimp only [P₁, inc₁]
      change euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 (0, v)), 0) = 0
      have hf : euc4FstCLM (euc2ProdToEuc4 (0, v)) = 0 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, v))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    have hP2_inc2 : ∀ v : Euc 2, P₂ (euc2ProdToEuc4 (0, v)) = euc2ProdToEuc4 (0, v) := fun v => by
      dsimp only [P₂, inc₂]
      change euc2ProdToEuc4 (0, euc4SndCLM (euc2ProdToEuc4 (0, v))) = euc2ProdToEuc4 (0, v)
      have hs : euc4SndCLM (euc2ProdToEuc4 (0, v)) = v := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, v))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hs]
    have hTlin_inc1 : ∀ u : Euc 2, Tlin (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := fun u => by
      dsimp only [Tlin]
      change euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 (u, 0)),
        refL (M₀_inv (euc4SndCLM (euc2ProdToEuc4 (u, 0))))) = euc2ProdToEuc4 (u, 0)
      have hf : euc4FstCLM (euc2ProdToEuc4 (u, 0)) = u := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hs : euc4SndCLM (euc2ProdToEuc4 (u, 0)) = 0 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf, hs, map_zero, map_zero]
    have hTlin_inc2 : ∀ v : Euc 2, Tlin (euc2ProdToEuc4 (0, v)) = euc2ProdToEuc4 (0, refL (M₀_inv v)) := fun v => by
      dsimp only [Tlin]
      change euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 (0, v)),
        refL (M₀_inv (euc4SndCLM (euc2ProdToEuc4 (0, v))))) = euc2ProdToEuc4 (0, refL (M₀_inv v))
      have hf : euc4FstCLM (euc2ProdToEuc4 (0, v)) = 0 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, v))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hs : euc4SndCLM (euc2ProdToEuc4 (0, v)) = v := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, v))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf, hs]
    have hJ_inc1 : ∀ u : Euc 2, J (u₀, t) (euc2ProdToEuc4 (u, 0)) =
        fderiv ℝ (fun z : Euc4 => γ_a (euc4FstCLM z, euc4SndCLM z)) z₀ (euc2ProdToEuc4 (u, 0)) := fun u => by
      have hs0 : euc4SndCLM (euc2ProdToEuc4 (u, 0)) = 0 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      dsimp only [J]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        hP1_inc1, hP2_inc1, hs0, map_zero, smul_zero, add_zero]
      change fderiv ℝ g1 z₀ (euc2ProdToEuc4 (u, 0)) = _
      rw [hfd_g1_0, ContinuousLinearMap.comp_apply, hTlin_inc1]
    apply bijective_euc4_of_block_swap
    · intro u; rw [hJ_inc1 u]; exact hcore_fst0 u
    · simpa only [hJ_inc1] using hcore_snd_bij
    · have hEq_id : (fun v : Euc 2 => euc4FstCLM (J (u₀, t) (euc2ProdToEuc4 (0, v)))) = id := by
        funext v
        have hs : euc4SndCLM (euc2ProdToEuc4 ((0 : Euc 2), v)) = v := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, v))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        dsimp only [J]
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          hP1_inc2, hP2_inc2, hs, map_zero, zero_add]
        have hf_g1 : euc4FstCLM (fderiv ℝ g1 z₀ (euc2ProdToEuc4 (0, v))) = v := by
          rw [hfd_g1_0, ContinuousLinearMap.comp_apply, hTlin_inc2]
          change M₀ (M₀_inv v) = v
          exact eM₀.apply_symm_apply v
        have hf_inc1 : euc4FstCLM (inc₁ v) = v := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (v, 0))).1 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [map_add, map_smul, map_smul, hf_g1, hf_inc1]
        change (1 - t) • v + t • v = v
        rw [← add_smul, sub_add_cancel, one_smul]
      rw [hEq_id]; exact Function.bijective_id
  -- Continuity of `J` on `ball u₀ r_g1 ×ˢ univ` + compactness of `Icc 0 1` yields `δ_reg > 0`:
  have hJ_cont : ContinuousOn J (ball u₀ r_g1 ×ˢ Set.univ) := by
    have hfd_cont : ContinuousOn (fun u : Euc 2 => fderiv ℝ g1 (euc2ProdToEuc4 (u, 0))) (ball u₀ r_g1) := by
      have h1 : ContinuousOn (fderiv ℝ g1) (ball z₀ r_g1) :=
        hg1_cd_on.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
      refine h1.comp (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn ?_
      intro u hu
      rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
      have hsub : euc2ProdToEuc4 (u, (0 : Euc 2)) - z₀ = euc2ProdToEuc4 (u - u₀, 0) := by
        ext i; fin_cases i <;> simp [z₀, euc2ProdToEuc4]
      rw [hsub]
      have hn : ‖euc2ProdToEuc4 (u - u₀, (0 : Euc 2))‖ = ‖u - u₀‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      rwa [hn]
    have hfd_p : ContinuousOn (fun ut : Euc 2 × ℝ => fderiv ℝ g1 (euc2ProdToEuc4 (ut.1, 0)))
        (ball u₀ r_g1 ×ˢ Set.univ) :=
      hfd_cont.comp continuous_fst.continuousOn (fun _ h => (by exact h.1))
    have hterm1 : ContinuousOn (fun ut : Euc 2 × ℝ => (fderiv ℝ g1 (euc2ProdToEuc4 (ut.1, 0))).comp P₁)
        (ball u₀ r_g1 ×ˢ Set.univ) :=
      ((ContinuousLinearMap.compL ℝ Euc4 Euc4 Euc4).flip P₁).continuous.comp_continuousOn hfd_p
    have hterm2 : ContinuousOn (fun ut : Euc 2 × ℝ =>
        (1 - ut.2) • ((fderiv ℝ g1 (euc2ProdToEuc4 (ut.1, 0))).comp P₂))
        (ball u₀ r_g1 ×ˢ Set.univ) :=
      (continuousOn_const.sub continuous_snd.continuousOn).smul
        (((ContinuousLinearMap.compL ℝ Euc4 Euc4 Euc4).flip P₂).continuous.comp_continuousOn hfd_p)
    have hterm3 : ContinuousOn (fun ut : Euc 2 × ℝ => ut.2 • (inc₁.comp euc4SndCLM))
        (ball u₀ r_g1 ×ˢ Set.univ) :=
      continuous_snd.continuousOn.smul continuousOn_const
    exact (hterm1.add hterm2).add hterm3
  have hopen_reg : IsOpen ((ball u₀ r_g1 ×ˢ Set.univ) ∩ J ⁻¹' {L : Euc4 →L[ℝ] Euc4 | Function.Bijective L}) :=
    hJ_cont.isOpen_inter_preimage (isOpen_ball.prod isOpen_univ) isOpen_bijective_clm_euc4
  have htube : ({u₀} : Set (Euc 2)) ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      (ball u₀ r_g1 ×ˢ Set.univ) ∩ J ⁻¹' {L : Euc4 →L[ℝ] Euc4 | Function.Bijective L} := by
    rintro ⟨u, t⟩ ⟨hu, _⟩
    rw [Set.mem_singleton_iff] at hu; subst hu
    exact ⟨⟨mem_ball_self hr_g1, trivial⟩, hJ_bij0 t⟩
  obtain ⟨U_reg, V_reg, hUreg_open, _, hu₀_U, hIcc_V, hUV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hopen_reg htube
  obtain ⟨δ_reg, hδ_reg, hB_reg⟩ := Metric.isOpen_iff.mp hUreg_open u₀ (hu₀_U (Set.mem_singleton u₀))
  -- Step 6: Choose `ρ_blend > 0` and `r_patch > 0` satisfying every geometric condition!
  have hρ_nhds : {q : Euc 3 | q ∈ ball x₀.1 ρ_germ ∧ q ∈ sphereLocalInvDom x₀ ∧
      Ψ (γ_framed (q, 0)) ∈ Φ '' W_Φ ∧ sphereLocalInv4D x₀ q ∈ ball u₀ δ_reg} ∈ 𝓝 x₀.1 := by
    have h1 : ball x₀.1 ρ_germ ∈ 𝓝 x₀.1 := isOpen_ball.mem_nhds (mem_ball_self hρ_germ)
    have h2 : sphereLocalInvDom x₀ ∈ 𝓝 x₀.1 :=
      (isOpen_sphereLocalInvDom x₀).mem_nhds (mem_sphereLocalInvDom_self x₀)
    have h3 : (fun q : Euc 3 => Ψ (γ_framed (q, 0))) ⁻¹' (Φ '' W_Φ) ∈ 𝓝 x₀.1 := by
      have hc : ContinuousAt (fun q : Euc 3 => Ψ (γ_framed (q, 0))) x₀.1 :=
        Ψ.contMDiff_fwd.continuous.continuousAt.comp
          ((hγ_cd.continuousOn.continuousAt
            ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hρ_germ, mem_ball_self hr_germ⟩)).comp
            (continuousAt_id.prodMk continuousAt_const))
      exact hc.preimage_mem_nhds (hΦW_open.mem_nhds (by
        rw [hγ0, ← hΦ0]; exact hΨ_maps ⟨0, h0_W, rfl⟩))
    have h4 : (sphereLocalInv4D x₀) ⁻¹' ball u₀ δ_reg ∈ 𝓝 x₀.1 := by
      have hc : ContinuousAt (sphereLocalInv4D x₀) x₀.1 :=
        (contDiffOn_sphereLocalInv4D x₀).continuousOn.continuousAt
          ((isOpen_sphereLocalInvDom x₀).mem_nhds (mem_sphereLocalInvDom_self x₀))
      exact hc.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [sphereLocalInv4D_self]; exact mem_ball_self hδ_reg))
    exact Filter.inter_mem h1 (Filter.inter_mem h2 (Filter.inter_mem h3 h4))
  obtain ⟨ρ_blend0, hρ_blend0, hB_blend0⟩ := Metric.mem_nhds_iff.mp hρ_nhds
  let ρ_blend : ℝ := min (ρ_germ / 2) ρ_blend0
  have hρ_blend : 0 < ρ_blend := lt_min (half_pos hρ_germ) hρ_blend0
  have hρ_lt_germ : ρ_blend < ρ_germ := (min_le_left _ _).trans_lt (half_lt_self hρ_germ)
  have hB_blend_sub : ball x₀.1 ρ_blend ⊆ ball x₀.1 ρ_blend0 := ball_subset_ball (min_le_right _ _)
  let patch₀ : Euc 2 → Euc 3 := fun v => sphereLocalParam4D x₀ (u₀ + σ v)
  have hpatch₀_0 : patch₀ 0 = x₀.1 := by
    dsimp only [patch₀]; rw [hσ0, add_zero, sphereLocalParam4D_sphereLocalCoord4D]
  have hpatch₀_cont : ContinuousAt patch₀ 0 :=
    (contDiff_sphereLocalParam4D x₀).continuous.continuousAt.comp (continuousAt_const.add hσ_cd_at.continuousAt)
  obtain ⟨r_p0, hr_p0, hB_p0⟩ := Metric.mem_nhds_iff.mp
    (hpatch₀_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hpatch₀_0]; exact mem_ball_self (by positivity : 0 < ρ_blend / 4))))
  let r_patch : ℝ := min (r_cb / 2) (r_p0 / 2)
  have hr_patch : 0 < r_patch := lt_min (half_pos hr_cb) (half_pos hr_p0)
  have h2rp_le_rcb : 2 * r_patch ≤ r_cb := by linarith [min_le_left (r_cb / 2) (r_p0 / 2)]
  have hrp_lt_rp0 : r_patch < r_p0 := (min_le_right _ _).trans_lt (half_lt_self hr_p0)
  refine ⟨{
    R_chart := R_chart
    hR_pos := hR_pos
    Φ := Φ
    hΦ_eq := fun _ => rfl
    hΦ_U := hΦ_U
    hΦ_cd := hΦ_cd
    hΦ_bij := hΦ_bij
    hΦ_inj := hΦ_inj
    W_Φ := W_Φ
    inv_Φ := inv_Φ
    hW_open := hW_open
    h0_W := h0_W
    hW_sub := hW_sub
    hΦW_open := hΦW_open
    hinv_cd := hinv_cd
    hleft := hleft
    hright := hright
    Ψ := Ψ
    hΨ_supp := hΨ_supp
    hΨ_maps := hΨ_maps
    hΨ_snd := hΨ_snd
    r_patch := r_patch
    hr_patch := hr_patch
    ρ_blend := ρ_blend
    hρ_blend := hρ_blend
    hρ_lt_germ := hρ_lt_germ
    hblend_dom := fun q hq => (hB_blend0 (hB_blend_sub hq)).2.1
    hγ_in_W := fun q hq => (hB_blend0 (hB_blend_sub hq)).2.2.1
    patch₀ := patch₀
    hpatch₀_cd := by
      refine (contDiff_sphereLocalParam4D x₀).comp_contDiffOn
        (contDiffOn_const.add (hσ_cd_on.mono ?_))
      exact ball_subset_ball (h2rp_le_rcb.trans (hcb_lt_rφ.le.trans (min_le_right _ _)))
    hpatch₀_0 := hpatch₀_0
    hpatch₀_S2 := fun u _ => sphereLocalParam4D_mem_sphere_aux x₀ (u₀ + σ u)
    hpatch₀_in_blend := fun u hu => hB_p0 (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu).trans_lt hrp_lt_rp0))
    hpatch₀_core := fun u hu => hΨ_line u (closedBall_subset_closedBall (by linarith) hu)
    hu_in_W := fun u hu => h0v_in_W u (closedBall_subset_closedBall (by linarith) hu)
    hpatch₀_inj := fun u₁ hu₁ u₂ hu₂ hEq => by
      have h1 := hΨ_line u₁ (closedBall_subset_closedBall (by linarith) hu₁)
      have h2 := hΨ_line u₂ (closedBall_subset_closedBall (by linarith) hu₂)
      have hΦeq : Φ (euc2ProdToEuc4 (0, u₁)) = Φ (euc2ProdToEuc4 (0, u₂)) := by
        rw [← h1, ← h2]; exact congrArg (fun q => Ψ (γ_framed (q, 0))) hEq
      have h01 := h0v_in_W u₁ (closedBall_subset_closedBall (by linarith) hu₁)
      have h02 := h0v_in_W u₂ (closedBall_subset_closedBall (by linarith) hu₂)
      have hz := hΦ_inj (hW_sub h01) (hW_sub h02) hΦeq
      have := congrArg euc4SndCLM hz
      simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    flip := flip
    M₀_inv := M₀_inv
    hM₀_inv_bij := hM₀_inv_bij
    γ_gl2 := γ_gl2
    hγ_gl2_cd := hγ_gl2_cd
    hγ_gl2_0 := hγ_gl2_0
    hγ_gl2_1 := hγ_gl2_1
    hγ_gl2_bij := hγ_gl2_bij
    hblend_bij := fun q hq t ht => by
      have hu_reg : sphereLocalInv4D x₀ q.1 ∈ ball u₀ δ_reg := (hB_blend0 (hB_blend_sub hq)).2.2.2
      have hmem : (sphereLocalInv4D x₀ q.1, t) ∈
          (ball u₀ r_g1 ×ˢ Set.univ) ∩ J ⁻¹' {L : Euc4 →L[ℝ] Euc4 | Function.Bijective L} :=
        hUV_sub ⟨hB_reg hu_reg, hIcc_V ht⟩
      dsimp only
      rw [hJ_eq_fderiv (sphereLocalInv4D x₀ q.1) hmem.1.1 t]
      exact hmem.2 }⟩

end LocalProductStraightening

#print axioms exists_core_and_blend_germ_in_chart

end Poincare4DModern.Core
