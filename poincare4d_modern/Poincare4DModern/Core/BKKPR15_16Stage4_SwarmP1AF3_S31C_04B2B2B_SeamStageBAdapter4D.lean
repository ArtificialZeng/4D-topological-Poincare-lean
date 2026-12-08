import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2B2A_SeamBoundsAndStageA4D

/-!
# Frontier #3 `Sub2.5` `ChildB` Meridian Tube — Module 04B2B2B: Stage-B Seam-Crossing Adapter
(`BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2B2B_SeamStageBAdapter4D`)

Provides the second half of the seam-crossing adapter in `F_base`-coordinates, connecting
Stage A's outer boundary `(T₁(q_ex, 0) + δ_w • A_T(q_ex, 0)(L_sgn w), r_mid • û)` at `‖u‖ = 1`
smoothly, regularly, and injectively to the exact transition image
`Φ_tr (q_ex + δ_w • L_sgn w, r_end • û)` at `‖u‖ = 3/2` (matching `S31C_04B2A2`'s `+r` tail):

1. `s31cSmoothTransDerivBound`: global uniform derivative bound `C_st ≥ 1` on `Real.smoothTransition`.
2. `s31c_radialReverse2D_regular`: `C^∞`, `fderiv`-bijective, globally injective radial inversion
   `u ↦ ((r_mid - 2 (r_mid - r_end) (‖u‖ - 1)) / ‖u‖) • u` mapping `[1, 3/2]` onto `[r_end, r_mid]`.
3. `s31c_seam_stageB_adapter4D`: unified `B1 + B23` adapter `Φ_B` using the two-inequality
   Lipschitz/Schur-complement engine (simultaneously proving both global injectivity AND
   `fderiv`-bijectivity without expanding mixed second derivatives), staying strictly in
   `H_out × (1, r_mid]` and explicitly disjoint on `cdx25B_openAnnulus` from
   `Φ_tr '' (s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) ∩ {y | ‖euc4SndCLM y‖ ≤ r_end})`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section StageBHelpers

lemma s31c_exists_smoothTransition_deriv_bound :
    ∃ C_st : ℝ, 1 ≤ C_st ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C_st := by
  have hcont : Continuous (fun t : ℝ => |deriv Real.smoothTransition t|) :=
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl).abs
  obtain ⟨t_max, _, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hcont.continuousOn
  refine ⟨max 1 |deriv Real.smoothTransition t_max|, le_max_left _ _, fun t => ?_⟩
  by_cases h0 : t < 0
  · have hdz : deriv Real.smoothTransition t = 0 := by
      have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds h0] with s hs
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const]
    rw [hdz, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
  · by_cases h1 : 1 < t
    · have hdz : deriv Real.smoothTransition t = 0 := by
        have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds h1] with s hs
          exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
        rw [hev.deriv_eq, deriv_const]
      rw [hdz, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
    · exact (ht_max ⟨le_of_not_gt h0, le_of_not_gt h1⟩).trans (le_max_right _ _)

/-- Global derivative bound `C_st ≥ 1` on `Real.smoothTransition`. -/
def s31cSmoothTransDerivBound : ℝ :=
  Classical.choose s31c_exists_smoothTransition_deriv_bound

lemma s31cSmoothTransDerivBound_ge_one : 1 ≤ s31cSmoothTransDerivBound :=
  (Classical.choose_spec s31c_exists_smoothTransition_deriv_bound).1

lemma s31cSmoothTransDerivBound_le (t : ℝ) :
    |deriv Real.smoothTransition t| ≤ s31cSmoothTransDerivBound :=
  (Classical.choose_spec s31c_exists_smoothTransition_deriv_bound).2 t

lemma s31c_smoothTransition_lipschitz (t₁ t₂ : ℝ) :
    |Real.smoothTransition t₁ - Real.smoothTransition t₂| ≤ s31cSmoothTransDerivBound * |t₁ - t₂| := by
  have hdiff : ∀ x ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ Real.smoothTransition x := fun x _ =>
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero x
  have hbd : ∀ x ∈ (Set.univ : Set ℝ), ‖fderiv ℝ Real.smoothTransition x‖ ≤ s31cSmoothTransDerivBound := fun x _ => by
    rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]; exact s31cSmoothTransDerivBound_le x
  have hm := convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hbd (Set.mem_univ t₂) (Set.mem_univ t₁)
  simpa only [Real.norm_eq_abs] using hm

/-- Linear radial inversion `u ↦ ((r_mid - 2 (r_mid - r_end) (‖u‖ - 1)) / ‖u‖) • u` on `Euc 2`. -/
lemma s31c_radialReverse2D_regular {r_end r_mid : ℝ} (hrend : 0 < r_end) (hlt : r_end < r_mid) :
    let r_of : ℝ → ℝ := fun s => r_mid - 2 * (r_mid - r_end) * (s - 1)
    let ρ : Euc 2 → Euc 2 := fun u => (r_of ‖u‖ / ‖u‖) • u
    let U : Set (Euc 2) := {u : Euc 2 | 1 / 2 < ‖u‖ ∧ 0 < r_of ‖u‖}
    IsOpen U ∧
    {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ⊆ U ∧
    ContDiffOn ℝ ∞ ρ U ∧
    (∀ u ∈ U, Function.Bijective (fderiv ℝ ρ u)) ∧
    Set.InjOn ρ {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ∧
    (∀ u : Euc 2, 1 ≤ ‖u‖ → ‖u‖ ≤ 3 / 2 → ‖ρ u‖ = r_of ‖u‖) := by
  intro r_of ρ U
  have hslope : 0 < 2 * (r_mid - r_end) := by linarith
  have hr_cont : Continuous (fun u : Euc 2 => r_of ‖u‖) :=
    continuous_const.sub (continuous_const.mul (continuous_norm.sub continuous_const))
  have hU_open : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_const hr_cont)
  have hU_sub : {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ⊆ U := fun u hu =>
    ⟨by linarith [hu.1], by dsimp only [r_of]; nlinarith only [hu.1, hu.2, hrend, hlt]⟩
  have hρ_cd : ContDiffOn ℝ ∞ ρ U := fun u hu => by
    have hu0 : u ≠ 0 := by intro h0; have h1 := hu.1; rw [h0, norm_zero] at h1; linarith
    have hnorm_cd : ContDiffAt ℝ ∞ (fun x : Euc 2 => ‖x‖) u := contDiffAt_norm ℝ hu0
    have hr_cd : ContDiffAt ℝ ∞ (fun x : Euc 2 => r_of ‖x‖) u :=
      contDiffAt_const.sub (contDiffAt_const.mul (hnorm_cd.sub contDiffAt_const))
    exact ((hr_cd.div hnorm_cd (norm_pos_iff.mpr hu0).ne').smul contDiffAt_id).contDiffWithinAt
  have hρ_bij : ∀ u ∈ U, Function.Bijective (fderiv ℝ ρ u) := fun u hu => by
    suffices hinj : Function.Injective (fderiv ℝ ρ u) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hu_pos : 0 < ‖u‖ := by linarith [hu.1]
    have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_pos
    have hnd : HasFDerivAt (fun x : Euc 2 => ‖x‖) (‖u‖⁻¹ • innerSL ℝ u) u := by
      have hsq_d : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
        rw [show (fun x : Euc 2 => ‖x‖ ^ 2) = fun x => inner ℝ x x by funext x; exact (real_inner_self_eq_norm_sq x).symm]
        refine ((hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)).congr_fderiv ?_
        ext h; simp [real_inner_comm, two_smul]
      rw [show (fun x : Euc 2 => ‖x‖) = fun x => Real.sqrt (‖x‖ ^ 2) by funext x; exact (Real.sqrt_sq (norm_nonneg x)).symm]
      refine ((Real.hasDerivAt_sqrt hsq_pos.ne').comp_hasFDerivAt u hsq_d).congr_fderiv ?_
      rw [Real.sqrt_sq hu_pos.le, smul_smul]; congr 1; field_simp [hu_pos.ne']
    have hcoeff_d : HasFDerivAt (fun x : Euc 2 => r_of ‖x‖ / ‖x‖)
        (((-(2 * (r_mid - r_end)) * ‖u‖ - r_of ‖u‖) / (‖u‖ ^ 2) * ‖u‖⁻¹) • innerSL ℝ u) u := by
      have hr_d : HasFDerivAt (fun x : Euc 2 => r_of ‖x‖) ((-(2 * (r_mid - r_end)) * ‖u‖⁻¹) • innerSL ℝ u) u := by
        have h1 := (hasFDerivAt_const r_mid u).sub ((hnd.sub_const 1).const_mul (2 * (r_mid - r_end)))
        refine h1.congr_fderiv ?_; ext h; simp; ring
      have hinv_d : HasFDerivAt (fun x : Euc 2 => (‖x‖)⁻¹) ((-(‖u‖ ^ 2)⁻¹ * ‖u‖⁻¹) • innerSL ℝ u) u := by
        refine ((hasDerivAt_inv hu_pos.ne').comp_hasFDerivAt u hnd).congr_fderiv ?_
        ext h; simp [smul_eq_mul]; ring
      have hdiv_eq : (fun x : Euc 2 => r_of ‖x‖ / ‖x‖) = fun x => r_of ‖x‖ * (‖x‖)⁻¹ := by
        funext x; rw [div_eq_mul_inv]
      rw [hdiv_eq]
      refine (hr_d.mul hinv_d).congr_fderiv ?_
      ext h; simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
      field_simp [hu_pos.ne']; ring
    have hρ_d : HasFDerivAt ρ ((r_of ‖u‖ / ‖u‖) • ContinuousLinearMap.id ℝ (Euc 2) +
        ((((-(2 * (r_mid - r_end)) * ‖u‖ - r_of ‖u‖) / (‖u‖ ^ 2) * ‖u‖⁻¹) • innerSL ℝ u).smulRight u)) u :=
      (hcoeff_d.smul (hasFDerivAt_id u)).congr_fderiv (by ext h; simp)
    rw [injective_iff_map_eq_zero]; intro h hh
    rw [hρ_d.fderiv] at hh
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul] at hh
    have hinn : inner ℝ u ((r_of ‖u‖ / ‖u‖) • h +
        ((-(2 * (r_mid - r_end)) * ‖u‖ - r_of ‖u‖) / ‖u‖ ^ 2 * ‖u‖⁻¹ * inner ℝ u h) • u) = 0 := by
      rw [hh, inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at hinn
    have hsimpl : (r_of ‖u‖ / ‖u‖) * inner ℝ u h +
        ((-(2 * (r_mid - r_end)) * ‖u‖ - r_of ‖u‖) / ‖u‖ ^ 2 * ‖u‖⁻¹ * inner ℝ u h) * ‖u‖ ^ 2 =
        (-(2 * (r_mid - r_end))) * inner ℝ u h := by
      field_simp [hu_pos.ne']; ring
    rw [hsimpl] at hinn
    have huh0 : inner ℝ u h = 0 := by
      rcases mul_eq_zero.mp hinn with h0 | h0
      · linarith
      · exact h0
    rw [huh0, mul_zero, zero_smul, add_zero] at hh
    exact (smul_eq_zero.mp hh).resolve_left (div_pos hu.2 hu_pos).ne'
  have hnorm_eq : ∀ u : Euc 2, 1 ≤ ‖u‖ → ‖u‖ ≤ 3 / 2 → ‖ρ u‖ = r_of ‖u‖ := fun u hu1 hu2 => by
    have hu_pos : 0 < ‖u‖ := by linarith
    have hr_pos : 0 < r_of ‖u‖ := (hU_sub ⟨hu1, hu2⟩).2
    dsimp only [ρ]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hu_pos.le), div_mul_cancel₀ _ hu_pos.ne']
  have hρ_inj : Set.InjOn ρ {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} := fun u₁ hu₁ u₂ hu₂ hEq => by
    have hn : r_of ‖u₁‖ = r_of ‖u₂‖ := by rw [← hnorm_eq u₁ hu₁.1 hu₁.2, ← hnorm_eq u₂ hu₂.1 hu₂.2, hEq]
    have hnu : ‖u₁‖ = ‖u₂‖ := by
      dsimp only [r_of] at hn
      have h0 : (2 * (r_mid - r_end)) * (‖u₁‖ - ‖u₂‖) = 0 := by linarith only [hn]
      have h1 := (mul_eq_zero.mp h0).resolve_left hslope.ne'
      linarith only [h1]
    have hc_ne : r_of ‖u₁‖ / ‖u₁‖ ≠ 0 := (div_pos (hU_sub hu₁).2 (by linarith [hu₁.1])).ne'
    dsimp only [ρ] at hEq; rw [hnu] at hEq
    exact smul_right_injective (Euc 2) (by rwa [← hnu]) hEq
  exact ⟨hU_open, hU_sub, hρ_cd, hρ_bij, hρ_inj, hnorm_eq⟩

/-- Two-inequality criterion: if `K` is differentiable at `z₀` and satisfies the Schur-complement
Lipschitz bounds near `z₀`, then `fderiv ℝ K z₀` is automatically bijective! -/
lemma s31c_schur_fderiv_bij_of_lip
    {K : Euc4 → Euc4} {z₀ : Euc4} {A₀ : Euc 2 →L[ℝ] Euc 2} {c_A M_T : ℝ}
    (hcA : 0 < c_A) (hMT : 0 < M_T)
    (hK_diff : DifferentiableAt ℝ K z₀)
    (hA_low : ∀ h : Euc 2, c_A * ‖h‖ ≤ ‖A₀ h‖)
    (hLip_ev : ∀ᶠ z in 𝓝 z₀,
      ‖(euc4SndCLM (K z) - euc4SndCLM (K z₀)) - (euc4SndCLM z - euc4SndCLM z₀)‖ ≤
        (1 / 4 : ℝ) * ‖euc4SndCLM z - euc4SndCLM z₀‖ + M_T * ‖euc4FstCLM z - euc4FstCLM z₀‖ ∧
      ‖(euc4FstCLM (K z) - euc4FstCLM (K z₀)) - A₀ (euc4FstCLM z - euc4FstCLM z₀)‖ ≤
        (c_A / 8) * ‖euc4FstCLM z - euc4FstCLM z₀‖ + (c_A / (8 * M_T)) * ‖euc4SndCLM z - euc4SndCLM z₀‖) :
    Function.Bijective (fderiv ℝ K z₀) := by
  suffices hinj : Function.Injective (fderiv ℝ K z₀) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  rw [injective_iff_map_eq_zero]
  intro dz hdz
  let dξ : Euc 2 := euc4FstCLM dz
  let dv : Euc 2 := euc4SndCLM dz
  have hγ : HasDerivAt (fun t : ℝ => K (z₀ + t • dz)) 0 0 :=
    hdz ▸ childBAnn_hasDerivAt_comp_line hK_diff
  have h1_d : HasDerivAt (fun t : ℝ => euc4FstCLM (K (z₀ + t • dz))) 0 0 :=
    (euc4FstCLM.hasFDerivAt.comp_hasDerivAt 0 hγ).congr_deriv (map_zero euc4FstCLM)
  have h2_d : HasDerivAt (fun t : ℝ => euc4SndCLM (K (z₀ + t • dz))) 0 0 :=
    (euc4SndCLM.hasFDerivAt.comp_hasDerivAt 0 hγ).congr_deriv (map_zero euc4SndCLM)
  have hline_cont : Tendsto (fun t : ℝ => z₀ + t • dz) (𝓝[>] (0 : ℝ)) (𝓝 z₀) := by
    have h0 : ContinuousAt (fun t : ℝ => z₀ + t • dz) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
  have hslope1 : Tendsto (fun t : ℝ => t⁻¹ • (euc4FstCLM (K (z₀ + t • dz)) - euc4FstCLM (K z₀)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp h1_d).mono_left
      (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ from fun t ht => ne_of_gt ht))
    exact h.congr fun t => by simp [slope_def_module]
  have hslope2 : Tendsto (fun t : ℝ => t⁻¹ • (euc4SndCLM (K (z₀ + t • dz)) - euc4SndCLM (K z₀)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp h2_d).mono_left
      (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ from fun t ht => ne_of_gt ht))
    exact h.congr fun t => by simp [slope_def_module]
  have hbound2 : ‖dv‖ ≤ (1 / 4 : ℝ) * ‖dv‖ + M_T * ‖dξ‖ := by
    have hten : Tendsto (fun t : ℝ => ‖t⁻¹ • (euc4SndCLM (K (z₀ + t • dz)) - euc4SndCLM (K z₀)) - dv‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖(0 : Euc 2) - dv‖) := (hslope2.sub tendsto_const_nhds).norm
    rw [zero_sub, norm_neg] at hten
    refine le_of_tendsto hten ?_
    filter_upwards [hline_cont.eventually hLip_ev, self_mem_nhdsWithin] with t ht ht0
    have htpos : (0 : ℝ) < t := ht0
    have hf : euc4FstCLM (z₀ + t • dz) - euc4FstCLM z₀ = t • dξ := by simp [dξ]
    have hs : euc4SndCLM (z₀ + t • dz) - euc4SndCLM z₀ = t • dv := by simp [dv]
    have hI1 := ht.1; rw [hf, hs] at hI1
    have hrew : t⁻¹ • (euc4SndCLM (K (z₀ + t • dz)) - euc4SndCLM (K z₀)) - dv =
        t⁻¹ • ((euc4SndCLM (K (z₀ + t • dz)) - euc4SndCLM (K z₀)) - t • dv) := by
      conv_rhs => rw [smul_sub, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
    rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le)]
    calc t⁻¹ * ‖(euc4SndCLM (K (z₀ + t • dz)) - euc4SndCLM (K z₀)) - t • dv‖
        ≤ t⁻¹ * ((1 / 4 : ℝ) * ‖t • dv‖ + M_T * ‖t • dξ‖) :=
          mul_le_mul_of_nonneg_left hI1 (inv_nonneg.mpr htpos.le)
      _ = (1 / 4 : ℝ) * ‖dv‖ + M_T * ‖dξ‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg htpos.le]; field_simp [htpos.ne']
  have hbound1 : ‖A₀ dξ‖ ≤ (c_A / 8) * ‖dξ‖ + (c_A / (8 * M_T)) * ‖dv‖ := by
    have hten : Tendsto (fun t : ℝ => ‖t⁻¹ • (euc4FstCLM (K (z₀ + t • dz)) - euc4FstCLM (K z₀)) - A₀ dξ‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖(0 : Euc 2) - A₀ dξ‖) := (hslope1.sub tendsto_const_nhds).norm
    rw [zero_sub, norm_neg] at hten
    refine le_of_tendsto hten ?_
    filter_upwards [hline_cont.eventually hLip_ev, self_mem_nhdsWithin] with t ht ht0
    have htpos : (0 : ℝ) < t := ht0
    have hf : euc4FstCLM (z₀ + t • dz) - euc4FstCLM z₀ = t • dξ := by simp [dξ]
    have hs : euc4SndCLM (z₀ + t • dz) - euc4SndCLM z₀ = t • dv := by simp [dv]
    have hI2 := ht.2; rw [hf, hs, map_smul] at hI2
    have hrew : t⁻¹ • (euc4FstCLM (K (z₀ + t • dz)) - euc4FstCLM (K z₀)) - A₀ dξ =
        t⁻¹ • ((euc4FstCLM (K (z₀ + t • dz)) - euc4FstCLM (K z₀)) - t • A₀ dξ) := by
      conv_rhs => rw [smul_sub, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
    rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le)]
    calc t⁻¹ * ‖(euc4FstCLM (K (z₀ + t • dz)) - euc4FstCLM (K z₀)) - t • A₀ dξ‖
        ≤ t⁻¹ * ((c_A / 8) * ‖t • dξ‖ + (c_A / (8 * M_T)) * ‖t • dv‖) :=
          mul_le_mul_of_nonneg_left hI2 (inv_nonneg.mpr htpos.le)
      _ = (c_A / 8) * ‖dξ‖ + (c_A / (8 * M_T)) * ‖dv‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg htpos.le]; field_simp [htpos.ne']
  have hdv_le : ‖dv‖ ≤ 2 * M_T * ‖dξ‖ := by linarith [hbound2, norm_nonneg dv]
  have hcA_mul : (c_A / (8 * M_T)) * ‖dv‖ ≤ (c_A / 4) * ‖dξ‖ := by
    have h1 := mul_le_mul_of_nonneg_left hdv_le (by positivity : 0 ≤ c_A / (8 * M_T))
    have h2 : (c_A / (8 * M_T)) * (2 * M_T * ‖dξ‖) = (c_A / 4) * ‖dξ‖ := by field_simp [hMT.ne']; ring
    linarith
  have hdξ0 : dξ = 0 := norm_eq_zero.mp (le_antisymm (by nlinarith only [hA_low dξ, hbound1, hcA_mul, hcA]) (norm_nonneg dξ))
  have hdv0 : dv = 0 := norm_eq_zero.mp (le_antisymm (by rw [hdξ0, norm_zero, mul_zero] at hdv_le; exact hdv_le) (norm_nonneg dv))
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod dz, show euc4ToEuc2Prod dz = (0, 0) from Prod.ext hdξ0 hdv0]
  ext i; fin_cases i <;> simp [euc2ProdToEuc4]

end StageBHelpers

/-! ## Section 2: Main Stage-B Seam-Crossing Adapter (`s31c_seam_stageB_adapter4D`) -/

section StageBAdapter

set_option maxHeartbeats 1500000 in
/-- **Stage-B Seam-Crossing Adapter (`s31c_seam_stageB_adapter4D`)**:
Connects Stage A's flat outer collar `(T₁(q_ex, 0) + δ_t • A_T(q_ex, 0)(L_sgn w), r_mid • û)`
at `‖u‖ = 1` smoothly, regularly, and injectively to the exact transition image
`Φ_tr (q_ex + δ_t • L_sgn w, r_end • û)` at `‖u‖ = 3/2`, staying strictly inside `H_out` with
normal radius in `(1, r_mid]`, and explicitly disjoint on `cdx25B_openAnnulus` from
`Φ_tr '' (s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) ∩ {y | ‖euc4SndCLM y‖ ≤ r_end})`. -/
theorem s31c_seam_stageB_adapter4D
    {u_seam : Euc 2} {z_seam : BoundaryS1} {W_tr : Set Euc4} {Φ_tr : Euc4 → Euc4}
    {δ₀ ε₀ c_A c_out M_T : ℝ}
    (hδ₀ : 0 < δ₀) (hε₀ : 0 < ε₀) (hcA : 0 < c_A) (hcout : 0 < c_out) (hMT1 : 1 ≤ M_T)
    (hW_open : IsOpen W_tr) (hBox_sub : s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) ⊆ W_tr)
    (hΦ_cd : ContDiffOn ℝ ∞ Φ_tr W_tr)
    (hΦ_inj : Set.InjOn Φ_tr W_tr)
    (hΦ_disc : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) = euc2ProdToEuc4 (u_seam, v))
    (hBd : ∀ z ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀), ‖fderiv ℝ Φ_tr z‖ ≤ M_T)
    (hLip : ∀ z₁ ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀), ∀ z₂ ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀),
      ‖fderiv ℝ Φ_tr z₁ - fderiv ℝ Φ_tr z₂‖ ≤ M_T * ‖z₁ - z₂‖)
    (hAT_low : ∀ z ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀), ∀ h : Euc 2, c_A * ‖h‖ ≤ ‖s31cSeamAT Φ_tr z h‖)
    (hD0 : ∀ v : Euc 2, ‖v‖ ≤ 1 → ∀ dv : Euc 2,
      fderiv ℝ Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) (euc2ProdToEuc4 (0, dv)) = euc2ProdToEuc4 (0, dv))
    (hOrth : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      inner ℝ (s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) (WithLp.toLp 2 ![0, 1])) z_seam.1 = 0)
    (hOut : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      c_out ≤ inner ℝ (s31cSeamAT Φ_tr (euc2ProdToEuc4 (s31cSeamP0, v)) (WithLp.toLp 2 ![1, 0])) z_seam.1)
    (sgn : Bool) {α_exit r_end r_mid δ_t δ_room : ℝ}
    (hα_gt : s31cMerTubeSeamAlpha < α_exit)
    (hrend1 : 1 < r_end) (hr_lt : r_end < r_mid) (hrmid_hi : r_mid + (r_mid - r_end) / 8 < 1 + ε₀)
    (hΔ_lt : (r_mid - r_end) / 64 < r_end - 1)
    (hδt0 : 0 < δ_t) (hδroom0 : 0 < δ_room)
    (hL_box : (α_exit - s31cMerTubeSeamAlpha) + 2 * δ_t < δ₀)
    (hSmall1 : M_T * ((α_exit - s31cMerTubeSeamAlpha) + (r_mid - 1)) ≤ min (1 / 64) (c_A / (64 * M_T)))
    (hSmall2 : M_T * δ_t ≤ min (c_A / 32) (min (1 / 64) (min (c_A / (64 * M_T))
      ((r_mid - r_end) / (256 * s31cSmoothTransDerivBound)))))
    (hSmall3 : M_T * ((α_exit - s31cMerTubeSeamAlpha) + (r_mid - 1) ^ 2) ≤
      (r_mid - r_end) / (256 * s31cSmoothTransDerivBound))
    (hRoom_lo : M_T * ((r_mid - 1) ^ 2 + (r_mid - 1) * (α_exit - s31cMerTubeSeamAlpha) +
        (α_exit - s31cMerTubeSeamAlpha) ^ 2 + 2 * δ_t) ≤ (c_out / 2) * (α_exit - s31cMerTubeSeamAlpha))
    (hRoom_hi : M_T * ((α_exit - s31cMerTubeSeamAlpha) + (r_mid - 1) ^ 2 +
        (r_mid - 1) * (α_exit - s31cMerTubeSeamAlpha) + (α_exit - s31cMerTubeSeamAlpha) ^ 2 + 2 * δ_t) < δ_room) :
    let q_ex : Euc 2 := WithLp.toLp 2 ![α_exit, 0]
    let T₁ : Euc 2 → Euc 2 → Euc 2 := fun q v => euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v)))
    ∃ (U_B : Set Euc4) (Φ_B : Euc4 → Euc4),
      IsOpen U_B ∧ cdx25B_annulus ⊆ U_B ∧
      ContDiffOn ℝ ∞ Φ_B U_B ∧
      (∀ z ∈ U_B, Function.Bijective (fderiv ℝ Φ_B z)) ∧
      Set.InjOn Φ_B cdx25B_annulus ∧
      (∀ q : attachingRegion,
        Φ_B (handleToEuc4 q.1) =
          euc2ProdToEuc4 (T₁ q_ex 0 + δ_t • s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, 0)) (s31cSeamL sgn q.1.2.1),
            r_mid • q.1.1.1)) ∧
      (∀ q : attachingRegion,
        Φ_B (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          Φ_tr (euc2ProdToEuc4 (q_ex + δ_t • s31cSeamL sgn q.1.2.1, r_end • q.1.1.1))) ∧
      (∀ z ∈ cdx25B_annulus,
        (euc4ToEuc2Prod (Φ_B z)).1 ∈ Metric.ball u_seam δ_room ∧
        (c_out / 2) * (α_exit - s31cMerTubeSeamAlpha) ≤ inner ℝ ((euc4ToEuc2Prod (Φ_B z)).1 - u_seam) z_seam.1 ∧
        1 < ‖(euc4ToEuc2Prod (Φ_B z)).2‖ ∧
        ‖(euc4ToEuc2Prod (Φ_B z)).2‖ ≤ r_mid) ∧
      (∀ z ∈ cdx25B_openAnnulus, ∀ y ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀),
        ‖euc4FstCLM y - s31cSeamP0‖ ≤ 4 * (α_exit - s31cMerTubeSeamAlpha) →
        ‖euc4SndCLM y‖ ≤ r_end →
        Φ_B z ≠ Φ_tr y) := by
  intro q_ex T₁
  let T₂ : Euc 2 → Euc 2 → Euc 2 := fun q v => euc4SndCLM (Φ_tr (euc2ProdToEuc4 (q, v)))
  let C_st := s31cSmoothTransDerivBound
  have hCst1 : 1 ≤ C_st := s31cSmoothTransDerivBound_ge_one
  have hMT0 : 0 < M_T := by linarith
  let L_ex : ℝ := α_exit - s31cMerTubeSeamAlpha
  have hLex0 : 0 < L_ex := sub_pos.mpr hα_gt
  have hqex_dist : ‖q_ex - s31cSeamP0‖ = L_ex := by
    have hsub : q_ex - s31cSeamP0 = WithLp.toLp 2 ![L_ex, 0] := by ext i; fin_cases i <;> simp [q_ex, s31cSeamP0, L_ex]
    rw [hsub, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, abs_of_pos hLex0, Real.sqrt_sq hLex0.le]
  let Δ : ℝ := (r_mid - r_end) / 2
  have hΔ0 : 0 < Δ := by dsimp only [Δ]; linarith
  let r_b1 : ℝ := r_end + Δ
  have hrmid_eq : r_mid = r_end + 2 * Δ := by dsimp only [Δ]; ring
  let ρ_hi : ℝ := r_mid - 1
  have hρhi0 : 0 < ρ_hi := by dsimp only [ρ_hi]; linarith
  have hρhi_lt : ρ_hi < ε₀ := by dsimp only [ρ_hi]; linarith
  -- Extract individual numerical bounds from `hSmall1, hSmall2, hSmall3`:
  have hS1_64 : M_T * (L_ex + ρ_hi) ≤ 1 / 64 := hSmall1.trans (min_le_left _ _)
  have hS1_cA : M_T * (L_ex + ρ_hi) ≤ c_A / (64 * M_T) := hSmall1.trans (min_le_right _ _)
  have hS2_cA32 : M_T * δ_t ≤ c_A / 32 := hSmall2.trans (min_le_left _ _)
  have hS2_64 : M_T * δ_t ≤ 1 / 64 := hSmall2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hS2_cAM : M_T * δ_t ≤ c_A / (64 * M_T) := hSmall2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hdiv : Δ / (128 * C_st) = (r_mid - r_end) / (256 * s31cSmoothTransDerivBound) := by
    dsimp only [Δ, C_st]; ring
  have hS2_Δ : M_T * δ_t ≤ Δ / (128 * C_st) := by
    have h1 := hSmall2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [hdiv]; exact h1
  have hS3_Δ : M_T * (L_ex + ρ_hi ^ 2) ≤ Δ / (128 * C_st) := by
    rw [hdiv]; exact hSmall3
  -- Radial switches `lam_sw` and `s_sw`:
  let lam_sw : ℝ → ℝ := fun r => Real.smoothTransition ((r_mid - Δ / 8 - r) / (3 * Δ / 4))
  let s_sw : ℝ → ℝ := fun r => Real.smoothTransition ((r_b1 - Δ / 8 - r) / (3 * Δ / 4))
  have hlam_cd : ContDiff ℝ ∞ lam_sw :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hs_cd : ContDiff ℝ ∞ s_sw :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hlam_bd : ∀ r, 0 ≤ lam_sw r ∧ lam_sw r ≤ 1 := fun r =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hs_bd : ∀ r, 0 ≤ s_sw r ∧ s_sw r ≤ 1 := fun r =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hlam_zero : ∀ r, r_mid - Δ / 8 ≤ r → lam_sw r = 0 := fun r hr =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hlam_one : ∀ r, r ≤ r_b1 + Δ / 8 → lam_sw r = 1 := fun r hr =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity : (0 : ℝ) < 3 * Δ / 4)).mpr (by dsimp only [r_b1] at hr; linarith))
  have hs_zero : ∀ r, r_b1 - Δ / 8 ≤ r → s_sw r = 0 := fun r hr =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hs_one : ∀ r, r ≤ r_end + Δ / 8 → s_sw r = 1 := fun r hr =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity : (0 : ℝ) < 3 * Δ / 4)).mpr (by dsimp only [r_b1]; linarith))
  have hs_lip : ∀ v₁ v₂ : Euc 2, |s_sw ‖v₁‖ - s_sw ‖v₂‖| ≤ (2 * C_st / Δ) * ‖v₁ - v₂‖ := fun v₁ v₂ => by
    have h1 := s31c_smoothTransition_lipschitz ((r_b1 - Δ / 8 - ‖v₁‖) / (3 * Δ / 4))
      ((r_b1 - Δ / 8 - ‖v₂‖) / (3 * Δ / 4))
    have hdiff : (r_b1 - Δ / 8 - ‖v₁‖) / (3 * Δ / 4) - (r_b1 - Δ / 8 - ‖v₂‖) / (3 * Δ / 4) =
        -(‖v₁‖ - ‖v₂‖) / (3 * Δ / 4) := by ring
    rw [hdiff, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 3 * Δ / 4)] at h1
    have hnorm := abs_norm_sub_norm_le v₁ v₂
    have hdiv : |‖v₁‖ - ‖v₂‖| / (3 * Δ / 4) ≤ ‖v₁ - v₂‖ / (3 * Δ / 4) :=
      div_le_div_of_nonneg_right hnorm (by positivity)
    have hstep : C_st * (‖v₁ - v₂‖ / (3 * Δ / 4)) ≤ (2 * C_st / Δ) * ‖v₁ - v₂‖ := by
      have hcoef : C_st / (3 * Δ / 4) ≤ 2 * C_st / Δ := by
        rw [div_le_div_iff₀ (by positivity) hΔ0]; nlinarith only [hCst1, hΔ0]
      calc C_st * (‖v₁ - v₂‖ / (3 * Δ / 4)) = (C_st / (3 * Δ / 4)) * ‖v₁ - v₂‖ := by ring
        _ ≤ (2 * C_st / Δ) * ‖v₁ - v₂‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
    exact h1.trans ((mul_le_mul_of_nonneg_left hdiv (by linarith)).trans hstep)
  -- Define `H_B(ξ, v)` on open `U_H := {z | ‖euc4FstCLM z‖ < (3/2) * δ_t ∧ r_end - Δ/8 < ‖euc4SndCLM z‖ ∧ ‖euc4SndCLM z‖ < r_mid + Δ/8}`!
  let R₁ : Euc 2 → Euc 2 → Euc 2 := fun ξ v =>
    T₁ (q_ex + ξ) v - T₁ q_ex v - s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v)) ξ
  let H_B : Euc4 → Euc4 := fun z =>
    let ξ := euc4FstCLM z
    let v := euc4SndCLM z
    let v_lam := lam_sw ‖v‖ • v
    let s := s_sw ‖v‖
    euc2ProdToEuc4
      (T₁ q_ex v_lam + s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v_lam)) ξ + s • R₁ ξ v,
       v + s • (T₂ (q_ex + ξ) v - v))
  let U_H : Set Euc4 :=
    {z : Euc4 | ‖euc4FstCLM z‖ < (3 / 2 : ℝ) * δ_t ∧
      r_end - Δ / 8 < ‖euc4SndCLM z‖ ∧ ‖euc4SndCLM z‖ < r_mid + Δ / 8}
  have hUH_open : IsOpen U_H :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
       (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  -- Check that `q_ex + ξ` and `v` / `lam • v` stay inside `s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀)` for `z ∈ U_H`:
  have hBox_pt : ∀ (ξ v : Euc 2), ‖ξ‖ ≤ (3 / 2 : ℝ) * δ_t → ‖v‖ ≤ r_mid + Δ / 8 →
      euc2ProdToEuc4 (q_ex + ξ, v) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) := fun ξ v hξ hv => by
    refine ⟨?_, by simp only [s31c_euc4Snd_euc2Prod]; linarith [hrmid_hi, show Δ = (r_mid - r_end) / 2 from rfl]⟩
    simp only [s31c_euc4Fst_euc2Prod]
    have htri := norm_add_le (q_ex - s31cSeamP0) ξ
    rw [show q_ex - s31cSeamP0 + ξ = q_ex + ξ - s31cSeamP0 by abel, hqex_dist] at htri
    linarith [hL_box, hδt0]
  have hHB_cd : ContDiffOn ℝ ∞ H_B U_H := by
    have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ Φ_tr) W_tr := hΦ_cd.fderiv_of_isOpen hW_open (by simp)
    intro z hz
    have hv_ne : euc4SndCLM z ≠ 0 := by
      intro h0; have hz21 : r_end - Δ / 8 < ‖euc4SndCLM z‖ := hz.2.1
      rw [h0, norm_zero] at hz21
      have hrmid_bd : r_mid - 1 ≤ 1 / 64 := by
        have h1 : M_T * (L_ex + (r_mid - 1)) ≤ 1 / 64 := hSmall1.trans (min_le_left _ _)
        nlinarith only [h1, hMT1, hLex0, hrend1, hr_lt]
      linarith [hrend1, hrmid_eq, hΔ0, hrmid_bd]
    have hnorm_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖euc4SndCLM w‖) z :=
      (contDiffAt_norm ℝ hv_ne).comp z euc4SndCLM.contDiff.contDiffAt
    have hlamz_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => lam_sw ‖euc4SndCLM w‖) z := hlam_cd.contDiffAt.comp z hnorm_cd
    have hsz_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => s_sw ‖euc4SndCLM w‖) z := hs_cd.contDiffAt.comp z hnorm_cd
    have hvlam_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => lam_sw ‖euc4SndCLM w‖ • euc4SndCLM w) z :=
      hlamz_cd.smul euc4SndCLM.contDiff.contDiffAt
    have harg_qex_vlam : euc2ProdToEuc4 (q_ex, lam_sw ‖euc4SndCLM z‖ • euc4SndCLM z) ∈ W_tr := by
      apply hBox_sub
      have hvlam_le : ‖lam_sw ‖euc4SndCLM z‖ • euc4SndCLM z‖ ≤ r_mid + Δ / 8 := by
        rw [norm_smul, Real.norm_of_nonneg (hlam_bd _).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hlam_bd _).2).trans hz.2.2.le
      simpa using hBox_pt 0 (lam_sw ‖euc4SndCLM z‖ • euc4SndCLM z) (by simp; positivity) hvlam_le
    have harg_qex_v : euc2ProdToEuc4 (q_ex, euc4SndCLM z) ∈ W_tr :=
      hBox_sub (by simpa using hBox_pt 0 (euc4SndCLM z) (by simp; positivity) hz.2.2.le)
    have harg_full : euc2ProdToEuc4 (q_ex + euc4FstCLM z, euc4SndCLM z) ∈ W_tr :=
      hBox_sub (hBox_pt (euc4FstCLM z) (euc4SndCLM z) hz.1.le hz.2.2.le)
    have hmap_vlam : ContDiffAt ℝ ∞ (fun w : Euc4 => euc2ProdToEuc4 (q_ex, lam_sw ‖euc4SndCLM w‖ • euc4SndCLM w)) z :=
      euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z (contDiffAt_const.prodMk hvlam_cd)
    have hmap_v : ContDiffAt ℝ ∞ (fun w : Euc4 => euc2ProdToEuc4 (q_ex, euc4SndCLM w)) z :=
      euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z (contDiffAt_const.prodMk euc4SndCLM.contDiff.contDiffAt)
    have hmap_full : ContDiffAt ℝ ∞ (fun w : Euc4 => euc2ProdToEuc4 (q_ex + euc4FstCLM w, euc4SndCLM w)) z :=
      euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z ((contDiffAt_const.add euc4FstCLM.contDiff.contDiffAt).prodMk euc4SndCLM.contDiff.contDiffAt)
    have hT1_vlam : ContDiffAt ℝ ∞ (fun w : Euc4 => T₁ q_ex (lam_sw ‖euc4SndCLM w‖ • euc4SndCLM w)) z :=
      euc4FstCLM.contDiff.contDiffAt.comp _ ((hΦ_cd.contDiffAt (hW_open.mem_nhds harg_qex_vlam)).comp z hmap_vlam)
    have hAT_vlam : ContDiffAt ℝ ∞ (fun w : Euc4 => s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, lam_sw ‖euc4SndCLM w‖ • euc4SndCLM w)) (euc4FstCLM w)) z := by
      have hfd1 := (hfd_cd.contDiffAt (hW_open.mem_nhds harg_qex_vlam)).comp z hmap_vlam
      exact euc4FstCLM.contDiff.contDiffAt.comp _ (hfd1.clm_apply (s31cSeamIn1.contDiff.contDiffAt.comp z euc4FstCLM.contDiff.contDiffAt))
    have hT1_full : ContDiffAt ℝ ∞ (fun w : Euc4 => T₁ (q_ex + euc4FstCLM w) (euc4SndCLM w)) z :=
      euc4FstCLM.contDiff.contDiffAt.comp _ ((hΦ_cd.contDiffAt (hW_open.mem_nhds harg_full)).comp z hmap_full)
    have hT1_v : ContDiffAt ℝ ∞ (fun w : Euc4 => T₁ q_ex (euc4SndCLM w)) z :=
      euc4FstCLM.contDiff.contDiffAt.comp _ ((hΦ_cd.contDiffAt (hW_open.mem_nhds harg_qex_v)).comp z hmap_v)
    have hAT_v : ContDiffAt ℝ ∞ (fun w : Euc4 => s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, euc4SndCLM w)) (euc4FstCLM w)) z := by
      have hfd2 := (hfd_cd.contDiffAt (hW_open.mem_nhds harg_qex_v)).comp z hmap_v
      exact euc4FstCLM.contDiff.contDiffAt.comp _ (hfd2.clm_apply (s31cSeamIn1.contDiff.contDiffAt.comp z euc4FstCLM.contDiff.contDiffAt))
    have hT2_full : ContDiffAt ℝ ∞ (fun w : Euc4 => T₂ (q_ex + euc4FstCLM w) (euc4SndCLM w)) z :=
      euc4SndCLM.contDiff.contDiffAt.comp _ ((hΦ_cd.contDiffAt (hW_open.mem_nhds harg_full)).comp z hmap_full)
    have h1_cd := (hT1_vlam.add hAT_vlam).add (hsz_cd.smul ((hT1_full.sub hT1_v).sub hAT_v))
    have h2_cd := euc4SndCLM.contDiff.contDiffAt.add (hsz_cd.smul (hT2_full.sub euc4SndCLM.contDiff.contDiffAt))
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z (h1_cd.prodMk h2_cd)).contDiffWithinAt
  -- Core Region-2 Schur-complement Lipschitz estimate for `K_2` on `{‖ξ‖ ≤ (3/2)*δ_t, ‖v‖ ≤ r_mid}`:
  let K_2 : Euc4 → Euc4 := fun z =>
    let ξ := euc4FstCLM z
    let v := euc4SndCLM z
    let s := s_sw ‖v‖
    euc2ProdToEuc4 (T₁ q_ex v + s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v)) ξ + s • R₁ ξ v,
      v + s • (T₂ (q_ex + ξ) v - v))
  have hK2_eq_HB : ∀ z : Euc4, ‖euc4SndCLM z‖ ≤ r_b1 + Δ / 8 → H_B z = K_2 z := fun z hv => by
    have hlam1 : lam_sw ‖euc4SndCLM z‖ = 1 := hlam_one _ hv
    simp [H_B, K_2, hlam1]
  -- Two-inequality Lipschitz bound on `K_2` over the convex product `closedBall 0 ((3/2) δ_t) × closedBall 0 r_mid`:
  have hK2_lip : ∀ z₁ z₂ : Euc4,
      ‖euc4FstCLM z₁‖ ≤ (3 / 2 : ℝ) * δ_t → ‖euc4SndCLM z₁‖ ≤ r_mid →
      ‖euc4FstCLM z₂‖ ≤ (3 / 2 : ℝ) * δ_t → ‖euc4SndCLM z₂‖ ≤ r_mid →
      ‖(euc4SndCLM (K_2 z₁) - euc4SndCLM (K_2 z₂)) - (euc4SndCLM z₁ - euc4SndCLM z₂)‖ ≤
        (1 / 4 : ℝ) * ‖euc4SndCLM z₁ - euc4SndCLM z₂‖ + M_T * ‖euc4FstCLM z₁ - euc4FstCLM z₂‖ ∧
      ‖(euc4FstCLM (K_2 z₁) - euc4FstCLM (K_2 z₂)) -
          s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, euc4SndCLM z₂)) (euc4FstCLM z₁ - euc4FstCLM z₂)‖ ≤
        (c_A / 8) * ‖euc4FstCLM z₁ - euc4FstCLM z₂‖ +
        (c_A / (8 * M_T)) * ‖euc4SndCLM z₁ - euc4SndCLM z₂‖ := by
    intro z₁ z₂ hξ₁ hv₁ hξ₂ hv₂
    set ξ₁ := euc4FstCLM z₁; set v₁ := euc4SndCLM z₁
    set ξ₂ := euc4FstCLM z₂; set v₂ := euc4SndCLM z₂
    have hqξ_le : ∀ ξ : Euc 2, ‖ξ‖ ≤ (3 / 2 : ℝ) * δ_t → ‖q_ex + ξ - s31cSeamP0‖ ≤ L_ex + (3 / 2 : ℝ) * δ_t := fun ξ hξ => by
      have := norm_add_le (q_ex - s31cSeamP0) ξ
      rw [show q_ex - s31cSeamP0 + ξ = q_ex + ξ - s31cSeamP0 by abel, hqex_dist] at this; linarith
    have hqξ_δ₀ : ∀ ξ : Euc 2, ‖ξ‖ ≤ (3 / 2 : ℝ) * δ_t → ‖q_ex + ξ - s31cSeamP0‖ ≤ δ₀ := fun ξ hξ =>
      (hqξ_le ξ hξ).trans (by linarith [hL_box, hδt0])
    have hv_box : ∀ v : Euc 2, ‖v‖ ≤ r_mid → ‖v‖ ≤ 1 + ε₀ := fun v hv => by linarith [hrmid_hi, hΔ0]
    have hρ_le : ∀ v : Euc 2, ‖v‖ ≤ r_mid → max 0 (‖v‖ - 1) ≤ ρ_hi := fun v hv =>
      max_le hρhi0.le (by dsimp only [ρ_hi]; linarith)
    -- Helper MVT on `v ↦ T₂(q_ex + ξ, v) - v` over convex `closedBall 0 r_mid`:
    have hT2_v_lip : ∀ ξ : Euc 2, ‖ξ‖ ≤ (3 / 2 : ℝ) * δ_t →
        ‖(T₂ (q_ex + ξ) v₁ - v₁) - (T₂ (q_ex + ξ) v₂ - v₂)‖ ≤
          M_T * (L_ex + (3 / 2 : ℝ) * δ_t + ρ_hi) * ‖v₁ - v₂‖ := fun ξ hξ => by
      let g : Euc 2 → Euc 2 := fun w => T₂ (q_ex + ξ) w - w
      exact (convex_closedBall (0 : Euc 2) r_mid).norm_image_sub_le_of_norm_fderiv_le (f := g)
        (C := M_T * (L_ex + (3 / 2 : ℝ) * δ_t + ρ_hi))
        (fun w hw => by
          have hw_le : ‖w‖ ≤ r_mid := mem_closedBall_zero_iff.mp hw
          have hmem := hBox_sub (hBox_pt ξ w hξ (by linarith))
          have h1 := (hΦ_cd.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt (by simp)
          have h2 : DifferentiableAt ℝ (fun u : Euc 2 => euc2ProdToEuc4 (q_ex + ξ, u)) w :=
            (s31cSeamIn2.differentiableAt.const_add (euc2ProdToEuc4 (q_ex + ξ, 0))).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun u => by
                change euc2ProdToEuc4CLM (q_ex + ξ, u) = euc2ProdToEuc4CLM (q_ex + ξ, 0) + euc2ProdToEuc4CLM (0, u)
                rw [← map_add]; simp)
          exact (euc4SndCLM.differentiableAt.comp _ (h1.comp w h2)).sub differentiableAt_id)
        (fun w hw => by
          have hw_le : ‖w‖ ≤ r_mid := mem_closedBall_zero_iff.mp hw
          have hmem := hBox_sub (hBox_pt ξ w hξ (by linarith))
          have h1 := (hΦ_cd.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt (by simp)
          have h2 : HasFDerivAt (fun u : Euc 2 => euc2ProdToEuc4 (q_ex + ξ, u)) s31cSeamIn2 w := by
            have := (s31cSeamIn2.hasFDerivAt (x := w)).const_add (euc2ProdToEuc4 (q_ex + ξ, 0))
            exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
              change euc2ProdToEuc4CLM (q_ex + ξ, u) = euc2ProdToEuc4CLM (q_ex + ξ, 0) + euc2ProdToEuc4CLM (0, u)
              rw [← map_add]; simp)
          have hfd : fderiv ℝ g w = s31cSeamDT2 Φ_tr (euc2ProdToEuc4 (q_ex + ξ, w)) - ContinuousLinearMap.id ℝ (Euc 2) :=
            ((euc4SndCLM.hasFDerivAt.comp _ (h1.hasFDerivAt.comp w h2)).sub (hasFDerivAt_id w)).fderiv
          rw [hfd]
          exact (s31c_seamTrans_DT2_sub_id_le hδ₀ hε₀ hMT0.le hLip hD0 (hqξ_δ₀ ξ hξ) (hv_box w hw_le)).trans
            (mul_le_mul_of_nonneg_left (add_le_add (hqξ_le ξ hξ) (hρ_le w hw_le)) hMT0.le))
        (mem_closedBall_zero_iff.mpr hv₂) (mem_closedBall_zero_iff.mpr hv₁)
    -- Helper MVT on `ξ ↦ T₂(q_ex + ξ, v)` over convex `closedBall 0 ((3/2) δ_t)`:
    have hT2_ξ_lip : ∀ v : Euc 2, ‖v‖ ≤ r_mid →
        ‖T₂ (q_ex + ξ₁) v - T₂ (q_ex + ξ₂) v‖ ≤ M_T * ‖ξ₁ - ξ₂‖ := fun v hv => by
      let g : Euc 2 → Euc 2 := fun ξ => T₂ (q_ex + ξ) v
      exact (convex_closedBall (0 : Euc 2) ((3 / 2 : ℝ) * δ_t)).norm_image_sub_le_of_norm_fderiv_le (f := g) (C := M_T)
        (fun ξ hξ => by
          have hξ_le : ‖ξ‖ ≤ (3 / 2 : ℝ) * δ_t := mem_closedBall_zero_iff.mp hξ
          have hmem := hBox_sub (hBox_pt ξ v hξ_le (by linarith))
          have h1 := (hΦ_cd.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt (by simp)
          have h2 : DifferentiableAt ℝ (fun u : Euc 2 => euc2ProdToEuc4 (q_ex + u, v)) ξ :=
            (s31cSeamIn1.differentiableAt.const_add (euc2ProdToEuc4 (q_ex, v))).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun u => by
                change euc2ProdToEuc4CLM (q_ex + u, v) = euc2ProdToEuc4CLM (q_ex, v) + euc2ProdToEuc4CLM (u, 0)
                rw [← map_add]; simp)
          exact euc4SndCLM.differentiableAt.comp _ (h1.comp ξ h2))
        (fun ξ hξ => by
          have hξ_le : ‖ξ‖ ≤ (3 / 2 : ℝ) * δ_t := mem_closedBall_zero_iff.mp hξ
          have hbox := hBox_pt ξ v hξ_le (by linarith)
          have h1 := (hΦ_cd.contDiffAt (hW_open.mem_nhds (hBox_sub hbox))).differentiableAt (by simp)
          have h2 : HasFDerivAt (fun u : Euc 2 => euc2ProdToEuc4 (q_ex + u, v)) s31cSeamIn1 ξ := by
            have := (s31cSeamIn1.hasFDerivAt (x := ξ)).const_add (euc2ProdToEuc4 (q_ex, v))
            exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
              change euc2ProdToEuc4CLM (q_ex + u, v) = euc2ProdToEuc4CLM (q_ex, v) + euc2ProdToEuc4CLM (u, 0)
              rw [← map_add]; simp)
          have hfd : fderiv ℝ g ξ = s31cSeamBT2 Φ_tr (euc2ProdToEuc4 (q_ex + ξ, v)) :=
            (euc4SndCLM.hasFDerivAt.comp _ (h1.hasFDerivAt.comp ξ h2)).fderiv
          rw [hfd]; exact (s31cSeam_block_norm_le (hBd _ hbox)).2.2.1)
        (mem_closedBall_zero_iff.mpr hξ₂) (mem_closedBall_zero_iff.mpr hξ₁)
    -- Helper MVT on `v ↦ T₁(q_ex + ξ, v)` over convex `closedBall 0 r_mid`:
    have hT1_v_lip : ∀ ξ : Euc 2, ‖ξ‖ ≤ (3 / 2 : ℝ) * δ_t →
        ‖T₁ (q_ex + ξ) v₁ - T₁ (q_ex + ξ) v₂‖ ≤ M_T * (L_ex + (3 / 2 : ℝ) * δ_t + ρ_hi) * ‖v₁ - v₂‖ := fun ξ hξ => by
      let g : Euc 2 → Euc 2 := fun w => T₁ (q_ex + ξ) w
      exact (convex_closedBall (0 : Euc 2) r_mid).norm_image_sub_le_of_norm_fderiv_le (f := g)
        (C := M_T * (L_ex + (3 / 2 : ℝ) * δ_t + ρ_hi))
        (fun w hw => by
          have hw_le : ‖w‖ ≤ r_mid := mem_closedBall_zero_iff.mp hw
          have hmem := hBox_sub (hBox_pt ξ w hξ (by linarith))
          have h1 := (hΦ_cd.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt (by simp)
          have h2 : DifferentiableAt ℝ (fun u : Euc 2 => euc2ProdToEuc4 (q_ex + ξ, u)) w :=
            (s31cSeamIn2.differentiableAt.const_add (euc2ProdToEuc4 (q_ex + ξ, 0))).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun u => by
                change euc2ProdToEuc4CLM (q_ex + ξ, u) = euc2ProdToEuc4CLM (q_ex + ξ, 0) + euc2ProdToEuc4CLM (0, u)
                rw [← map_add]; simp)
          exact euc4FstCLM.differentiableAt.comp _ (h1.comp w h2))
        (fun w hw => by
          have hw_le : ‖w‖ ≤ r_mid := mem_closedBall_zero_iff.mp hw
          have hmem := hBox_sub (hBox_pt ξ w hξ (by linarith))
          have h1 := (hΦ_cd.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt (by simp)
          have h2 : HasFDerivAt (fun u : Euc 2 => euc2ProdToEuc4 (q_ex + ξ, u)) s31cSeamIn2 w := by
            have := (s31cSeamIn2.hasFDerivAt (x := w)).const_add (euc2ProdToEuc4 (q_ex + ξ, 0))
            exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
              change euc2ProdToEuc4CLM (q_ex + ξ, u) = euc2ProdToEuc4CLM (q_ex + ξ, 0) + euc2ProdToEuc4CLM (0, u)
              rw [← map_add]; simp)
          have hfd : fderiv ℝ g w = s31cSeamCT1 Φ_tr (euc2ProdToEuc4 (q_ex + ξ, w)) :=
            (euc4FstCLM.hasFDerivAt.comp _ (h1.hasFDerivAt.comp w h2)).fderiv
          rw [hfd]
          exact (s31c_seamTrans_CT1_le hδ₀ hε₀ hMT0.le hLip hD0 (hqξ_δ₀ ξ hξ) (hv_box w hw_le)).trans
            (mul_le_mul_of_nonneg_left (add_le_add (hqξ_le ξ hξ) (hρ_le w hw_le)) hMT0.le))
        (mem_closedBall_zero_iff.mpr hv₂) (mem_closedBall_zero_iff.mpr hv₁)
    -- Helper MVT on `ξ ↦ R₁ ξ v` over convex `closedBall 0 ((3/2) δ_t)`:
    have hR1_ξ_lip : ∀ v : Euc 2, ‖v‖ ≤ r_mid → ∀ a b : Euc 2,
        ‖a‖ ≤ (3 / 2 : ℝ) * δ_t → ‖b‖ ≤ (3 / 2 : ℝ) * δ_t →
        ‖R₁ a v - R₁ b v‖ ≤ M_T * ((3 / 2 : ℝ) * δ_t) * ‖a - b‖ := fun v hv a b ha hb => by
      let g : Euc 2 → Euc 2 := fun ξ => R₁ ξ v
      exact (convex_closedBall (0 : Euc 2) ((3 / 2 : ℝ) * δ_t)).norm_image_sub_le_of_norm_fderiv_le (f := g)
        (C := M_T * ((3 / 2 : ℝ) * δ_t))
        (fun ξ hξ => by
          have hξ_le : ‖ξ‖ ≤ (3 / 2 : ℝ) * δ_t := mem_closedBall_zero_iff.mp hξ
          have hmem := hBox_sub (hBox_pt ξ v hξ_le (by linarith))
          have h1 := (hΦ_cd.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt (by simp)
          have h2 : DifferentiableAt ℝ (fun u : Euc 2 => euc2ProdToEuc4 (q_ex + u, v)) ξ :=
            (s31cSeamIn1.differentiableAt.const_add (euc2ProdToEuc4 (q_ex, v))).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun u => by
                change euc2ProdToEuc4CLM (q_ex + u, v) = euc2ProdToEuc4CLM (q_ex, v) + euc2ProdToEuc4CLM (u, 0)
                rw [← map_add]; simp)
          exact ((euc4FstCLM.differentiableAt.comp _ (h1.comp ξ h2)).sub (differentiableAt_const _)).sub
            (s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v))).differentiableAt)
        (fun ξ hξ => by
          have hξ_le : ‖ξ‖ ≤ (3 / 2 : ℝ) * δ_t := mem_closedBall_zero_iff.mp hξ
          have hbox1 := hBox_pt ξ v hξ_le (by linarith)
          have hbox0 : euc2ProdToEuc4 (q_ex, v) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) := by
            simpa using hBox_pt 0 v (by simp; positivity) (by linarith)
          have h1 := (hΦ_cd.contDiffAt (hW_open.mem_nhds (hBox_sub hbox1))).differentiableAt (by simp)
          have h2 : HasFDerivAt (fun u : Euc 2 => euc2ProdToEuc4 (q_ex + u, v)) s31cSeamIn1 ξ := by
            have := (s31cSeamIn1.hasFDerivAt (x := ξ)).const_add (euc2ProdToEuc4 (q_ex, v))
            exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
              change euc2ProdToEuc4CLM (q_ex + u, v) = euc2ProdToEuc4CLM (q_ex, v) + euc2ProdToEuc4CLM (u, 0)
              rw [← map_add]; simp)
          have hfd : fderiv ℝ g ξ = s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex + ξ, v)) -
              s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v)) :=
            (((euc4FstCLM.hasFDerivAt.comp _ (h1.hasFDerivAt.comp ξ h2)).sub_const _).sub
              (s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v))).hasFDerivAt).fderiv
          rw [hfd]
          have hdiff := (s31cSeam_block_diff_le (hLip _ hbox1 _ hbox0)).1
          have hdist : ‖euc2ProdToEuc4 (q_ex + ξ, v) - euc2ProdToEuc4 (q_ex, v)‖ = ‖ξ‖ := by
            have : euc2ProdToEuc4 (q_ex + ξ, v) - euc2ProdToEuc4 (q_ex, v) = s31cSeamIn1 ξ := by
              change euc2ProdToEuc4CLM (q_ex + ξ, v) - euc2ProdToEuc4CLM (q_ex, v) = euc2ProdToEuc4CLM (ξ, 0)
              rw [← map_sub]; simp
            rw [this, s31cSeamIn1_norm]
          rw [hdist] at hdiff
          exact hdiff.trans (mul_le_mul_of_nonneg_left hξ_le hMT0.le))
        (mem_closedBall_zero_iff.mpr hb) (mem_closedBall_zero_iff.mpr ha)
    have hR1_bd : ∀ ξ v : Euc 2, ‖ξ‖ ≤ (3 / 2 : ℝ) * δ_t → ‖v‖ ≤ r_mid →
        ‖R₁ ξ v‖ ≤ M_T * ((3 / 2 : ℝ) * δ_t) ^ 2 := fun ξ v hξ hv => by
      have h0 : R₁ 0 v = 0 := by simp [R₁]
      have h1 := hR1_ξ_lip v hv ξ 0 hξ (by simp; positivity)
      rw [h0, sub_zero, sub_zero] at h1
      exact h1.trans (by
        have h2 : 0 ≤ M_T * (3 / 2 : ℝ) * δ_t := mul_nonneg (mul_nonneg hMT0.le (by norm_num)) hδt0.le
        calc M_T * (3 / 2 : ℝ) * δ_t * ‖ξ‖
            ≤ M_T * (3 / 2 : ℝ) * δ_t * ((3 / 2 : ℝ) * δ_t) := mul_le_mul_of_nonneg_left hξ h2
          _ = M_T * ((3 / 2 : ℝ) * δ_t) ^ 2 := by ring)
    -- Prove Inequality (I1) for `euc4SndCLM (K_2 z)`:
    constructor
    · have hdecomp : (euc4SndCLM (K_2 z₁) - euc4SndCLM (K_2 z₂)) - (v₁ - v₂) =
          (s_sw ‖v₁‖ - s_sw ‖v₂‖) • (T₂ (q_ex + ξ₁) v₁ - v₁) +
          s_sw ‖v₂‖ • ((T₂ (q_ex + ξ₁) v₁ - v₁) - (T₂ (q_ex + ξ₁) v₂ - v₂)) +
          s_sw ‖v₂‖ • (T₂ (q_ex + ξ₁) v₂ - T₂ (q_ex + ξ₂) v₂) := by
        simp only [K_2, s31c_euc4Snd_euc2Prod]; module
      rw [hdecomp]
      have hT2_app := s31c_seamTrans_T2_approx hδ₀ hε₀ hMT0.le hW_open hBox_sub hΦ_cd hΦ_disc hBd hLip hD0
        (hqξ_δ₀ ξ₁ hξ₁) (hv_box v₁ hv₁)
      have hρ_sq : (max 0 (‖v₁‖ - 1)) ^ 2 ≤ ρ_hi ^ 2 :=
        sq_le_sq' (by linarith [le_max_left (0 : ℝ) (‖v₁‖ - 1), hρhi0]) (hρ_le v₁ hv₁)
      have hT2_n : ‖T₂ (q_ex + ξ₁) v₁ - v₁‖ ≤ M_T * (L_ex + ρ_hi ^ 2) + (3 / 2 : ℝ) * (M_T * δ_t) := by
        have := hqξ_le ξ₁ hξ₁; nlinarith only [hT2_app, hρ_sq, this, hMT0]
      have ht1 : ‖(s_sw ‖v₁‖ - s_sw ‖v₂‖) • (T₂ (q_ex + ξ₁) v₁ - v₁)‖ ≤ (1 / 16 : ℝ) * ‖v₁ - v₂‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hsum : M_T * (L_ex + ρ_hi ^ 2) + (3 / 2 : ℝ) * (M_T * δ_t) ≤ (5 / 2 : ℝ) * (Δ / (128 * C_st)) := by
          linarith [hS3_Δ, hS2_Δ]
        have hcoef : (2 * C_st / Δ) * ((5 / 2 : ℝ) * (Δ / (128 * C_st))) = 5 / 128 := by
          field_simp [hΔ0.ne', (show (0 : ℝ) < C_st by linarith).ne']
        calc |s_sw ‖v₁‖ - s_sw ‖v₂‖| * ‖T₂ (q_ex + ξ₁) v₁ - v₁‖
            ≤ ((2 * C_st / Δ) * ‖v₁ - v₂‖) * ((5 / 2 : ℝ) * (Δ / (128 * C_st))) :=
              mul_le_mul (hs_lip v₁ v₂) (hT2_n.trans hsum) (norm_nonneg _) (by positivity)
          _ = (5 / 128 : ℝ) * ‖v₁ - v₂‖ := by rw [← hcoef]; ring
          _ ≤ (1 / 16 : ℝ) * ‖v₁ - v₂‖ := by nlinarith only [norm_nonneg (v₁ - v₂)]
      have ht2 : ‖s_sw ‖v₂‖ • ((T₂ (q_ex + ξ₁) v₁ - v₁) - (T₂ (q_ex + ξ₁) v₂ - v₂))‖ ≤ (1 / 16 : ℝ) * ‖v₁ - v₂‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hs_bd _).1]
        have h1 := (mul_le_of_le_one_left (norm_nonneg _) (hs_bd _).2).trans (hT2_v_lip ξ₁ hξ₁)
        have hcoef : M_T * (L_ex + (3 / 2 : ℝ) * δ_t + ρ_hi) ≤ 1 / 16 := by linarith [hS1_64, hS2_64]
        exact h1.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
      have ht3 : ‖s_sw ‖v₂‖ • (T₂ (q_ex + ξ₁) v₂ - T₂ (q_ex + ξ₂) v₂)‖ ≤ M_T * ‖ξ₁ - ξ₂‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hs_bd _).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hs_bd _).2).trans (hT2_ξ_lip v₂ hv₂)
      have htri := (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      linarith [htri, ht1, ht2, ht3, norm_nonneg (v₁ - v₂)]
    -- Prove Inequality (I2) for `euc4FstCLM (K_2 z)`:
    · have hdecomp : (euc4FstCLM (K_2 z₁) - euc4FstCLM (K_2 z₂)) -
            s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₂)) (ξ₁ - ξ₂) =
          (T₁ q_ex v₁ - T₁ q_ex v₂) +
          (s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₁)) - s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₂))) ξ₁ +
          (s_sw ‖v₁‖ - s_sw ‖v₂‖) • R₁ ξ₁ v₁ +
          s_sw ‖v₂‖ • (R₁ ξ₁ v₁ - R₁ ξ₁ v₂) +
          s_sw ‖v₂‖ • (R₁ ξ₁ v₂ - R₁ ξ₂ v₂) := by
        simp only [K_2, s31c_euc4Fst_euc2Prod, map_sub, sub_apply]; module
      rw [hdecomp]
      have hAT_v_diff : ‖(s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₁)) -
          s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₂))) ξ₁‖ ≤ (3 / 2 : ℝ) * (M_T * δ_t) * ‖v₁ - v₂‖ := by
        have hbox1 : euc2ProdToEuc4 (q_ex, v₁) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) := by
          simpa using hBox_pt 0 v₁ (by simp; positivity) (by linarith)
        have hbox2 : euc2ProdToEuc4 (q_ex, v₂) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) := by
          simpa using hBox_pt 0 v₂ (by simp; positivity) (by linarith)
        have h1 := (s31cSeam_block_diff_le (hLip _ hbox1 _ hbox2)).1
        have hdist : ‖euc2ProdToEuc4 (q_ex, v₁) - euc2ProdToEuc4 (q_ex, v₂)‖ = ‖v₁ - v₂‖ := by
          have : euc2ProdToEuc4 (q_ex, v₁) - euc2ProdToEuc4 (q_ex, v₂) = s31cSeamIn2 (v₁ - v₂) := by
            change euc2ProdToEuc4CLM (q_ex, v₁) - euc2ProdToEuc4CLM (q_ex, v₂) = euc2ProdToEuc4CLM (0, v₁ - v₂)
            rw [← map_sub]; simp
          rw [this, s31cSeamIn2_norm]
        rw [hdist] at h1
        calc ‖(s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₁)) - s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₂))) ξ₁‖
            ≤ ‖s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₁)) - s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₂))‖ * ‖ξ₁‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (M_T * ‖v₁ - v₂‖) * ((3 / 2 : ℝ) * δ_t) := mul_le_mul h1 hξ₁ (norm_nonneg _) (by positivity)
          _ = (3 / 2 : ℝ) * (M_T * δ_t) * ‖v₁ - v₂‖ := by ring
      have ha1 : ‖T₁ q_ex v₁ - T₁ q_ex v₂‖ ≤ (c_A / (64 * M_T)) * ‖v₁ - v₂‖ := by
        have h0 := hT1_v_lip 0 (by simp; positivity)
        simp only [add_zero] at h0
        have hc : M_T * (L_ex + (3 / 2 : ℝ) * δ_t + ρ_hi) ≤ (5 / 2 : ℝ) * (c_A / (64 * M_T)) := by
          linarith [hS1_cA, hS2_cAM]
        have hstrict : ‖T₁ q_ex v₁ - T₁ q_ex v₂‖ ≤ M_T * (L_ex + ρ_hi) * ‖v₁ - v₂‖ := by
          -- Even tighter: directly at `ξ = 0`, `‖q_ex - p₀‖ = L_ex`!
          let g : Euc 2 → Euc 2 := fun w => T₁ q_ex w
          exact (convex_closedBall (0 : Euc 2) r_mid).norm_image_sub_le_of_norm_fderiv_le (f := g)
            (C := M_T * (L_ex + ρ_hi))
            (fun w hw => by
              have hw_le : ‖w‖ ≤ r_mid := mem_closedBall_zero_iff.mp hw
              have hmem := hBox_sub (by simpa using hBox_pt 0 w (by simp; positivity) (by linarith))
              have h1 := (hΦ_cd.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt (by simp)
              have h2 : DifferentiableAt ℝ (fun u : Euc 2 => euc2ProdToEuc4 (q_ex, u)) w :=
                (s31cSeamIn2.differentiableAt.const_add (euc2ProdToEuc4 (q_ex, 0))).congr_of_eventuallyEq
                  (Filter.Eventually.of_forall fun u => by
                    change euc2ProdToEuc4CLM (q_ex, u) = euc2ProdToEuc4CLM (q_ex, 0) + euc2ProdToEuc4CLM (0, u)
                    rw [← map_add]; simp)
              exact euc4FstCLM.differentiableAt.comp _ (h1.comp w h2))
            (fun w hw => by
              have hw_le : ‖w‖ ≤ r_mid := mem_closedBall_zero_iff.mp hw
              have hmem := hBox_sub (by simpa using hBox_pt 0 w (by simp; positivity) (by linarith))
              have h1 := (hΦ_cd.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt (by simp)
              have h2 : HasFDerivAt (fun u : Euc 2 => euc2ProdToEuc4 (q_ex, u)) s31cSeamIn2 w := by
                have := (s31cSeamIn2.hasFDerivAt (x := w)).const_add (euc2ProdToEuc4 (q_ex, 0))
                exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
                  change euc2ProdToEuc4CLM (q_ex, u) = euc2ProdToEuc4CLM (q_ex, 0) + euc2ProdToEuc4CLM (0, u)
                  rw [← map_add]; simp)
              have hfd : fderiv ℝ g w = s31cSeamCT1 Φ_tr (euc2ProdToEuc4 (q_ex, w)) :=
                (euc4FstCLM.hasFDerivAt.comp _ (h1.hasFDerivAt.comp w h2)).fderiv
              rw [hfd]
              have hbd := s31c_seamTrans_CT1_le hδ₀ hε₀ hMT0.le hLip hD0 (by rw [hqex_dist]; linarith [hL_box, hδt0]) (hv_box w hw_le)
              rw [hqex_dist] at hbd
              exact hbd.trans (mul_le_mul_of_nonneg_left (by linarith [hρ_le w hw_le]) hMT0.le))
            (mem_closedBall_zero_iff.mpr hv₂) (mem_closedBall_zero_iff.mpr hv₁)
        exact hstrict.trans (mul_le_mul_of_nonneg_right hS1_cA (norm_nonneg _))
      have ha2 : ‖(s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₁)) -
          s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₂))) ξ₁‖ ≤ (3 / 2 : ℝ) * (c_A / (64 * M_T)) * ‖v₁ - v₂‖ :=
        hAT_v_diff.trans (mul_le_mul_of_nonneg_right (by linarith [hS2_cAM]) (norm_nonneg _))
      have ha3 : ‖(s_sw ‖v₁‖ - s_sw ‖v₂‖) • R₁ ξ₁ v₁‖ ≤ (1 / 2 : ℝ) * (c_A / (64 * M_T)) * ‖v₁ - v₂‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hR := hR1_bd ξ₁ v₁ hξ₁ hv₁
        have h1 : M_T * ((3 / 2 : ℝ) * δ_t) ^ 2 = (9 / 4 : ℝ) * (M_T * δ_t) * δ_t := by ring
        rw [h1] at hR
        have hδ_le : δ_t ≤ c_A / (64 * M_T) := by
          have : M_T * δ_t ≤ c_A / (64 * M_T) := hS2_cAM
          nlinarith only [this, hMT1, hδt0]
        have h2 : (9 / 4 : ℝ) * (M_T * δ_t) * δ_t ≤ (9 / 4 : ℝ) * (Δ / (128 * C_st)) * (c_A / (64 * M_T)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hS2_Δ (by norm_num)) hδ_le hδt0.le (by positivity)
        have hcoef : (2 * C_st / Δ) * ((9 / 4 : ℝ) * (Δ / (128 * C_st)) * (c_A / (64 * M_T))) ≤ (1 / 2 : ℝ) * (c_A / (64 * M_T)) := by
          have hsimp : (2 * C_st / Δ) * ((9 / 4 : ℝ) * (Δ / (128 * C_st))) = 9 / 256 := by
            field_simp [hΔ0.ne', (show (0 : ℝ) < C_st by linarith).ne']; norm_num
          have heq : (2 * C_st / Δ) * ((9 / 4 : ℝ) * (Δ / (128 * C_st)) * (c_A / (64 * M_T))) =
              (9 / 256 : ℝ) * (c_A / (64 * M_T)) := by rw [← hsimp]; ring
          rw [heq]
          have hpos : 0 ≤ c_A / (64 * M_T) := by positivity
          linarith
        calc |s_sw ‖v₁‖ - s_sw ‖v₂‖| * ‖R₁ ξ₁ v₁‖
            ≤ ((2 * C_st / Δ) * ‖v₁ - v₂‖) * ((9 / 4 : ℝ) * (Δ / (128 * C_st)) * (c_A / (64 * M_T))) :=
              mul_le_mul (hs_lip v₁ v₂) (hR.trans h2) (norm_nonneg _) (by positivity)
          _ = ((2 * C_st / Δ) * ((9 / 4 : ℝ) * (Δ / (128 * C_st)) * (c_A / (64 * M_T)))) * ‖v₁ - v₂‖ := by ring
          _ ≤ (1 / 2 : ℝ) * (c_A / (64 * M_T)) * ‖v₁ - v₂‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      have ha4 : ‖s_sw ‖v₂‖ • (R₁ ξ₁ v₁ - R₁ ξ₁ v₂)‖ ≤ 5 * (c_A / (64 * M_T)) * ‖v₁ - v₂‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hs_bd _).1]
        have hRdiff : R₁ ξ₁ v₁ - R₁ ξ₁ v₂ = (T₁ (q_ex + ξ₁) v₁ - T₁ (q_ex + ξ₁) v₂) - (T₁ q_ex v₁ - T₁ q_ex v₂) -
            (s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₁)) - s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₂))) ξ₁ := by
          simp only [R₁, sub_apply]; abel
        have htri : ‖R₁ ξ₁ v₁ - R₁ ξ₁ v₂‖ ≤ ‖T₁ (q_ex + ξ₁) v₁ - T₁ (q_ex + ξ₁) v₂‖ +
            ‖T₁ q_ex v₁ - T₁ q_ex v₂‖ +
            ‖(s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₁)) - s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₂))) ξ₁‖ := by
          rw [hRdiff]
          have h1 := norm_sub_le ((T₁ (q_ex + ξ₁) v₁ - T₁ (q_ex + ξ₁) v₂) - (T₁ q_ex v₁ - T₁ q_ex v₂))
            ((s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₁)) - s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₂))) ξ₁)
          have h2 := norm_sub_le (T₁ (q_ex + ξ₁) v₁ - T₁ (q_ex + ξ₁) v₂) (T₁ q_ex v₁ - T₁ q_ex v₂)
          linarith
        have hT1_1 : ‖T₁ (q_ex + ξ₁) v₁ - T₁ (q_ex + ξ₁) v₂‖ ≤ (5 / 2 : ℝ) * (c_A / (64 * M_T)) * ‖v₁ - v₂‖ :=
          (hT1_v_lip ξ₁ hξ₁).trans (mul_le_mul_of_nonneg_right (by linarith [hS1_cA, hS2_cAM]) (norm_nonneg _))
        exact (mul_le_of_le_one_left (norm_nonneg _) (hs_bd _).2).trans (by linarith [htri, hT1_1, ha1, ha2])
      have ha5 : ‖s_sw ‖v₂‖ • (R₁ ξ₁ v₂ - R₁ ξ₂ v₂)‖ ≤ (c_A / 8) * ‖ξ₁ - ξ₂‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hs_bd _).1]
        have h1 := (mul_le_of_le_one_left (norm_nonneg _) (hs_bd _).2).trans (hR1_ξ_lip v₂ hv₂ ξ₁ ξ₂ hξ₁ hξ₂)
        have hc : M_T * ((3 / 2 : ℝ) * δ_t) ≤ c_A / 8 := by linarith [hS2_cA32]
        exact h1.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
      have htri4 : ‖(T₁ q_ex v₁ - T₁ q_ex v₂) +
            (s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₁)) - s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₂))) ξ₁ +
            (s_sw ‖v₁‖ - s_sw ‖v₂‖) • R₁ ξ₁ v₁ +
            s_sw ‖v₂‖ • (R₁ ξ₁ v₁ - R₁ ξ₁ v₂) +
            s_sw ‖v₂‖ • (R₁ ξ₁ v₂ - R₁ ξ₂ v₂)‖ ≤
          ‖T₁ q_ex v₁ - T₁ q_ex v₂‖ +
          ‖(s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₁)) - s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₂))) ξ₁‖ +
          ‖(s_sw ‖v₁‖ - s_sw ‖v₂‖) • R₁ ξ₁ v₁‖ +
          ‖s_sw ‖v₂‖ • (R₁ ξ₁ v₁ - R₁ ξ₁ v₂)‖ +
          ‖s_sw ‖v₂‖ • (R₁ ξ₁ v₂ - R₁ ξ₂ v₂)‖ := by
        have h1 := norm_add_le ((T₁ q_ex v₁ - T₁ q_ex v₂) +
            (s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₁)) - s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₂))) ξ₁ +
            (s_sw ‖v₁‖ - s_sw ‖v₂‖) • R₁ ξ₁ v₁ +
            s_sw ‖v₂‖ • (R₁ ξ₁ v₁ - R₁ ξ₁ v₂)) (s_sw ‖v₂‖ • (R₁ ξ₁ v₂ - R₁ ξ₂ v₂))
        have h2 := norm_add_le ((T₁ q_ex v₁ - T₁ q_ex v₂) +
            (s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₁)) - s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₂))) ξ₁ +
            (s_sw ‖v₁‖ - s_sw ‖v₂‖) • R₁ ξ₁ v₁) (s_sw ‖v₂‖ • (R₁ ξ₁ v₁ - R₁ ξ₁ v₂))
        have h3 := norm_add_le ((T₁ q_ex v₁ - T₁ q_ex v₂) +
            (s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₁)) - s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₂))) ξ₁)
            ((s_sw ‖v₁‖ - s_sw ‖v₂‖) • R₁ ξ₁ v₁)
        have h4 := norm_add_le (T₁ q_ex v₁ - T₁ q_ex v₂)
            ((s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₁)) - s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v₂))) ξ₁)
        linarith
      have hsum8 : (c_A / (64 * M_T)) + (3 / 2 : ℝ) * (c_A / (64 * M_T)) + (1 / 2 : ℝ) * (c_A / (64 * M_T)) +
          5 * (c_A / (64 * M_T)) = c_A / (8 * M_T) := by ring
      have hsum_v : (c_A / (64 * M_T)) * ‖v₁ - v₂‖ + (3 / 2 : ℝ) * (c_A / (64 * M_T)) * ‖v₁ - v₂‖ +
          (1 / 2 : ℝ) * (c_A / (64 * M_T)) * ‖v₁ - v₂‖ + 5 * (c_A / (64 * M_T)) * ‖v₁ - v₂‖ =
          (c_A / (8 * M_T)) * ‖v₁ - v₂‖ := by linear_combination ‖v₁ - v₂‖ * hsum8
      linarith [htri4, ha1, ha2, ha3, ha4, ha5, hsum_v]
  -- Now prove `fderiv ℝ H_B z` is bijective for ALL `z ∈ U_H`!
  have hHB_bij : ∀ z ∈ U_H, Function.Bijective (fderiv ℝ H_B z) := fun z hz => by
    by_cases hv : r_b1 - Δ / 8 < ‖euc4SndCLM z‖
    · -- Region 1 (`s_sw = 0` on open neighborhood): block upper-triangular with `(A_T, id)`!
      suffices hinj : Function.Injective (fderiv ℝ H_B z) from
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      rw [injective_iff_map_eq_zero]
      intro dz hdz
      have hHB_diff : DifferentiableAt ℝ H_B z := (hHB_cd.contDiffAt (hUH_open.mem_nhds hz)).differentiableAt (by simp)
      have hγ : HasDerivAt (fun t : ℝ => H_B (z + t • dz)) 0 0 := hdz ▸ childBAnn_hasDerivAt_comp_line hHB_diff
      have hopen : IsOpen {w : Euc4 | r_b1 - Δ / 8 < ‖euc4SndCLM w‖} :=
        isOpen_lt continuous_const euc4SndCLM.continuous.norm
      have hev_snd : (fun t : ℝ => euc4SndCLM (H_B (z + t • dz))) =ᶠ[𝓝 (0 : ℝ)]
          fun t => euc4SndCLM z + t • euc4SndCLM dz := by
        have hcont : ContinuousAt (fun t : ℝ => z + t • dz) 0 :=
          (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        filter_upwards [hcont.preimage_mem_nhds (hopen.mem_nhds (by simpa using hv))] with t ht
        have hs0 : s_sw ‖euc4SndCLM (z + t • dz)‖ = 0 := hs_zero _ (le_of_lt ht)
        dsimp only [H_B]
        rw [s31c_euc4Snd_euc2Prod]
        dsimp only
        rw [hs0, zero_smul, add_zero, map_add, map_smul]
      have hdv_d : HasDerivAt (fun t : ℝ => euc4SndCLM z + t • euc4SndCLM dz) (euc4SndCLM dz) 0 :=
        childBAnn_hasDerivAt_line (euc4SndCLM z) (euc4SndCLM dz)
      have hdv0 : euc4SndCLM dz = 0 :=
        hdv_d.unique ((euc4SndCLM.hasFDerivAt.comp_hasDerivAt 0 hγ).congr_deriv (map_zero euc4SndCLM)
          |>.congr_of_eventuallyEq hev_snd.symm)
      have hev_fst : (fun t : ℝ => euc4FstCLM (H_B (z + t • dz))) =ᶠ[𝓝 (0 : ℝ)]
          fun t => T₁ q_ex (lam_sw ‖euc4SndCLM z‖ • euc4SndCLM z) +
            s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, lam_sw ‖euc4SndCLM z‖ • euc4SndCLM z)) (euc4FstCLM z) +
            t • s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, lam_sw ‖euc4SndCLM z‖ • euc4SndCLM z)) (euc4FstCLM dz) := by
        have hcont : ContinuousAt (fun t : ℝ => z + t • dz) 0 :=
          (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        filter_upwards [hcont.preimage_mem_nhds (hopen.mem_nhds (by simpa using hv))] with t ht
        have hs0 : s_sw ‖euc4SndCLM (z + t • dz)‖ = 0 := hs_zero _ (le_of_lt ht)
        have hveq : euc4SndCLM (z + t • dz) = euc4SndCLM z := by simp [hdv0]
        dsimp only [H_B]
        rw [s31c_euc4Fst_euc2Prod, hs0, zero_smul, add_zero, hveq, map_add, map_smul, map_add, map_smul, add_assoc]
      have hdξ_d := childBAnn_hasDerivAt_line
        (T₁ q_ex (lam_sw ‖euc4SndCLM z‖ • euc4SndCLM z) +
          s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, lam_sw ‖euc4SndCLM z‖ • euc4SndCLM z)) (euc4FstCLM z))
        (s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, lam_sw ‖euc4SndCLM z‖ • euc4SndCLM z)) (euc4FstCLM dz))
      have hAT_zero : s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, lam_sw ‖euc4SndCLM z‖ • euc4SndCLM z)) (euc4FstCLM dz) = 0 :=
        hdξ_d.unique ((euc4FstCLM.hasFDerivAt.comp_hasDerivAt 0 hγ).congr_deriv (map_zero euc4FstCLM)
          |>.congr_of_eventuallyEq hev_fst.symm)
      have hvlam_box : euc2ProdToEuc4 (q_ex, lam_sw ‖euc4SndCLM z‖ • euc4SndCLM z) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) := by
        have hle : ‖lam_sw ‖euc4SndCLM z‖ • euc4SndCLM z‖ ≤ r_mid + Δ / 8 := by
          rw [norm_smul, Real.norm_of_nonneg (hlam_bd _).1]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hlam_bd _).2).trans hz.2.2.le
        simpa using hBox_pt 0 _ (by simp; positivity) hle
      have hlo := hAT_low _ hvlam_box (euc4FstCLM dz)
      rw [hAT_zero, norm_zero] at hlo
      have hdξ0 : euc4FstCLM dz = 0 := norm_eq_zero.mp (le_antisymm (by nlinarith only [hlo, hcA]) (norm_nonneg _))
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod dz, show euc4ToEuc2Prod dz = (0, 0) from Prod.ext hdξ0 hdv0]
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    · -- Region 2 (`‖v‖ ≤ r_b1 - Δ/8 < r_b1 + Δ/8`): `H_B = K_2` locally, apply `s31c_schur_fderiv_bij_of_lip`!
      push Not at hv
      have hlt_b1 : ‖euc4SndCLM z‖ < r_b1 + Δ / 8 := by linarith
      have hopen2 : IsOpen {w : Euc4 | ‖euc4FstCLM w‖ < (3 / 2 : ℝ) * δ_t ∧ ‖euc4SndCLM w‖ < r_b1 + Δ / 8} :=
        (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
          (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
      have hbox0 : euc2ProdToEuc4 (q_ex, euc4SndCLM z) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) := by
        simpa using hBox_pt 0 (euc4SndCLM z) (by simp; positivity) (by dsimp only [r_b1] at hv; linarith [hrmid_eq])
      refine s31c_schur_fderiv_bij_of_lip hcA hMT0
        ((hHB_cd.contDiffAt (hUH_open.mem_nhds hz)).differentiableAt (by simp))
        (hAT_low _ hbox0) ?_
      filter_upwards [hopen2.mem_nhds ⟨hz.1, hlt_b1⟩] with w hw
      rw [hK2_eq_HB w hw.2.le, hK2_eq_HB z hlt_b1.le]
      exact hK2_lip w z hw.1.le (by dsimp only [r_b1] at hw; linarith [hw.2, hrmid_eq])
        hz.1.le (by dsimp only [r_b1] at hv; linarith [hrmid_eq])
  -- Helper bound `‖T₂(q_ex + ξ, v) - v‖ ≤ Δ / 32` for `‖ξ‖ ≤ δ_t, ‖v‖ ≤ r_mid`:
  have hT2_small : ∀ ξ v : Euc 2, ‖ξ‖ ≤ δ_t → ‖v‖ ≤ r_mid → ‖T₂ (q_ex + ξ) v - v‖ ≤ Δ / 32 := fun ξ v hξ hv => by
    have hq_le : ‖q_ex + ξ - s31cSeamP0‖ ≤ L_ex + δ_t := by
      have := norm_add_le (q_ex - s31cSeamP0) ξ
      rw [show q_ex - s31cSeamP0 + ξ = q_ex + ξ - s31cSeamP0 by abel, hqex_dist] at this; linarith
    have h1 := s31c_seamTrans_T2_approx hδ₀ hε₀ hMT0.le hW_open hBox_sub hΦ_cd hΦ_disc hBd hLip hD0
      (q := q_ex + ξ) (v := v) (hq_le.trans (by linarith [hL_box, hδt0])) (by linarith [hrmid_hi, hΔ0])
    have hρ2 : (max 0 (‖v‖ - 1)) ^ 2 ≤ ρ_hi ^ 2 :=
      sq_le_sq' (by linarith [le_max_left (0 : ℝ) (‖v‖ - 1), hρhi0]) (max_le hρhi0.le (by dsimp only [ρ_hi]; linarith))
    have h2 : M_T * (L_ex + δ_t + ρ_hi ^ 2) ≤ 2 * (Δ / (128 * C_st)) := by linarith [hS3_Δ, hS2_Δ]
    have h3 : 2 * (Δ / (128 * C_st)) ≤ Δ / 32 := by
      have hdiv : Δ / (128 * C_st) ≤ Δ / 128 :=
        div_le_div_of_nonneg_left hΔ0.le (by positivity) (by linarith)
      linarith
    nlinarith only [h1, hq_le, hρ2, h2, h3, hMT0]
  -- Global injectivity of `H_B` on `Dom_H := {z | ‖euc4FstCLM z‖ ≤ δ_t ∧ r_end ≤ ‖euc4SndCLM z‖ ∧ ‖euc4SndCLM z‖ ≤ r_mid}`:
  have hHB_inj : Set.InjOn H_B {z : Euc4 | ‖euc4FstCLM z‖ ≤ δ_t ∧ r_end ≤ ‖euc4SndCLM z‖ ∧ ‖euc4SndCLM z‖ ≤ r_mid} := by
    intro z₁ hz₁ z₂ hz₂ hEq
    by_cases h1 : r_b1 - Δ / 8 ≤ ‖euc4SndCLM z₁‖
    · by_cases h2 : r_b1 - Δ / 8 ≤ ‖euc4SndCLM z₂‖
      · -- Both have `s_sw = 0`, so `euc4SndCLM (H_B z) = euc4SndCLM z`:
        have hs1 : s_sw ‖euc4SndCLM z₁‖ = 0 := hs_zero _ h1
        have hs2 : s_sw ‖euc4SndCLM z₂‖ = 0 := hs_zero _ h2
        have hv_eq : euc4SndCLM z₁ = euc4SndCLM z₂ := by
          have := congrArg euc4SndCLM hEq
          simpa [H_B, s31c_euc4Snd_euc2Prod, hs1, hs2] using this
        have hf_eq := congrArg euc4FstCLM hEq
        simp only [H_B, s31c_euc4Fst_euc2Prod, hs2, zero_smul, add_zero, hv_eq] at hf_eq
        have hAT_eq : s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, lam_sw ‖euc4SndCLM z₂‖ • euc4SndCLM z₂))
            (euc4FstCLM z₁ - euc4FstCLM z₂) = 0 := by
          rw [map_sub]; exact sub_eq_zero.mpr (add_left_cancel hf_eq)
        have hbox : euc2ProdToEuc4 (q_ex, lam_sw ‖euc4SndCLM z₂‖ • euc4SndCLM z₂) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) := by
          have hle : ‖lam_sw ‖euc4SndCLM z₂‖ • euc4SndCLM z₂‖ ≤ r_mid + Δ / 8 := by
            rw [norm_smul, Real.norm_of_nonneg (hlam_bd _).1]
            exact (mul_le_of_le_one_left (norm_nonneg _) (hlam_bd _).2).trans (by linarith [hz₂.2.2])
          simpa using hBox_pt 0 _ (by simp; positivity) hle
        have hlo := hAT_low _ hbox (euc4FstCLM z₁ - euc4FstCLM z₂)
        rw [hAT_eq, norm_zero] at hlo
        have hξ_eq : euc4FstCLM z₁ = euc4FstCLM z₂ :=
          sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith only [hlo, hcA]) (norm_nonneg _)))
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext hξ_eq hv_eq]
      · -- `z₁` has `‖v₁‖ ≥ r_b1 - Δ/8` (`s = 0`), `z₂` has `‖v₂‖ < r_b1 - Δ/8`:
        push Not at h2
        by_cases h1b : ‖euc4SndCLM z₁‖ ≤ r_b1 + Δ / 8
        · -- Both lie in Region 2 (`‖v‖ ≤ r_b1 + Δ/8`), so `H_B = K_2` on both!
          rw [hK2_eq_HB z₁ h1b, hK2_eq_HB z₂ (by linarith)] at hEq
          obtain ⟨hI1, hI2⟩ := hK2_lip z₁ z₂ (by linarith [hz₁.1, hδt0]) hz₁.2.2 (by linarith [hz₂.1, hδt0]) hz₂.2.2
          rw [hEq, sub_self, zero_sub, norm_neg] at hI1 hI2
          have hdv_le : ‖euc4SndCLM z₁ - euc4SndCLM z₂‖ ≤ 2 * M_T * ‖euc4FstCLM z₁ - euc4FstCLM z₂‖ := by
            linarith [hI1, norm_nonneg (euc4SndCLM z₁ - euc4SndCLM z₂)]
          have hbox2 : euc2ProdToEuc4 (q_ex, euc4SndCLM z₂) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) := by
            simpa using hBox_pt 0 (euc4SndCLM z₂) (by simp; positivity) (by linarith [hz₂.2.2])
          have hA := hAT_low _ hbox2 (euc4FstCLM z₁ - euc4FstCLM z₂)
          have hmul : (c_A / (8 * M_T)) * ‖euc4SndCLM z₁ - euc4SndCLM z₂‖ ≤ (c_A / 4) * ‖euc4FstCLM z₁ - euc4FstCLM z₂‖ := by
            have h' := mul_le_mul_of_nonneg_left hdv_le (by positivity : 0 ≤ c_A / (8 * M_T))
            have heq : (c_A / (8 * M_T)) * (2 * M_T * ‖euc4FstCLM z₁ - euc4FstCLM z₂‖) =
                (c_A / 4) * ‖euc4FstCLM z₁ - euc4FstCLM z₂‖ := by field_simp [hMT0.ne']; ring
            linarith
          have hξ_eq : euc4FstCLM z₁ = euc4FstCLM z₂ :=
            sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith only [hA, hI2, hmul, hcA]) (norm_nonneg _)))
          have hv_eq : euc4SndCLM z₁ = euc4SndCLM z₂ :=
            sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by rw [hξ_eq, sub_self, norm_zero, mul_zero] at hdv_le; exact hdv_le) (norm_nonneg _)))
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext hξ_eq hv_eq]
        · -- `‖v₁‖ > r_b1 + Δ/8` (`‖H_B,2 z₁‖ = ‖v₁‖ > r_b1 + Δ/8`), while `‖H_B,2 z₂‖ < r_b1 - Δ/8 + Δ/32 < r_b1`!
          push Not at h1b
          have hn1 : ‖euc4SndCLM (H_B z₁)‖ = ‖euc4SndCLM z₁‖ := by
            simp [H_B, s31c_euc4Snd_euc2Prod, hs_zero _ h1]
          have hn2 : ‖euc4SndCLM (H_B z₂)‖ ≤ ‖euc4SndCLM z₂‖ + Δ / 32 := by
            simp only [H_B, s31c_euc4Snd_euc2Prod]
            have htri := norm_add_le (euc4SndCLM z₂) (s_sw ‖euc4SndCLM z₂‖ • (T₂ (q_ex + euc4FstCLM z₂) (euc4SndCLM z₂) - euc4SndCLM z₂))
            rw [norm_smul, Real.norm_of_nonneg (hs_bd _).1] at htri
            have hsm := (mul_le_of_le_one_left (norm_nonneg _) (hs_bd _).2).trans (hT2_small _ _ hz₂.1 hz₂.2.2)
            linarith
          have hneq := congrArg (fun w : Euc4 => ‖euc4SndCLM w‖) hEq
          linarith
    · push Not at h1
      by_cases h2 : r_b1 + Δ / 8 < ‖euc4SndCLM z₂‖
      · have hs2 : s_sw ‖euc4SndCLM z₂‖ = 0 := hs_zero _ (by linarith)
        have hn2 : ‖euc4SndCLM (H_B z₂)‖ = ‖euc4SndCLM z₂‖ := by
          simp [H_B, s31c_euc4Snd_euc2Prod, hs2]
        have hn1 : ‖euc4SndCLM (H_B z₁)‖ ≤ ‖euc4SndCLM z₁‖ + Δ / 32 := by
          simp only [H_B, s31c_euc4Snd_euc2Prod]
          have htri := norm_add_le (euc4SndCLM z₁) (s_sw ‖euc4SndCLM z₁‖ • (T₂ (q_ex + euc4FstCLM z₁) (euc4SndCLM z₁) - euc4SndCLM z₁))
          rw [norm_smul, Real.norm_of_nonneg (hs_bd _).1] at htri
          have hsm := (mul_le_of_le_one_left (norm_nonneg _) (hs_bd _).2).trans (hT2_small _ _ hz₁.1 hz₁.2.2)
          linarith
        have hneq := congrArg (fun w : Euc4 => ‖euc4SndCLM w‖) hEq
        linarith
      · push Not at h2
        rw [hK2_eq_HB z₁ (by linarith), hK2_eq_HB z₂ h2] at hEq
        obtain ⟨hI1, hI2⟩ := hK2_lip z₁ z₂ (by linarith [hz₁.1, hδt0]) hz₁.2.2 (by linarith [hz₂.1, hδt0]) hz₂.2.2
        rw [hEq, sub_self, zero_sub, norm_neg] at hI1 hI2
        have hdv_le : ‖euc4SndCLM z₁ - euc4SndCLM z₂‖ ≤ 2 * M_T * ‖euc4FstCLM z₁ - euc4FstCLM z₂‖ := by
          linarith [hI1, norm_nonneg (euc4SndCLM z₁ - euc4SndCLM z₂)]
        have hbox2 : euc2ProdToEuc4 (q_ex, euc4SndCLM z₂) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) := by
          simpa using hBox_pt 0 (euc4SndCLM z₂) (by simp; positivity) (by linarith [hz₂.2.2])
        have hA := hAT_low _ hbox2 (euc4FstCLM z₁ - euc4FstCLM z₂)
        have hmul : (c_A / (8 * M_T)) * ‖euc4SndCLM z₁ - euc4SndCLM z₂‖ ≤ (c_A / 4) * ‖euc4FstCLM z₁ - euc4FstCLM z₂‖ := by
          have h' := mul_le_mul_of_nonneg_left hdv_le (by positivity : 0 ≤ c_A / (8 * M_T))
          have heq : (c_A / (8 * M_T)) * (2 * M_T * ‖euc4FstCLM z₁ - euc4FstCLM z₂‖) =
              (c_A / 4) * ‖euc4FstCLM z₁ - euc4FstCLM z₂‖ := by field_simp [hMT0.ne']; ring
          linarith
        have hξ_eq : euc4FstCLM z₁ = euc4FstCLM z₂ :=
          sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith only [hA, hI2, hmul, hcA]) (norm_nonneg _)))
        have hv_eq : euc4SndCLM z₁ = euc4SndCLM z₂ :=
          sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by rw [hξ_eq, sub_self, norm_zero, mul_zero] at hdv_le; exact hdv_le) (norm_nonneg _)))
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext hξ_eq hv_eq]
  -- Precompose `H_B` with the regular annulus map `P(u, w) = (δ_t • L_sgn w, ρ u)`:
  obtain ⟨hUρ_open, hUρ_sub, hρ_cd, hρ_bij, hρ_inj, hρ_norm⟩ :=
    s31c_radialReverse2D_regular (by linarith : 0 < r_end) hr_lt
  let r_of : ℝ → ℝ := fun s => r_mid - 2 * (r_mid - r_end) * (s - 1)
  let ρ : Euc 2 → Euc 2 := fun u => (r_of ‖u‖ / ‖u‖) • u
  let U_ρ : Set (Euc 2) := {u : Euc 2 | 1 / 2 < ‖u‖ ∧ 0 < r_of ‖u‖}
  let P_map : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (δ_t • s31cSeamL sgn (euc4SndCLM z), ρ (euc4FstCLM z))
  let U_P : Set Euc4 := euc4FstCLM ⁻¹' U_ρ
  have hUP_open : IsOpen U_P := hUρ_open.preimage euc4FstCLM.continuous
  have hP_cd : ContDiffOn ℝ ∞ P_map U_P := by
    have h1 : ContDiffOn ℝ ∞ (fun z : Euc4 => δ_t • s31cSeamL sgn (euc4SndCLM z)) U_P :=
      ((s31cSeamL sgn).contDiff.comp euc4SndCLM.contDiff).const_smul δ_t |>.contDiffOn
    have h2 : ContDiffOn ℝ ∞ (fun z : Euc4 => ρ (euc4FstCLM z)) U_P :=
      hρ_cd.comp euc4FstCLM.contDiff.contDiffOn (fun _ hz => hz)
    exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn (h1.prodMk h2)
  have hP_bij : ∀ z ∈ U_P, Function.Bijective (fderiv ℝ P_map z) := fun z hz => by
    suffices hinj : Function.Injective (fderiv ℝ P_map z) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rw [injective_iff_map_eq_zero]
    intro dz hdz
    have hP_diff : DifferentiableAt ℝ P_map z := (hP_cd.contDiffAt (hUP_open.mem_nhds hz)).differentiableAt (by simp)
    have hγ : HasDerivAt (fun t : ℝ => P_map (z + t • dz)) 0 0 := hdz ▸ childBAnn_hasDerivAt_comp_line hP_diff
    have hfst_d : HasDerivAt (fun t : ℝ => δ_t • s31cSeamL sgn (euc4SndCLM (z + t • dz)))
        (δ_t • s31cSeamL sgn (euc4SndCLM dz)) 0 := by
      have h1 := ((s31cSeamL sgn).hasFDerivAt.comp_hasDerivAt 0
        (euc4SndCLM.hasFDerivAt.comp_hasDerivAt 0 (childBAnn_hasDerivAt_line z dz))).const_smul δ_t
      exact h1
    have hfst0 : δ_t • s31cSeamL sgn (euc4SndCLM dz) = 0 :=
      hfst_d.unique ((euc4FstCLM.hasFDerivAt.comp_hasDerivAt 0 hγ).congr_deriv (map_zero euc4FstCLM)
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp [P_map, s31c_euc4Fst_euc2Prod]))
    have hw0 : euc4SndCLM dz = 0 :=
      (injective_iff_map_eq_zero _).mp (s31cSeamL_bijective sgn).1 _ ((smul_eq_zero.mp hfst0).resolve_left hδt0.ne')
    have hρ_diff : DifferentiableAt ℝ ρ (euc4FstCLM z) :=
      (hρ_cd.contDiffAt (hUρ_open.mem_nhds hz)).differentiableAt (by simp)
    have hsnd_d : HasDerivAt (fun t : ℝ => ρ (euc4FstCLM (z + t • dz)))
        (fderiv ℝ ρ (euc4FstCLM z) (euc4FstCLM dz)) 0 := by
      have hline_fst : HasDerivAt (fun t : ℝ => euc4FstCLM (z + t • dz)) (euc4FstCLM dz) 0 :=
        euc4FstCLM.hasFDerivAt.comp_hasDerivAt 0 (childBAnn_hasDerivAt_line z dz)
      have hρ_at : HasFDerivAt ρ (fderiv ℝ ρ (euc4FstCLM z)) (euc4FstCLM (z + (0 : ℝ) • dz)) := by
        simpa using hρ_diff.hasFDerivAt
      exact hρ_at.comp_hasDerivAt 0 hline_fst
    have hsnd0 : fderiv ℝ ρ (euc4FstCLM z) (euc4FstCLM dz) = 0 :=
      hsnd_d.unique ((euc4SndCLM.hasFDerivAt.comp_hasDerivAt 0 hγ).congr_deriv (map_zero euc4SndCLM)
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp [P_map, s31c_euc4Snd_euc2Prod]))
    have hu0 : euc4FstCLM dz = 0 := (injective_iff_map_eq_zero _).mp (hρ_bij _ hz).1 _ hsnd0
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod dz, show euc4ToEuc2Prod dz = (0, 0) from Prod.ext hu0 hw0]
    ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  have hP_ann : ∀ z ∈ cdx25B_annulus, P_map z ∈ {w : Euc4 | ‖euc4FstCLM w‖ ≤ δ_t ∧
      r_end ≤ ‖euc4SndCLM w‖ ∧ ‖euc4SndCLM w‖ ≤ r_mid} := fun z hz => by
    show ‖euc4FstCLM (P_map z)‖ ≤ δ_t ∧ r_end ≤ ‖euc4SndCLM (P_map z)‖ ∧ ‖euc4SndCLM (P_map z)‖ ≤ r_mid
    simp only [P_map, s31c_euc4Fst_euc2Prod, s31c_euc4Snd_euc2Prod]
    have hz1 : 1 ≤ ‖euc4FstCLM z‖ := hz.1
    have hz2 : ‖euc4FstCLM z‖ ≤ 3 / 2 := hz.2.1
    have hnr := hρ_norm (euc4FstCLM z) hz1 hz2
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hδt0.le, s31cSeamL_norm]
      exact mul_le_of_le_one_right hδt0.le hz.2.2
    · rw [hnr]; dsimp only [r_of]; nlinarith only [hz2, hr_lt]
    · rw [hnr]; dsimp only [r_of]; nlinarith only [hz1, hr_lt]
  let U_B : Set Euc4 := U_P ∩ P_map ⁻¹' U_H
  let Φ_B : Euc4 → Euc4 := H_B ∘ P_map
  have hUB_open : IsOpen U_B := hP_cd.continuousOn.isOpen_inter_preimage hUP_open hUH_open
  have hUB_sub : cdx25B_annulus ⊆ U_B := fun z hz => by
    have hpa := hP_ann z hz
    exact ⟨hUρ_sub ⟨hz.1, hz.2.1⟩, by linarith [hpa.1, hδt0], by linarith [hpa.2.1, hΔ0], by linarith [hpa.2.2, hΔ0]⟩
  have hΦB_cd : ContDiffOn ℝ ∞ Φ_B U_B := hHB_cd.comp (hP_cd.mono inter_subset_left) (fun _ hz => hz.2)
  have hΦB_bij : ∀ z ∈ U_B, Function.Bijective (fderiv ℝ Φ_B z) := fun z hz => by
    change Function.Bijective (fderiv ℝ (H_B ∘ P_map) z)
    rw [fderiv_comp z ((hHB_cd.contDiffAt (hUH_open.mem_nhds hz.2)).differentiableAt (by simp))
      ((hP_cd.contDiffAt (hUP_open.mem_nhds hz.1)).differentiableAt (by simp))]
    exact (hHB_bij _ hz.2).comp (hP_bij _ hz.1)
  have hΦB_inj : Set.InjOn Φ_B cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hPeq := hHB_inj (hP_ann z₁ hz₁) (hP_ann z₂ hz₂) hEq
    have hw_eq : euc4SndCLM z₁ = euc4SndCLM z₂ := by
      have h1 := congrArg euc4FstCLM hPeq
      simp only [P_map, s31c_euc4Fst_euc2Prod] at h1
      exact (s31cSeamL_bijective sgn).1 (smul_right_injective (Euc 2) hδt0.ne' h1)
    have hu_eq : euc4FstCLM z₁ = euc4FstCLM z₂ := by
      have h2 := congrArg euc4SndCLM hPeq
      simp only [P_map, s31c_euc4Snd_euc2Prod] at h2
      exact hρ_inj ⟨hz₁.1, hz₁.2.1⟩ ⟨hz₂.1, hz₂.2.1⟩ h2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext hu_eq hw_eq]
  refine ⟨U_B, Φ_B, hUB_open, hUB_sub, hΦB_cd, hΦB_bij, hΦB_inj, ?_, ?_, ?_, ?_⟩
  · -- Exact inner boundary `‖u‖ = 1`:
    intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hρ1 : ρ q.1.1.1 = r_mid • q.1.1.1 := by simp [ρ, r_of, hu1]
    have hnr : ‖r_mid • q.1.1.1‖ = r_mid := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hu1, mul_one]
    have hlam0 : lam_sw r_mid = 0 := hlam_zero r_mid (by linarith)
    have hs0 : s_sw r_mid = 0 := hs_zero r_mid (by dsimp only [r_b1]; linarith)
    change H_B (P_map (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))) = _
    simp only [P_map, H_B, s31c_euc4Fst_euc2Prod, s31c_euc4Snd_euc2Prod, hρ1, hnr, hlam0, hs0,
      zero_smul, add_zero, map_smul]
  · -- Exact outer boundary `‖u‖ = 3/2`:
    intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hu32 : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1, mul_one]
    have hρ32 : ρ ((3 / 2 : ℝ) • q.1.1.1) = r_end • q.1.1.1 := by
      dsimp only [ρ, r_of]; rw [hu32, smul_smul]; congr 1; ring
    have hnr : ‖r_end • q.1.1.1‖ = r_end := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hu1, mul_one]
    have hlam1 : lam_sw r_end = 1 := hlam_one r_end (by dsimp only [r_b1]; linarith)
    have hs1 : s_sw r_end = 1 := hs_one r_end (by linarith)
    change H_B (P_map (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
    simp only [P_map, H_B, R₁, T₁, T₂, s31c_euc4Fst_euc2Prod, s31c_euc4Snd_euc2Prod, hρ32, hnr, hlam1, hs1, one_smul]
    conv_rhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Φ_tr (euc2ProdToEuc4 (q_ex + δ_t • s31cSeamL sgn q.1.2.1, r_end • q.1.1.1)))]
    congr 1; apply Prod.ext
    · change _ = euc4FstCLM (Φ_tr _); abel_nf
    · change _ = euc4SndCLM (Φ_tr _); abel_nf
  · -- Range containment: `u ∈ ball u_seam δ_room`, outward margin `≥ (c_out/2)*L_ex`, `1 < ‖v‖ ≤ r_mid`:
    intro z hz
    set ξ := δ_t • s31cSeamL sgn (euc4SndCLM z)
    set v := ρ (euc4FstCLM z)
    have hξ_le : ‖ξ‖ ≤ δ_t := by
      dsimp only [ξ]; rw [norm_smul, Real.norm_of_nonneg hδt0.le, s31cSeamL_norm]; exact mul_le_of_le_one_right hδt0.le hz.2.2
    have hv_lo : r_end ≤ ‖v‖ := by simpa [P_map, s31c_euc4Snd_euc2Prod, v] using (hP_ann z hz).2.1
    have hv_hi : ‖v‖ ≤ r_mid := by simpa [P_map, s31c_euc4Snd_euc2Prod, v] using (hP_ann z hz).2.2
    set v_lam := lam_sw ‖v‖ • v
    have hvlam_hi : ‖v_lam‖ ≤ r_mid := by
      dsimp only [v_lam]; rw [norm_smul, Real.norm_of_nonneg (hlam_bd _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hlam_bd _).2).trans hv_hi
    have hfst : (euc4ToEuc2Prod (Φ_B z)).1 =
        T₁ q_ex v_lam + s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v_lam)) ξ + s_sw ‖v‖ • R₁ ξ v := by
      change (euc4ToEuc2Prod (H_B (P_map z))).1 = _
      simp only [H_B, P_map, s31c_euc4Fst_euc2Prod, s31c_euc4Snd_euc2Prod, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    have hsnd : (euc4ToEuc2Prod (Φ_B z)).2 = v + s_sw ‖v‖ • (T₂ (q_ex + ξ) v - v) := by
      change (euc4ToEuc2Prod (H_B (P_map z))).2 = _
      simp only [H_B, P_map, s31c_euc4Fst_euc2Prod, s31c_euc4Snd_euc2Prod, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    -- Outward & ball bounds on `T₁ q_ex v_lam`:
    obtain ⟨hT1_out, hT1_norm⟩ := s31c_seamTrans_T1_outward hδ₀ hε₀ hMT0.le hW_open hBox_sub hΦ_cd hΦ_disc
      hBd hLip hD0 hOrth hOut (q := q_ex) (v := v_lam) (by rw [hqex_dist]; linarith [hL_box, hδt0])
      (by linarith [hvlam_hi, hrmid_hi, hΔ0]) hLex0.le
    rw [hqex_dist] at hT1_out hT1_norm
    have hρlam_le : max 0 (‖v_lam‖ - 1) ≤ ρ_hi := max_le hρhi0.le (by dsimp only [ρ_hi]; linarith)
    have hρlam_sq : (max 0 (‖v_lam‖ - 1)) ^ 2 ≤ ρ_hi ^ 2 :=
      sq_le_sq' (by linarith [le_max_left (0 : ℝ) (‖v_lam‖ - 1), hρhi0]) hρlam_le
    -- Perturbation `‖A_T(q_ex, v_lam) ξ + s • R₁ ξ v‖ ≤ 2 * M_T * δ_t`:
    have hATξ : ‖s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v_lam)) ξ‖ ≤ M_T * δ_t := by
      have hbox : euc2ProdToEuc4 (q_ex, v_lam) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) := by
        simpa using hBox_pt 0 v_lam (by simp; positivity) (by linarith)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (s31cSeam_block_norm_le (hBd _ hbox)).1 hξ_le (norm_nonneg _) hMT0.le)
    have hR1_le : ‖s_sw ‖v‖ • R₁ ξ v‖ ≤ M_T * δ_t := by
      rw [norm_smul, Real.norm_of_nonneg (hs_bd _).1]
      have hR : ‖R₁ ξ v‖ ≤ M_T * δ_t := by
        have hbox : euc2ProdToEuc4 (q_ex, v) ∈ s31cSeamBox s31cSeamP0 δ₀ (1 + ε₀) := by
          simpa using hBox_pt 0 v (by simp; positivity) (by linarith)
        -- MVT on `R₁`: `‖R₁ ξ v‖ ≤ M_T * δ_t^2 ≤ M_T * δ_t`!
        let g : Euc 2 → Euc 2 := fun a => R₁ a v
        have h0 : g 0 = 0 := by simp [g, R₁]
        have hm := (convex_closedBall (0 : Euc 2) δ_t).norm_image_sub_le_of_norm_fderiv_le (f := g) (C := M_T * δ_t)
          (fun a ha => by
            have ha_le : ‖a‖ ≤ δ_t := mem_closedBall_zero_iff.mp ha
            have hmem := hBox_sub (hBox_pt a v (by linarith) (by linarith))
            have h1 := (hΦ_cd.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt (by simp)
            have h2 : DifferentiableAt ℝ (fun u : Euc 2 => euc2ProdToEuc4 (q_ex + u, v)) a :=
              (s31cSeamIn1.differentiableAt.const_add (euc2ProdToEuc4 (q_ex, v))).congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun u => by
                  change euc2ProdToEuc4CLM (q_ex + u, v) = euc2ProdToEuc4CLM (q_ex, v) + euc2ProdToEuc4CLM (u, 0)
                  rw [← map_add]; simp)
            exact ((euc4FstCLM.differentiableAt.comp _ (h1.comp a h2)).sub (differentiableAt_const _)).sub
              (s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v))).differentiableAt)
          (fun a ha => by
            have ha_le : ‖a‖ ≤ δ_t := mem_closedBall_zero_iff.mp ha
            have hbox1 := hBox_pt a v (by linarith) (by linarith)
            have h1 := (hΦ_cd.contDiffAt (hW_open.mem_nhds (hBox_sub hbox1))).differentiableAt (by simp)
            have h2 : HasFDerivAt (fun u : Euc 2 => euc2ProdToEuc4 (q_ex + u, v)) s31cSeamIn1 a := by
              have := (s31cSeamIn1.hasFDerivAt (x := a)).const_add (euc2ProdToEuc4 (q_ex, v))
              exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
                change euc2ProdToEuc4CLM (q_ex + u, v) = euc2ProdToEuc4CLM (q_ex, v) + euc2ProdToEuc4CLM (u, 0)
                rw [← map_add]; simp)
            have hfd : fderiv ℝ g a = s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex + a, v)) -
                s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v)) :=
              (((euc4FstCLM.hasFDerivAt.comp _ (h1.hasFDerivAt.comp a h2)).sub_const _).sub
                (s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v))).hasFDerivAt).fderiv
            rw [hfd]
            have hdiff := (s31cSeam_block_diff_le (hLip _ hbox1 _ hbox)).1
            have hdist : ‖euc2ProdToEuc4 (q_ex + a, v) - euc2ProdToEuc4 (q_ex, v)‖ = ‖a‖ := by
              have : euc2ProdToEuc4 (q_ex + a, v) - euc2ProdToEuc4 (q_ex, v) = s31cSeamIn1 a := by
                change euc2ProdToEuc4CLM (q_ex + a, v) - euc2ProdToEuc4CLM (q_ex, v) = euc2ProdToEuc4CLM (a, 0)
                rw [← map_sub]; simp
              rw [this, s31cSeamIn1_norm]
            rw [hdist] at hdiff; exact hdiff.trans (mul_le_mul_of_nonneg_left ha_le hMT0.le))
          (mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact hδt0.le)) (mem_closedBall_zero_iff.mpr hξ_le)
        rw [h0, sub_zero, sub_zero] at hm
        have hδ1 : δ_t ≤ 1 := by nlinarith only [hS2_64, hMT1, hδt0]
        exact hm.trans (mul_le_of_le_one_right (by positivity) (hξ_le.trans hδ1))
      exact (mul_le_of_le_one_left (norm_nonneg _) (hs_bd _).2).trans hR
    have hpert : ‖s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v_lam)) ξ + s_sw ‖v‖ • R₁ ξ v‖ ≤ 2 * M_T * δ_t := by
      linarith [norm_add_le (s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v_lam)) ξ) (s_sw ‖v‖ • R₁ ξ v), hATξ, hR1_le]
    have hT2_err : ‖s_sw ‖v‖ • (T₂ (q_ex + ξ) v - v)‖ ≤ Δ / 32 := by
      rw [norm_smul, Real.norm_of_nonneg (hs_bd _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hs_bd _).2).trans (hT2_small ξ v hξ_le hv_hi)
    rw [hfst, hsnd]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have htri := norm_add_le (T₁ q_ex v_lam - u_seam) (s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v_lam)) ξ + s_sw ‖v‖ • R₁ ξ v)
      rw [show T₁ q_ex v_lam - u_seam + (s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v_lam)) ξ + s_sw ‖v‖ • R₁ ξ v) =
          T₁ q_ex v_lam + s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v_lam)) ξ + s_sw ‖v‖ • R₁ ξ v - u_seam by abel] at htri
      have hmul_ρ : max 0 (‖v_lam‖ - 1) * L_ex ≤ ρ_hi * L_ex := mul_le_mul_of_nonneg_right hρlam_le hLex0.le
      nlinarith only [htri, hT1_norm, hpert, hρlam_sq, hmul_ρ, hRoom_hi, hMT0]
    · have hadd : T₁ q_ex v_lam + s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v_lam)) ξ + s_sw ‖v‖ • R₁ ξ v - u_seam =
          (T₁ q_ex v_lam - u_seam) + (s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v_lam)) ξ + s_sw ‖v‖ • R₁ ξ v) := by abel
      rw [hadd, inner_add_left]
      have hrem : |inner ℝ (s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v_lam)) ξ + s_sw ‖v‖ • R₁ ξ v) z_seam.1| ≤ 2 * M_T * δ_t := by
        calc |inner ℝ _ z_seam.1| ≤ ‖s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v_lam)) ξ + s_sw ‖v‖ • R₁ ξ v‖ * ‖z_seam.1‖ :=
              abs_real_inner_le_norm _ _
          _ = ‖s31cSeamAT Φ_tr (euc2ProdToEuc4 (q_ex, v_lam)) ξ + s_sw ‖v‖ • R₁ ξ v‖ := by
              rw [norm_eq_one_of_boundaryS1 z_seam, mul_one]
          _ ≤ 2 * M_T * δ_t := hpert
      have hmul_ρ : max 0 (‖v_lam‖ - 1) * L_ex ≤ ρ_hi * L_ex := mul_le_mul_of_nonneg_right hρlam_le hLex0.le
      have hq0 : q_ex 0 - s31cMerTubeSeamAlpha = L_ex := rfl
      rw [hq0] at hT1_out
      nlinarith only [hT1_out, (abs_le.mp hrem).1, hρlam_sq, hmul_ρ, hRoom_lo, hMT0]
    · have hrev := norm_sub_norm_le v (-(s_sw ‖v‖ • (T₂ (q_ex + ξ) v - v)))
      rw [sub_neg_eq_add, norm_neg] at hrev
      have hΔ_le : Δ / 32 < r_end - 1 := by dsimp only [Δ]; linarith [hΔ_lt]
      linarith
    · by_cases hv_hi_zone : r_b1 - Δ / 8 ≤ ‖v‖
      · rw [hs_zero _ hv_hi_zone, zero_smul, add_zero]; exact hv_hi
      · push Not at hv_hi_zone
        have htri := norm_add_le v (s_sw ‖v‖ • (T₂ (q_ex + ξ) v - v))
        dsimp only [r_b1] at hv_hi_zone; linarith [htri, hT2_err, hrmid_eq]
  · -- Explicit disjointness on `cdx25B_openAnnulus` from `Φ_tr '' {y ∈ Box₀ | ‖y.1 - p₀‖ ≤ 4*L_ex, ‖y.2‖ ≤ r_end}`!
    intro z hz y hy hy_q hy_v hEq
    set ξ := δ_t • s31cSeamL sgn (euc4SndCLM z)
    set v := ρ (euc4FstCLM z)
    have hξ_le : ‖ξ‖ ≤ δ_t := by
      dsimp only [ξ]; rw [norm_smul, Real.norm_of_nonneg hδt0.le, s31cSeamL_norm]; exact mul_le_of_le_one_right hδt0.le hz.2.2
    have hv_gt : r_end < ‖v‖ := by
      have hz1 : 1 ≤ ‖euc4FstCLM z‖ := hz.1
      have hz2 : ‖euc4FstCLM z‖ < 3 / 2 := hz.2.1
      rw [hρ_norm (euc4FstCLM z) hz1 hz2.le]; dsimp only [r_of]; nlinarith only [hz2, hr_lt]
    have hv_hi : ‖v‖ ≤ r_mid := by
      simpa [P_map, s31c_euc4Snd_euc2Prod, v] using (hP_ann z ⟨hz.1, hz.2.1.le, hz.2.2⟩).2.2
    by_cases hv_low : ‖v‖ ≤ r_end + Δ / 8
    · -- Near `r_end`: `lam_sw = 1` and `s_sw = 1`, so `Φ_B z = Φ_tr (q_ex + ξ, v)`, contradicting `hΦ_inj`!
      have hlam1 : lam_sw ‖v‖ = 1 := hlam_one _ (by dsimp only [r_b1]; linarith)
      have hs1 : s_sw ‖v‖ = 1 := hs_one _ hv_low
      have hΦB_eq : Φ_B z = Φ_tr (euc2ProdToEuc4 (q_ex + ξ, v)) := by
        change H_B (P_map z) = _
        simp only [P_map, H_B, R₁, T₁, T₂, s31c_euc4Fst_euc2Prod, s31c_euc4Snd_euc2Prod, hlam1, hs1, one_smul, ξ, v]
        conv_rhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Φ_tr (euc2ProdToEuc4 (q_ex + ξ, v)))]
        congr 1; apply Prod.ext
        · change _ = euc4FstCLM (Φ_tr _); abel_nf; rfl
        · change _ = euc4SndCLM (Φ_tr _); abel_nf; rfl
      rw [hΦB_eq] at hEq
      have harg_W : euc2ProdToEuc4 (q_ex + ξ, v) ∈ W_tr :=
        hBox_sub (hBox_pt ξ v (by linarith) (by linarith))
      have harg_eq : euc2ProdToEuc4 (q_ex + ξ, v) = y := hΦ_inj harg_W (hBox_sub hy) hEq
      have hv_eq : v = euc4SndCLM y := by simpa [s31c_euc4Snd_euc2Prod] using congrArg euc4SndCLM harg_eq
      rw [hv_eq] at hv_gt; linarith
    · -- Away from `r_end` (`‖v‖ > r_end + Δ/8`): `‖euc4SndCLM (Φ_B z)‖ > r_end + (3/32)*Δ > ‖euc4SndCLM (Φ_tr y)‖`!
      push Not at hv_low
      have hΦB_lo : r_end + (3 / 32 : ℝ) * Δ < ‖euc4SndCLM (Φ_B z)‖ := by
        have hsnd : euc4SndCLM (Φ_B z) = v + s_sw ‖v‖ • (T₂ (q_ex + ξ) v - v) := by
          change euc4SndCLM (H_B (P_map z)) = _
          simp only [H_B, P_map, s31c_euc4Fst_euc2Prod, s31c_euc4Snd_euc2Prod]; rfl
        rw [hsnd]
        have hrev := norm_sub_norm_le v (-(s_sw ‖v‖ • (T₂ (q_ex + ξ) v - v)))
        rw [sub_neg_eq_add, norm_neg] at hrev
        have herr : ‖s_sw ‖v‖ • (T₂ (q_ex + ξ) v - v)‖ ≤ Δ / 32 := by
          rw [norm_smul, Real.norm_of_nonneg (hs_bd _).1]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hs_bd _).2).trans (hT2_small ξ v hξ_le hv_hi)
        linarith
      have hΦy_hi : ‖euc4SndCLM (Φ_tr y)‖ ≤ r_end + Δ / 32 := by
        have hy_app := s31c_seamTrans_T2_approx hδ₀ hε₀ hMT0.le hW_open hBox_sub hΦ_cd hΦ_disc hBd hLip hD0
          hy.1 hy.2
        have hy_eta : euc2ProdToEuc4 (euc4FstCLM y, euc4SndCLM y) = y := euc2ProdToEuc4_euc4ToEuc2Prod y
        rw [hy_eta] at hy_app
        have hρy : (max 0 (‖euc4SndCLM y‖ - 1)) ^ 2 ≤ ρ_hi ^ 2 :=
          sq_le_sq' (by linarith [le_max_left (0 : ℝ) (‖euc4SndCLM y‖ - 1), hρhi0])
            (max_le hρhi0.le (by dsimp only [ρ_hi]; linarith))
        have herr : ‖euc4SndCLM (Φ_tr y) - euc4SndCLM y‖ ≤ Δ / 32 := by
          have h1 : M_T * (4 * L_ex + ρ_hi ^ 2) ≤ 4 * (Δ / (128 * C_st)) := by
            have : 0 ≤ M_T * ρ_hi ^ 2 := by positivity
            linarith [hS3_Δ]
          have h2 : 4 * (Δ / (128 * C_st)) ≤ Δ / 32 := by
            have := div_le_div_of_nonneg_left hΔ0.le (by positivity : (0 : ℝ) < 128) (by linarith : 128 ≤ 128 * C_st)
            linarith
          nlinarith only [hy_app, hy_q, hρy, h1, h2, hMT0]
        have htri := norm_add_le (euc4SndCLM (Φ_tr y) - euc4SndCLM y) (euc4SndCLM y)
        rw [sub_add_cancel] at htri; linarith
      have hneq := congrArg (fun w : Euc4 => ‖euc4SndCLM w‖) hEq
      linarith

end StageBAdapter

#print axioms s31cSmoothTransDerivBound
#print axioms s31c_radialReverse2D_regular
#print axioms s31c_schur_fderiv_bij_of_lip
#print axioms s31c_seam_stageB_adapter4D

end Poincare4DModern.Core
