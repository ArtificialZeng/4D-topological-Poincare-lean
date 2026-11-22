import A9YSeamRead
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Metric Topology Filter
open scoped ContDiff

namespace Poincare4D.A9Y
open GlobalSelfPlumbing (Plane)

/-- Pure calculus `C²` obstruction: a smooth (`C^∞`) rank-2 immersion `N : Plane → FourSpace`
cannot have `(N x).2.im = 0`, `(N x).2.re = 0` on `(N x).1.im ≥ 0`, and
`-C * (N x).1.im^2 ≤ (N x).2.re ≤ -c * (N x).1.im^2` (`c > 0`) on `(N x).1.im < 0`
around a point `p₀` with `(N p₀).1.im = 0`. -/
theorem c2_halfplane_quadratic_obstruction (N : Plane → FourSpace) (p₀ : Plane)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hN : ContDiffAt ℝ ∞ N p₀) (hiN : Function.Injective (fderiv ℝ N p₀))
    (h0 : (N p₀).1.im = 0)
    (hnear : ∀ᶠ x in 𝓝 p₀,
      (N x).2.im = 0 ∧
      (0 ≤ (N x).1.im → (N x).2.re = 0) ∧
      ((N x).1.im < 0 → -C * (N x).1.im ^ 2 ≤ (N x).2.re ∧ (N x).2.re ≤ -c * (N x).1.im ^ 2)) :
    False := by
  let N1 : Plane → ℂ := fun x => (N x).1
  let N2 : Plane → ℂ := fun x => (N x).2
  let u : Plane → ℝ := fun x => (N x).2.re
  let v : Plane → ℝ := fun x => (N x).2.im
  let y : Plane → ℝ := fun x => (N x).1.im
  have hN1 : ContDiffAt ℝ ∞ N1 p₀ := (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.contDiffAt.comp p₀ hN
  have hN2 : ContDiffAt ℝ ∞ N2 p₀ := (ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff.contDiffAt.comp p₀ hN
  have hu : ContDiffAt ℝ ∞ u p₀ := Complex.reCLM.contDiff.contDiffAt.comp p₀ hN2
  have hv : ContDiffAt ℝ ∞ v p₀ := Complex.imCLM.contDiff.contDiffAt.comp p₀ hN2
  have hy : ContDiffAt ℝ ∞ y p₀ := Complex.imCLM.contDiff.contDiffAt.comp p₀ hN1
  have hu0 : u p₀ = 0 := hnear.self_of_nhds.2.1 h0.ge
  -- Step 1: fderiv v p₀ = 0
  have hfv : fderiv ℝ v p₀ = 0 := by
    have hev : v =ᶠ[𝓝 p₀] (fun _ => (0 : ℝ)) := by
      filter_upwards [hnear] with x hx; exact hx.1
    rw [hev.fderiv_eq]
    exact fderiv_const_apply (0 : ℝ)
  -- Step 2: fderiv u p₀ = 0 (since |u x| ≤ C * (y x)^2 near p₀ and y p₀ = 0)
  have hfu : fderiv ℝ u p₀ = 0 := by
    ext w
    simp only [zero_apply]
    let γ : ℝ → Plane := fun t => p₀ + t • w
    have hγ : ContDiff ℝ ∞ γ := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hγ0 : γ 0 = p₀ := by simp [γ]
    have hdu : HasDerivAt (u ∘ γ) (fderiv ℝ u p₀ w) 0 := by
      have hd1 : HasFDerivAt u (fderiv ℝ u p₀) (γ 0) :=
        hγ0.symm ▸ (hu.differentiableAt (by simp)).hasFDerivAt
      have hd2 : HasDerivAt γ w 0 := by
        simpa [γ] using (hasDerivAt_id (0 : ℝ)).smul_const w |>.const_add p₀
      exact hd1.comp_hasDerivAt 0 hd2
    have hdy : HasDerivAt (y ∘ γ) (fderiv ℝ y p₀ w) 0 := by
      have hd1 : HasFDerivAt y (fderiv ℝ y p₀) (γ 0) :=
        hγ0.symm ▸ (hy.differentiableAt (by simp)).hasFDerivAt
      have hd2 : HasDerivAt γ w 0 := by
        simpa [γ] using (hasDerivAt_id (0 : ℝ)).smul_const w |>.const_add p₀
      exact hd1.comp_hasDerivAt 0 hd2
    have hdy2 : HasDerivAt (fun t => C * (y (γ t)) ^ 2) 0 0 := by
      have h1 := (hdy.mul hdy).const_mul C
      have hy0 : y (γ 0) = 0 := by rw [hγ0]; exact h0
      have hcoef : C * (fderiv ℝ y p₀ w * y (γ 0) + y (γ 0) * fderiv ℝ y p₀ w) = 0 := by
        rw [hy0]; ring
      have hfun : (fun t => C * (y (γ t) * y (γ t))) = (fun t => C * y (γ t) ^ 2) := by
        funext t; rw [sq]
      exact (hfun ▸ h1).congr_deriv hcoef
    have hu_zero : HasDerivAt (u ∘ γ) 0 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hslope_bound : Tendsto (fun t : ℝ => t⁻¹ • (C * (y (γ (0 + t))) ^ 2 - C * (y (γ 0)) ^ 2)) (𝓝[≠] 0) (𝓝 0) :=
        hasDerivAt_iff_tendsto_slope_zero.mp hdy2
      have hnorm_bound : Tendsto (fun t : ℝ => ‖t⁻¹ • (C * (y (γ (0 + t))) ^ 2 - C * (y (γ 0)) ^ 2)‖) (𝓝[≠] 0) (𝓝 0) := by
        simpa using hslope_bound.norm
      refine squeeze_zero_norm' ?_ hnorm_bound
      have hnear_γ : ∀ᶠ t in 𝓝 (0 : ℝ),
          (0 ≤ y (γ t) → u (γ t) = 0) ∧
          (y (γ t) < 0 → -C * y (γ t) ^ 2 ≤ u (γ t) ∧ u (γ t) ≤ -c * y (γ t) ^ 2) := by
        have hcont : ContinuousAt γ 0 := hγ.continuous.continuousAt
        filter_upwards [hcont.preimage_mem_nhds (hγ0.symm ▸ hnear)] with t ht
        exact ⟨ht.2.1, ht.2.2⟩
      filter_upwards [nhdsWithin_le_nhds hnear_γ] with t ht
      have hle : |u (γ t)| ≤ C * y (γ t) ^ 2 := by
        rcases le_or_gt 0 (y (γ t)) with hpos | hneg
        · rw [ht.1 hpos, abs_zero]; positivity
        · obtain ⟨h1, h2⟩ := ht.2 hneg
          have h2' : u (γ t) ≤ 0 := h2.trans (by nlinarith [sq_nonneg (y (γ t))])
          rw [abs_of_nonpos h2']
          linarith
      have hy0 : y p₀ = 0 := h0
      simp only [Function.comp_apply, zero_add, hγ0, hu0, hy0, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul]
      rw [abs_of_nonneg hC, abs_of_nonneg (sq_nonneg (y (γ t)))]
      exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    exact hdu.unique hu_zero
  -- Step 3: fderiv N2 p₀ = 0, so fderiv N1 p₀ is injective, hence surjective
  have hfN2 : fderiv ℝ N2 p₀ = 0 := by
    ext w
    have h1 : (fderiv ℝ N2 p₀ w).re = 0 := by
      have hcomp := (Complex.reCLM.hasFDerivAt.comp p₀ (hN2.differentiableAt (by simp)).hasFDerivAt).fderiv
      have := congrArg (fun L : Plane →L[ℝ] ℝ => L w) (hcomp.symm.trans hfu)
      simpa using this
    have h2 : (fderiv ℝ N2 p₀ w).im = 0 := by
      have hcomp := (Complex.imCLM.hasFDerivAt.comp p₀ (hN2.differentiableAt (by simp)).hasFDerivAt).fderiv
      have := congrArg (fun L : Plane →L[ℝ] ℝ => L w) (hcomp.symm.trans hfv)
      simpa using this
    exact Complex.ext h1 h2
  have hiN1 : Function.Injective (fderiv ℝ N1 p₀) := by
    intro w₁ w₂ hw
    apply hiN
    have hdN : HasFDerivAt N ((fderiv ℝ N1 p₀).prod (fderiv ℝ N2 p₀)) p₀ :=
      (hN1.differentiableAt (by simp)).hasFDerivAt.prodMk (hN2.differentiableAt (by simp)).hasFDerivAt
    rw [hdN.fderiv]
    exact Prod.ext hw (by simp [hfN2])
  have hsurjN1 : Function.Surjective (fderiv ℝ N1 p₀) :=
    LinearMap.injective_iff_surjective.mp hiN1
  obtain ⟨w, hw⟩ := hsurjN1 Complex.I
  -- Step 4: restrict to the line γ(t) = p₀ + t • w where h'(0) = 1
  let γ : ℝ → Plane := fun t => p₀ + t • w
  let g : ℝ → ℝ := u ∘ γ
  let h : ℝ → ℝ := y ∘ γ
  have hγ : ContDiff ℝ ∞ γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ0 : γ 0 = p₀ := by simp [γ]
  have hg_smooth : ContDiffAt ℝ ∞ g 0 := (hγ0.symm ▸ hu).comp 0 hγ.contDiffAt
  have hdh : HasDerivAt h 1 0 := by
    have hd1 : HasFDerivAt N1 (fderiv ℝ N1 p₀) (γ 0) :=
      hγ0.symm ▸ (hN1.differentiableAt (by simp)).hasFDerivAt
    have hd2 : HasDerivAt γ w 0 := by
      simpa [γ] using (hasDerivAt_id (0 : ℝ)).smul_const w |>.const_add p₀
    have hd3 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hd1.comp_hasDerivAt 0 hd2)
    have hval : Complex.imCLM (fderiv ℝ N1 p₀ w) = 1 := by rw [hw]; simp
    rw [hval] at hd3
    exact hd3
  have hh0 : h 0 = 0 := by change y (γ 0) = 0; rw [hγ0]; exact h0
  have hg0 : g 0 = 0 := by change u (γ 0) = 0; rw [hγ0]; exact hu0
  -- Choose δ > 0 so that on (-δ, δ): hnear holds, g is differentiable, and |h t / t - 1| < 1/2
  have hslope_h : Tendsto (fun t : ℝ => t⁻¹ * h t) (𝓝[≠] 0) (𝓝 1) := by
    simpa [hh0, smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hdh
  have hbound_h : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (1 / 2 : ℝ) < t⁻¹ * h t :=
    hslope_h.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hnear_γ : ∀ᶠ t in 𝓝 (0 : ℝ),
      (0 ≤ h t → g t = 0) ∧
      (h t < 0 → -C * h t ^ 2 ≤ g t ∧ g t ≤ -c * h t ^ 2) := by
    filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hnear)] with t ht
    exact ⟨ht.2.1, ht.2.2⟩
  have hg_diff_near : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g t := by
    have h2 : ContDiffAt ℝ 2 g 0 := hg_smooth.of_le (by simp)
    filter_upwards [h2.eventually (by simp)] with t ht
    exact ht.differentiableAt (by norm_num)
  have hg_d2 : DifferentiableAt ℝ (deriv g) 0 := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ g) 0 :=
      hg_smooth.fderiv_right (m := 1) (by simp)
    have h1' : ContDiffAt ℝ 1 (deriv g) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0 h1
    exact h1'.differentiableAt (by norm_num)
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp
    (hnear_γ.and (hg_diff_near.and (eventually_nhdsWithin_iff.mp hbound_h)))
  -- On (0, δ), g = 0, so deriv g = 0 on (0, δ), hence deriv g 0 = 0 and deriv (deriv g) 0 = 0
  have hg_pos_zero : ∀ t ∈ Ioo (0 : ℝ) δ, g t = 0 := by
    intro t ht
    have hdt : dist t 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2
    obtain ⟨h1, _, h3⟩ := hδ_prop hdt
    have hht : (1 / 2 : ℝ) < t⁻¹ * h t := h3 ht.1.ne'
    have hhpos : 0 < h t := by
      have hmul := mul_lt_mul_of_pos_left hht ht.1
      rw [mul_inv_cancel_left₀ ht.1.ne'] at hmul
      linarith [ht.1]
    exact h1.1 hhpos.le
  have hdg_pos_zero : ∀ t ∈ Ioo (0 : ℝ) δ, deriv g t = 0 := by
    intro t ht
    have hev : g =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hg_pos_zero
    rw [hev.deriv_eq, deriv_const]
  have hdg0 : deriv g 0 = 0 := by
    have hlim : Tendsto (deriv g) (𝓝[>] 0) (𝓝 (deriv g 0)) :=
      hg_d2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim0 : Tendsto (deriv g) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
      exact (hdg_pos_zero t ht).symm
    exact tendsto_nhds_unique hlim hlim0
  have hddg0 : deriv (deriv g) 0 = 0 := by
    have hsub : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun t ht => ne_of_gt ht
    have hlim : Tendsto (fun t : ℝ => t⁻¹ * (deriv g t - deriv g 0)) (𝓝[>] 0) (𝓝 (deriv (deriv g) 0)) := by
      simpa [smul_eq_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp hg_d2.hasDerivAt).mono_left
        (nhdsWithin_mono 0 hsub)
    have hlim0 : Tendsto (fun t : ℝ => t⁻¹ * (deriv g t - deriv g 0)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
      simp [hdg_pos_zero t ht, hdg0]
    exact tendsto_nhds_unique hlim hlim0
  -- On (-δ₁, 0), |deriv g s / s| < c/8, contradicting MVT on [t, 0]
  have hslope_dg : Tendsto (fun s : ℝ => s⁻¹ * deriv g s) (𝓝[≠] 0) (𝓝 0) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp hg_d2.hasDerivAt
    simpa [hdg0, hddg0, smul_eq_mul] using h
  have hsmall_dg : ∀ᶠ s in 𝓝[≠] (0 : ℝ), |s⁻¹ * deriv g s| < c / 8 := by
    have := hslope_dg.eventually (Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < c / 8))
    filter_upwards [this] with s hs
    simpa [Real.dist_eq] using hs
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hsmall_dg)
  let t := -min (δ / 2) (δ₁ / 2)
  have ht_neg : t < 0 := by
    have : 0 < min (δ / 2) (δ₁ / 2) := lt_min (by positivity) (by positivity)
    linarith
  have ht_abs_δ : |t| < δ := by
    rw [abs_of_neg ht_neg]; dsimp [t]; linarith [min_le_left (δ / 2) (δ₁ / 2)]
  have ht_abs_δ₁ : |t| < δ₁ := by
    rw [abs_of_neg ht_neg]; dsimp [t]; linarith [min_le_right (δ / 2) (δ₁ / 2)]
  have hcont_Icc : ContinuousOn g (Icc t 0) := by
    intro x hx
    have hxδ : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonpos hx.2]
      linarith [hx.1, ht_abs_δ, abs_of_neg ht_neg]
    exact (hδ_prop hxδ).2.1.continuousAt.continuousWithinAt
  have hdiff_Ioo : DifferentiableOn ℝ g (Ioo t 0) := by
    intro x hx
    have hxδ : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hx.2]
      linarith [hx.1, ht_abs_δ, abs_of_neg ht_neg]
    exact (hδ_prop hxδ).2.1.differentiableWithinAt
  obtain ⟨s, hs, hms⟩ := exists_deriv_eq_slope g ht_neg hcont_Icc hdiff_Ioo
  have ht_dist : dist t 0 < δ := by rw [Real.dist_eq, sub_zero]; exact ht_abs_δ
  obtain ⟨h1t, _, h3t⟩ := hδ_prop ht_dist
  have hht_slope : (1 / 2 : ℝ) < t⁻¹ * h t := h3t ht_neg.ne
  have hht_neg : h t < t / 2 := by
    have hmul := mul_lt_mul_of_neg_left hht_slope ht_neg
    rw [mul_inv_cancel_left₀ ht_neg.ne] at hmul
    linarith
  have hht0 : h t < 0 := by linarith
  have hgt_bound : g t ≤ -c * h t ^ 2 := (h1t.2 hht0).2
  have hgt_bound' : g t ≤ -(c / 4) * t ^ 2 := by
    have hsq : (t / 2) ^ 2 ≤ h t ^ 2 := by nlinarith
    nlinarith
  have hdg_s_ge : (c / 4) * (-t) ≤ deriv g s := by
    rw [hms, hg0, zero_sub, zero_sub]
    have hpos : 0 < -t := neg_pos.mpr ht_neg
    rw [le_div_iff₀ hpos]
    nlinarith
  have hs_neg : s < 0 := hs.2
  have hdg_s_gt : (c / 4) * (-s) < deriv g s := by
    have : -s < -t := neg_lt_neg hs.1
    nlinarith
  have hs_dist₁ : dist s 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_neg hs_neg]
    linarith [hs.1, ht_abs_δ₁, abs_of_neg ht_neg]
  have hs_small : |s⁻¹ * deriv g s| < c / 8 := hδ₁_prop hs_dist₁ hs_neg.ne
  have hs_ratio : s⁻¹ * deriv g s < -(c / 4) := by
    have := mul_lt_mul_of_neg_left hdg_s_gt (inv_lt_zero.mpr hs_neg)
    have heq : s⁻¹ * (c / 4 * -s) = -(c / 4) := by field_simp [hs_neg.ne]
    linarith
  have := (abs_lt.mp hs_small).1
  linarith

end Poincare4D.A9Y
