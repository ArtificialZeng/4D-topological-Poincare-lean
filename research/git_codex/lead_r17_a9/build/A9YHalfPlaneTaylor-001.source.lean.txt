import A9YSeamRead
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set Metric Topology Filter
open scoped ContDiff

namespace Poincare4D.A9Y
open GlobalSelfPlumbing (Plane)

private theorem clm_eval_hasDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → E →L[ℝ] F) (p v : E) (t : ℝ)
    (hg : DifferentiableAt ℝ g (p + t • v)) :
    HasDerivAt (fun s : ℝ => g (p + s • v) v) ((fderiv ℝ g (p + t • v) v) v) t := by
  have hline : HasDerivAt (fun s : ℝ => p + s • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v |>.const_add p
  have h1 : HasDerivAt (fun s : ℝ => g (p + s • v)) (fderiv ℝ g (p + t • v) v) t :=
    hg.hasFDerivAt.comp_hasDerivAt t hline
  exact (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp_hasDerivAt t h1

private theorem fderiv_eventually_zero_of_open {f : Plane → ℝ} {p₀ : Plane}
    (hf : ContDiffAt ℝ ∞ f p₀)
    (hacc : ∃ seq : ℕ → Plane, Tendsto seq atTop (𝓝 p₀) ∧ ∀ n, f =ᶠ[𝓝 (seq n)] 0) :
    f p₀ = 0 ∧ fderiv ℝ f p₀ = 0 ∧ fderiv ℝ (fderiv ℝ f) p₀ = 0 := by
  obtain ⟨seq, hseq, hzero⟩ := hacc
  have hf2 : ContDiffAt ℝ 2 f p₀ := hf.of_le (by simp)
  have hdf1 : ContDiffAt ℝ 1 (fderiv ℝ f) p₀ :=
    hf2.fderiv_right (m := 1) (by norm_num)
  have hddf0 : ContinuousAt (fderiv ℝ (fderiv ℝ f)) p₀ :=
    (hdf1.fderiv_right (m := 0) (by norm_num)).continuousAt
  have h0 : f p₀ = 0 := by
    have h1 : Tendsto (fun n => f (seq n)) atTop (𝓝 (f p₀)) :=
      hf2.continuousAt.tendsto.comp hseq
    have h2 : (fun n => f (seq n)) = fun _ => (0 : ℝ) :=
      funext fun n => (hzero n).self_of_nhds
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have h1 : fderiv ℝ f p₀ = 0 := by
    have ht : Tendsto (fun n => fderiv ℝ f (seq n)) atTop (𝓝 (fderiv ℝ f p₀)) :=
      hdf1.continuousAt.tendsto.comp hseq
    have hz : (fun n => fderiv ℝ f (seq n)) = fun _ => 0 :=
      funext fun n => by rw [(hzero n).fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    rw [hz] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have h2 : fderiv ℝ (fderiv ℝ f) p₀ = 0 := by
    have ht : Tendsto (fun n => fderiv ℝ (fderiv ℝ f) (seq n)) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ f) p₀)) :=
      hddf0.tendsto.comp hseq
    have hz : (fun n => fderiv ℝ (fderiv ℝ f) (seq n)) = fun _ => 0 := by
      funext n
      have hfd : fderiv ℝ f =ᶠ[𝓝 (seq n)] 0 := by
        filter_upwards [(hzero n).eventuallyEq_nhds] with y hy
        rw [hy.fderiv_eq]
        exact fderiv_const_apply (0 : ℝ)
      rw [hfd.fderiv_eq]
      exact fderiv_const_apply (0 : Plane →L[ℝ] ℝ)
    rw [hz] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  exact ⟨h0, h1, h2⟩

private theorem quadratic_little_o_of_vanishing_jets {f : Plane → ℝ} {p₀ : Plane}
    (hf : ContDiffAt ℝ ∞ f p₀)
    (h0 : f p₀ = 0) (h1 : fderiv ℝ f p₀ = 0) (h2 : fderiv ℝ (fderiv ℝ f) p₀ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 p₀, |f x| ≤ ε * ‖x - p₀‖ ^ 2 := by
  have hf2 : ∀ᶠ y in 𝓝 p₀, ContDiffAt ℝ 2 f y :=
    (hf.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have hddf_cont : ContinuousAt (fderiv ℝ (fderiv ℝ f)) p₀ :=
    (((hf.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuousAt
  have hddf_small : ∀ᶠ y in 𝓝 p₀,
      |(fderiv ℝ (fderiv ℝ f) y 1) 1| < ε / 4 ∧
      |(fderiv ℝ (fderiv ℝ f) y 1) Complex.I| < ε / 4 ∧
      |(fderiv ℝ (fderiv ℝ f) y Complex.I) 1| < ε / 4 ∧
      |(fderiv ℝ (fderiv ℝ f) y Complex.I) Complex.I| < ε / 4 := by
    have hcomp (u w : Plane) : ∀ᶠ y in 𝓝 p₀, |(fderiv ℝ (fderiv ℝ f) y u) w| < ε / 4 := by
      have hc : ContinuousAt (fun y => (fderiv ℝ (fderiv ℝ f) y u) w) p₀ :=
        ((ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
          (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] ℝ) u).continuous).continuousAt.comp hddf_cont
      have h0' : |(fderiv ℝ (fderiv ℝ f) p₀ u) w| < ε / 4 := by
        rw [h2]; simp; linarith
      exact hc.abs.eventually (Iio_mem_nhds h0')
    exact (hcomp 1 1).and ((hcomp 1 Complex.I).and ((hcomp Complex.I 1).and (hcomp Complex.I Complex.I)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hf2.and hddf_small)
  filter_upwards [Metric.ball_mem_nhds p₀ hr] with x hx
  by_cases hxp : x = p₀
  · subst hxp; simp [h0]
  set v := x - p₀
  have hv_mem : ∀ t ∈ Icc (0 : ℝ) 1, p₀ + t • v ∈ ball p₀ r := by
    intro t ht
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    have hx' : ‖v‖ < r := by simpa [v, mem_ball, dist_eq_norm] using hx
    nlinarith [ht.2, norm_nonneg v]
  let φ : ℝ → ℝ := fun t => f (p₀ + t • v)
  let ψ : ℝ → ℝ := fun t => fderiv ℝ f (p₀ + t • v) v
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (ψ t) t := by
    intro t ht
    have hfd := ((hball _ (hv_mem t ht)).1.differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => p₀ + s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v |>.const_add p₀
    exact hfd.comp_hasDerivAt t hline
  have hψ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ ((fderiv ℝ (fderiv ℝ f) (p₀ + t • v) v) v) t := by
    intro t ht
    have hdiff : DifferentiableAt ℝ (fderiv ℝ f) (p₀ + t • v) :=
      ((hball _ (hv_mem t ht)).1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    exact clm_eval_hasDerivAt (fderiv ℝ f) p₀ v t hdiff
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope φ ψ zero_lt_one
    (fun t ht => (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht => hφ t (Ioo_subset_Icc_self ht))
  have hφ1 : φ 1 = ψ c₁ := by
    have hφ0 : φ 0 = 0 := by simp [φ, h0]
    rw [hφ0, sub_zero, sub_zero, div_one] at hslope₁
    exact hslope₁.symm
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope ψ
    (fun t => (fderiv ℝ (fderiv ℝ f) (p₀ + t • v) v) v) hc₁.1
    (fun t ht => (hψ t ⟨ht.1, ht.2.trans hc₁.2.le⟩).continuousAt.continuousWithinAt)
    (fun t ht => hψ t ⟨ht.1.le, ht.2.le.trans hc₁.2.le⟩)
  have hψ0 : ψ 0 = 0 := by simp [ψ, h1]
  rw [hψ0, sub_zero, sub_zero, eq_div_iff hc₁.1.ne'] at hslope₂
  have hfx : f x = c₁ * ((fderiv ℝ (fderiv ℝ f) (p₀ + c₂ • v) v) v) := by
    have h1' : φ 1 = f x := by simp [φ, v]
    linarith
  obtain ⟨hb11, hb12, hb21, hb22⟩ := (hball _ (hv_mem c₂ ⟨hc₂.1.le, hc₂.2.le.trans hc₁.2.le⟩)).2
  set B := fderiv ℝ (fderiv ℝ f) (p₀ + c₂ • v)
  have hv_decomp : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  have hB_exp : (B v) v =
      v.re * (v.re * (B 1) 1 + v.im * (B 1) Complex.I) +
      v.im * (v.re * (B Complex.I) 1 + v.im * (B Complex.I) Complex.I) := by
    conv_lhs => rw [hv_decomp]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; ring
  have hre_le : |v.re| ≤ ‖v‖ := Complex.abs_re_le_norm v
  have him_le : |v.im| ≤ ‖v‖ := Complex.abs_im_le_norm v
  have hbound : |(B v) v| ≤ ε * ‖v‖ ^ 2 := by
    rw [hB_exp]
    have h1' := abs_add_le (v.re * (v.re * (B 1) 1 + v.im * (B 1) Complex.I))
      (v.im * (v.re * (B Complex.I) 1 + v.im * (B Complex.I) Complex.I))
    have h2' := abs_add_le (v.re * (B 1) 1) (v.im * (B 1) Complex.I)
    have h3' := abs_add_le (v.re * (B Complex.I) 1) (v.im * (B Complex.I) Complex.I)
    simp only [abs_mul] at h1' h2' h3'
    have hnn := norm_nonneg v
    have ha1 : |v.re| * |(B 1) 1| ≤ ‖v‖ * (ε / 4) := mul_le_mul hre_le hb11.le (abs_nonneg _) hnn
    have ha2 : |v.im| * |(B 1) Complex.I| ≤ ‖v‖ * (ε / 4) := mul_le_mul him_le hb12.le (abs_nonneg _) hnn
    have ha3 : |v.re| * |(B Complex.I) 1| ≤ ‖v‖ * (ε / 4) := mul_le_mul hre_le hb21.le (abs_nonneg _) hnn
    have ha4 : |v.im| * |(B Complex.I) Complex.I| ≤ ‖v‖ * (ε / 4) := mul_le_mul him_le hb22.le (abs_nonneg _) hnn
    have hsum1 : |v.re * (B 1) 1 + v.im * (B 1) Complex.I| ≤ ‖v‖ * (ε / 2) := by linarith
    have hsum2 : |v.re * (B Complex.I) 1 + v.im * (B Complex.I) Complex.I| ≤ ‖v‖ * (ε / 2) := by linarith
    have hm1 : |v.re| * |v.re * (B 1) 1 + v.im * (B 1) Complex.I| ≤ ‖v‖ * (‖v‖ * (ε / 2)) :=
      mul_le_mul hre_le hsum1 (abs_nonneg _) hnn
    have hm2 : |v.im| * |v.re * (B Complex.I) 1 + v.im * (B Complex.I) Complex.I| ≤ ‖v‖ * (‖v‖ * (ε / 2)) :=
      mul_le_mul him_le hsum2 (abs_nonneg _) hnn
    nlinarith
  rw [hfx, abs_mul, abs_of_pos hc₁.1]
  nlinarith [hc₁.2, abs_nonneg ((B v) v)]

/-- Pure `C²` half-plane obstruction along a single approaching sequence: if a smooth immersion
`N : Plane → FourSpace` satisfies `N.2 = 0` on the open half-plane `{0 < (N x).1.im}` accumulating
at `p₀`, then all first and second derivatives of `N.2` vanish at `p₀` and `N.1` is locally
bi-Lipschitz, forbidding any approaching sequence with `(N x_n).2.re ≥ c * ‖(N x_n).1 - (N p₀).1‖²`. -/
theorem c2_halfplane_ray_obstruction (N : Plane → FourSpace) (p₀ : Plane)
    (hN : ContDiffAt ℝ ∞ N p₀) (hiN : Function.Injective (fderiv ℝ N p₀))
    (hpos_acc : ∃ seq : ℕ → Plane, Tendsto seq atTop (𝓝 p₀) ∧ ∀ n, 0 < (N (seq n)).1.im)
    (hflat : ∀ᶠ x in 𝓝 p₀, 0 < (N x).1.im → (N x).2 = 0)
    (hray : ∃ (c : ℝ) (seq : ℕ → Plane), 0 < c ∧ Tendsto seq atTop (𝓝 p₀) ∧
      ∀ n, seq n ≠ p₀ ∧ c * ‖(N (seq n)).1 - (N p₀).1‖ ^ 2 ≤ (N (seq n)).2.re) :
    False := by
  let N1 : Plane → ℂ := fun x => (N x).1
  let N2 : Plane → ℂ := fun x => (N x).2
  let f : Plane → ℝ := fun x => (N x).2.re
  let f2 : Plane → ℝ := fun x => (N x).2.im
  have hN1 : ContDiffAt ℝ ∞ N1 p₀ := (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.contDiffAt.comp p₀ hN
  have hN2 : ContDiffAt ℝ ∞ N2 p₀ := (ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff.contDiffAt.comp p₀ hN
  have hf : ContDiffAt ℝ ∞ f p₀ := Complex.reCLM.contDiff.contDiffAt.comp p₀ hN2
  have hf2 : ContDiffAt ℝ ∞ f2 p₀ := Complex.imCLM.contDiff.contDiffAt.comp p₀ hN2
  have hN_cont : ∀ᶠ x in 𝓝 p₀, ContinuousAt N x :=
    ((hN.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun _ h => h.continuousAt
  obtain ⟨U, hU_sub, hU_open, hp₀U⟩ := _root_.eventually_nhds_iff.mp (hN_cont.and hflat)
  obtain ⟨pos_seq, hpos_lim, hpos_val⟩ := hpos_acc
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hpos_lim (hU_open.mem_nhds hp₀U))
  let pseq : ℕ → Plane := fun n => pos_seq (n + N₀)
  have hpseq_lim : Tendsto pseq atTop (𝓝 p₀) := hpos_lim.comp (tendsto_add_atTop_nat N₀)
  have hzero_N2 : ∀ n, N2 =ᶠ[𝓝 (pseq n)] 0 := by
    intro n
    have hmem : pseq n ∈ U := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    have hcont_im : ContinuousAt (fun x => (N x).1.im) (pseq n) :=
      (Complex.imCLM.continuous.comp (ContinuousLinearMap.fst ℝ ℂ ℂ).continuous).continuousAt.comp
        (hU_sub (pseq n) hmem).1
    have hpos_nhd : ∀ᶠ x in 𝓝 (pseq n), 0 < (N x).1.im :=
      hcont_im.eventually (Ioi_mem_nhds (hpos_val (n + N₀)))
    filter_upwards [hU_open.mem_nhds hmem, hpos_nhd] with x hxU hxim
    exact (hU_sub x hxU).2 hxim
  have hzero_re : ∀ n, f =ᶠ[𝓝 (pseq n)] 0 := fun n =>
    (hzero_N2 n).mono fun x hx => by change (N2 x).re = 0; rw [hx]; rfl
  have hzero_im : ∀ n, f2 =ᶠ[𝓝 (pseq n)] 0 := fun n =>
    (hzero_N2 n).mono fun x hx => by change (N2 x).im = 0; rw [hx]; rfl
  obtain ⟨hf0, hf1, hf2_d⟩ := fderiv_eventually_zero_of_open hf ⟨pseq, hpseq_lim, hzero_re⟩
  obtain ⟨_, hfi1, _⟩ := fderiv_eventually_zero_of_open hf2 ⟨pseq, hpseq_lim, hzero_im⟩
  have hN2_deriv : fderiv ℝ N2 p₀ = 0 := by
    ext v
    apply Complex.ext
    · have hre : Complex.reCLM (fderiv ℝ N2 p₀ v) = fderiv ℝ f p₀ v := by
        have hc := (Complex.reCLM.hasFDerivAt.comp p₀
          (hN2.differentiableAt (by simp)).hasFDerivAt).fderiv
        exact (congrFun (congrArg DFunLike.coe hc) v).symm
      simpa [hf1] using hre
    · have him : Complex.imCLM (fderiv ℝ N2 p₀ v) = fderiv ℝ f2 p₀ v := by
        have hc := (Complex.imCLM.hasFDerivAt.comp p₀
          (hN2.differentiableAt (by simp)).hasFDerivAt).fderiv
        exact (congrFun (congrArg DFunLike.coe hc) v).symm
      simpa [hfi1] using him
  set L : Plane →L[ℝ] ℂ := fderiv ℝ N1 p₀
  have hL_inj : Function.Injective L := by
    intro u v huv
    apply hiN
    apply Prod.ext
    · have hc := ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp p₀
        (hN.differentiableAt (by simp)).hasFDerivAt).fderiv
      have hu : (fderiv ℝ N p₀ u).1 = L u := (congrFun (congrArg DFunLike.coe hc) u).symm
      have hv : (fderiv ℝ N p₀ v).1 = L v := (congrFun (congrArg DFunLike.coe hc) v).symm
      rw [hu, hv, huv]
    · have hc := ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp p₀
        (hN.differentiableAt (by simp)).hasFDerivAt).fderiv
      have hu : (fderiv ℝ N p₀ u).2 = fderiv ℝ N2 p₀ u := (congrFun (congrArg DFunLike.coe hc) u).symm
      have hv : (fderiv ℝ N p₀ v).2 = fderiv ℝ N2 p₀ v := (congrFun (congrArg DFunLike.coe hc) v).symm
      rw [hu, hv, hN2_deriv]; simp
  let e : Plane ≃ₗ[ℝ] ℂ := LinearEquiv.ofBijective L.toLinearMap
    ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
  let Linv : ℂ →L[ℝ] Plane := e.symm.toLinearMap.toContinuousLinearMap
  have hLinv_left : ∀ v : Plane, Linv (L v) = v := fun v => e.symm_apply_apply v
  set M : ℝ := max ‖Linv‖ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set κ : ℝ := (2 * M)⁻¹
  have hκ : 0 < κ := inv_pos.mpr (by positivity)
  have hL_lo : ∀ v : Plane, 2 * κ * ‖v‖ ≤ ‖L v‖ := by
    intro v
    have h1 : ‖v‖ ≤ M * ‖L v‖ := by
      calc ‖v‖ = ‖Linv (L v)‖ := by rw [hLinv_left]
        _ ≤ ‖Linv‖ * ‖L v‖ := ContinuousLinearMap.le_opNorm Linv (L v)
        _ ≤ M * ‖L v‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have h2 : 2 * κ * M = 1 := by dsimp [κ]; field_simp [hM.ne']
    nlinarith [norm_nonneg (L v)]
  have hN1_lo : ∀ᶠ x in 𝓝 p₀, κ * ‖x - p₀‖ ≤ ‖N1 x - N1 p₀‖ := by
    have hlo := (hN1.differentiableAt (by simp)).hasFDerivAt.isLittleO.bound hκ
    filter_upwards [hlo] with x hx
    have htri : ‖L (x - p₀)‖ ≤ ‖N1 x - N1 p₀‖ + ‖N1 x - N1 p₀ - L (x - p₀)‖ :=
      norm_le_norm_add_norm_sub (N1 x - N1 p₀) (L (x - p₀))
    linarith [hL_lo (x - p₀)]
  obtain ⟨c, rseq, hc, hrseq_lim, hrseq⟩ := hray
  have hε : 0 < c * κ ^ 2 / 2 := by positivity
  have hlittle := quadratic_little_o_of_vanishing_jets hf hf0 hf1 hf2_d hε
  obtain ⟨n, hn1, hn2⟩ := (hrseq_lim.eventually (hN1_lo.and hlittle)).exists
  obtain ⟨hne, hge⟩ := hrseq n
  have hpos_norm : 0 < ‖rseq n - p₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hsq : (κ * ‖rseq n - p₀‖) ^ 2 ≤ ‖N1 (rseq n) - N1 p₀‖ ^ 2 := by
    have h0 : 0 ≤ κ * ‖rseq n - p₀‖ := mul_nonneg hκ.le (norm_nonneg _)
    nlinarith [hn1, norm_nonneg (N1 (rseq n) - N1 p₀)]
  have hle : f (rseq n) ≤ (c * κ ^ 2 / 2) * ‖rseq n - p₀‖ ^ 2 :=
    (le_abs_self _).trans hn2
  have hge' : c * (κ * ‖rseq n - p₀‖) ^ 2 ≤ f (rseq n) :=
    (mul_le_mul_of_nonneg_left hsq hc.le).trans hge
  nlinarith

end Poincare4D.A9Y
