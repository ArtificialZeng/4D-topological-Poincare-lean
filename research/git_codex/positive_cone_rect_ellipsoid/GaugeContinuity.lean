import GaugeCompactBounds

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped NNReal
namespace Poincare4D.PositiveConeGauge
variable {m : ℕ}

theorem continuous_dilate : Continuous (fun z : ℝ × Cone m => dilate z.1 z.2) := by
  apply Continuous.prodMk
  · exact continuous_fst.smul continuous_snd.fst
  · apply NNReal.isClosedEmbedding_coe.isEmbedding.continuous_iff.mpr
    change Continuous (fun z : ℝ × Cone m => z.1^2*(z.2.2:ℝ))
    exact continuous_fst.pow 2 |>.mul (NNReal.continuous_coe.comp continuous_snd.snd)

theorem continuousAt_alpha (r₀ h r₁ : ℝ) (w : Cone m) (hw : w≠0) :
    ContinuousAt (alpha r₀ h r₁) w := by
  have hroot : Real.sqrt (energy w)≠0 := (Real.sqrt_pos.2 (energy_pos w hw)).ne'
  have hc : ContinuousAt (fun z : Cone m => r₁*gauge r₀ h z/Real.sqrt (energy z)) w :=
    ((continuous_gauge r₀ h).continuousAt.const_mul r₁).div
      (Real.continuous_sqrt.comp continuous_energy).continuousAt hroot
  apply hc.congr_of_eventuallyEq
  have hne : ∀ᶠ z : Cone m in 𝓝 w, z≠0 :=
    isClosed_singleton.isOpen_compl.mem_nhds hw
  filter_upwards [hne] with z hz
  exact ite_eq_right hz

theorem continuousAt_dilate_zero_of_bound (s : unitInterval)
    (F : unitInterval × Cone m → ℝ) (K : ℝ) (hK : 0≤K)
    (hF : ∀ z, |F z|≤K) :
    ContinuousAt (fun z : unitInterval × Cone m => dilate (F z) z.2) (s,0) := by
  have hv : Tendsto (fun z : unitInterval × Cone m => (dilate (F z) z.2).1)
      (𝓝 (s,0)) (𝓝 (0 : EuclideanSpace ℝ (Fin m))) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) ?_
      (show Tendsto (fun z : unitInterval × Cone m => K*‖z.2.1‖) (𝓝 (s,0)) (𝓝 0) by
        have hc : Continuous (fun z : unitInterval × Cone m => K*‖z.2.1‖) :=
          continuous_snd.fst.norm.const_mul K
        convert hc.continuousAt.tendsto (x:=(s,(0 : Cone m))) using 1
        congr 1
        change 0=K*‖(0 : EuclideanSpace ℝ (Fin m))‖
        simp)
    intro z
    change ‖F z • z.2.1‖≤K*‖z.2.1‖
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hF z) (norm_nonneg _)
  have ht : Tendsto (fun z : unitInterval × Cone m => (dilate (F z) z.2).2)
      (𝓝 (s,0)) (𝓝 (0 : ℝ≥0)) := by
    apply NNReal.tendsto_coe.mp
    change Tendsto (fun z : unitInterval × Cone m => (F z)^2*(z.2.2:ℝ))
      (𝓝 (s,0)) (𝓝 0)
    apply squeeze_zero (fun z => mul_nonneg (sq_nonneg _) (by positivity)) ?_
      (show Tendsto (fun z : unitInterval × Cone m => K^2*(z.2.2:ℝ)) (𝓝 (s,0)) (𝓝 0) by
        have hc : Continuous (fun z : unitInterval × Cone m => K^2*(z.2.2:ℝ)) :=
          (NNReal.continuous_coe.comp continuous_snd.snd).const_mul (K^2)
        convert hc.continuousAt.tendsto (x:=(s,(0 : Cone m))) using 1
        congr 1
        change 0=K^2*(0:ℝ)
        ring)
    intro z
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hsq : |F z|^2≤K^2 := (sq_le_sq₀ (abs_nonneg _) hK).2 (hF z)
    simpa only [sq_abs] using hsq
  have hh := hv.prodMk_nhds ht
  change Tendsto (fun z : unitInterval × Cone m => dilate (F z) z.2)
    (𝓝 (s,(0:Cone m))) (𝓝 (dilate (F (s,0)) (0:Cone m)))
  rw [dilate_zero]
  exact hh

theorem continuousAt_factor (r₀ h r₁ : ℝ) (z : unitInterval × Cone m) (hz : z.2≠0) :
    ContinuousAt (fun z : unitInterval × Cone m => factor r₀ h r₁ z.1 z.2) z := by
  have hs : Continuous (fun z : unitInterval × Cone m => (z.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hα := (continuousAt_alpha r₀ h r₁ z.2 hz).comp continuous_snd.continuousAt
  exact (continuousAt_const.sub hs.continuousAt).add (hs.continuousAt.mul hα)

theorem continuous_forward (r₀ h r₁ : ℝ) (hr₀ : 0<r₀) (hh : 0<h) (hr₁ : 0<r₁) :
    Continuous (fun z : unitInterval × Cone m => forward r₀ h r₁ z.1 z.2) := by
  obtain ⟨c,C,hc,hC,hB⟩ := exists_factor_bounds (m:=m) r₀ h r₁ hr₀ hh hr₁
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z.2=0
  · rcases z with ⟨s,w⟩
    change w=0 at hz
    subst w
    apply continuousAt_dilate_zero_of_bound s _ C hC.le
    intro z
    rw [abs_of_pos (factor_pos r₀ h r₁ hr₀ hh hr₁ z.1 z.2)]
    exact (hB z.1 z.2).2
  · exact continuous_dilate.continuousAt.comp
      ((continuousAt_factor r₀ h r₁ z hz).prodMk continuous_snd.continuousAt)

theorem continuous_backward (r₀ h r₁ : ℝ) (hr₀ : 0<r₀) (hh : 0<h) (hr₁ : 0<r₁) :
    Continuous (fun z : unitInterval × Cone m => backward r₀ h r₁ z.1 z.2) := by
  obtain ⟨c,C,hc,hC,hB⟩ := exists_factor_bounds (m:=m) r₀ h r₁ hr₀ hh hr₁
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z.2=0
  · rcases z with ⟨s,w⟩
    change w=0 at hz
    subst w
    apply continuousAt_dilate_zero_of_bound s _ c⁻¹ (inv_pos.2 hc).le
    intro z
    have hpos := factor_pos r₀ h r₁ hr₀ hh hr₁ z.1 z.2
    rw [abs_of_pos (inv_pos.2 hpos)]
    simpa only [one_div] using one_div_le_one_div_of_le hc ((hB z.1 z.2).1)
  · exact continuous_dilate.continuousAt.comp
      (((continuousAt_factor r₀ h r₁ z hz).inv₀
        (factor_pos r₀ h r₁ hr₀ hh hr₁ z.1 z.2).ne').prodMk continuous_snd.continuousAt)

end Poincare4D.PositiveConeGauge
