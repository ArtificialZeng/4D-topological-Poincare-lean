import H1HandleTargetR21
import HMNeatTransfer

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.HM
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

theorem not_critical_of_curve
    {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace Q] [ChartedSpace H Q]
    {f : Q → ℝ} {c : ℝ → Q} {d : ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ) f (c 1))
    (hc : MDifferentiableAt 𝓘(ℝ) I c 1)
    (hd : HasDerivAt (f ∘ c) d 1) (hne : d ≠ 0) :
    ¬ Morse.IsCriticalPointAt I f (c 1) := by
  intro hcrit
  change mfderiv I 𝓘(ℝ) f (c 1) = 0 at hcrit
  have hz : mfderiv 𝓘(ℝ) 𝓘(ℝ) (f ∘ c) 1 = 0 := by
    rw [mfderiv_comp 1 hf hc, hcrit]
    simp
  rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at hz
  have hv := congrArg (fun l => NormedSpace.fromTangentSpace (f (c 1))
    (l ((NormedSpace.fromTangentSpace (1:ℝ)).symm 1))) hz
  apply hne
  simpa using hv

theorem radialCurveX_contDiff {k : ℕ} (w : MS k) : ContDiff ℝ ∞ (radialCurveX w) :=
  (contDiff_id.smul contDiff_const).prodMk contDiff_const

theorem radialCurveZ_contDiff {k : ℕ} (w : MS k) : ContDiff ℝ ∞ (radialCurveZ w) :=
  contDiff_const.prodMk (contDiff_id.smul contDiff_const)

theorem radialCurveX_domain {k : ℕ} (p : Placement) (w : MS k)
    (hw : w ∈ modelDomain p k) (t : ℝ) (ht : 0 ≤ t) :
    radialCurveX w t ∈ modelDomain p k := by
  cases p with
  | interior => trivial
  | half s => exact hw
  | mixed s =>
    change 0 ≤ fc (t • w.1)
    rw [fc_smul]
    exact mul_nonneg ht hw

theorem radialCurveZ_domain {k : ℕ} (p : Placement) (w : MS k)
    (hw : w ∈ modelDomain p k) (t : ℝ) (ht : 0 ≤ t) :
    radialCurveZ w t ∈ modelDomain p k := by
  cases p with
  | interior => trivial
  | mixed s => exact hw
  | half s =>
    change 0 ≤ fc (t • w.2)
    rw [fc_smul]
    exact mul_nonneg ht hw

theorem curve_eventually_region {k : ℕ} (p : Placement) (w : MS k)
    (hw : w ∈ modelOpen p k) (c : ℝ → MS k) (hc : Continuous c) (hc1 : c 1 = w)
    (hd : ∀ t, 0 ≤ t → c t ∈ modelDomain p k) :
    ∀ᶠ t in 𝓝 (1:ℝ), c t ∈ modelRegion p k := by
  have hx : ∀ᶠ t in 𝓝 (1:ℝ), ‖(c t).1‖ < 40 := by
    have hxc : Continuous (fun t => ‖(c t).1‖) := continuous_norm.comp (continuous_fst.comp hc)
    exact hxc.continuousAt.eventually (Iio_mem_nhds (show ‖(c 1).1‖ < 40 by simpa [hc1] using hw.2.1))
  have hz : ∀ᶠ t in 𝓝 (1:ℝ), ‖(c t).2‖ < 40 := by
    have hzc : Continuous (fun t => ‖(c t).2‖) := continuous_norm.comp (continuous_snd.comp hc)
    exact hzc.continuousAt.eventually (Iio_mem_nhds (show ‖(c 1).2‖ < 40 by simpa [hc1] using hw.2.2))
  filter_upwards [Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num), hx, hz] with t ht hx hz
  exact ⟨hd t ht.le, hx.le, hz.le⟩

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
  {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}

theorem r21_hasSmoothModelInverse (M : HandleModelR21 X N S O) :
    HasSmoothModelInverse M.toHandleModel := by
  intro i
  exact ⟨M.inv i, M.inv_smooth i, M.left_inv i⟩

theorem r21_local_defining (M : HandleModelR21 X N S O) (i : Fin j) :
    ContMDiffOn nativeModel 𝓘(ℝ) ∞ (mu1 ∘ M.inv i)
        (M.chart i '' modelOpen (S i).placement (S i).k) ∧
      ∀ y ∈ M.chart i '' modelOpen (S i).placement (S i).k,
        (y ∈ M.tail ↔ 0 ≤ (mu1 ∘ M.inv i) y) := by
  refine ⟨mu1_contDiff.contMDiff.comp_contMDiffOn (M.inv_smooth i), ?_⟩
  rintro y ⟨w,hw,rfl⟩
  have hr := modelOpen_subset_region _ _ hw
  simpa [Function.comp_apply, M.left_inv i w hr, HandleModelR21.tail] using
    model_tail_chart_iff M.toHandleModel i w hr

theorem r21_chart_curve_smooth (M : HandleModelR21 X N S O) (i : Fin j)
    (w : MS (S i).k) (hw : w ∈ modelOpen (S i).placement (S i).k)
    (c : ℝ → MS (S i).k) (hc : ContDiff ℝ ∞ c) (hc1 : c 1 = w)
    (hr : ∀ᶠ t in 𝓝 (1:ℝ), c t ∈ modelRegion (S i).placement (S i).k) :
    ContMDiffAt 𝓘(ℝ) nativeModel ∞ (M.chart i ∘ c) 1 := by
  have hchart := M.smooth i w (modelOpen_subset_region _ _ hw)
  have hcomp := hchart.comp_of_eq hc.contMDiff.contMDiffAt.contMDiffWithinAt
    (mapsTo_preimage c (modelRegion (S i).placement (S i).k)) hc1
  exact hcomp.contMDiffAt hr

theorem r21_not_critical_of_model_curve (M : HandleModelR21 X N S O) (i : Fin j)
    (w : MS (S i).k) (hw : w ∈ modelOpen (S i).placement (S i).k)
    (c : ℝ → MS (S i).k) (hc : ContDiff ℝ ∞ c) (hc1 : c 1 = w)
    (hr : ∀ᶠ t in 𝓝 (1:ℝ), c t ∈ modelRegion (S i).placement (S i).k)
    (d : ℝ) (hd : HasDerivAt (mu1 ∘ c) d 1) (hne : d ≠ 0) :
    ¬ Morse.IsCriticalPointAt nativeModel (mu1 ∘ M.inv i) (M.chart i w) := by
  have hγ := r21_chart_curve_smooth M i w hw c hc hc1 hr
  have hf := (r21_local_defining M i).1.contMDiffAt
    ((M.isOpen_image i).mem_nhds ⟨w,hw,rfl⟩)
  have heq : ((mu1 ∘ M.inv i) ∘ (M.chart i ∘ c)) =ᶠ[𝓝 (1:ℝ)] (mu1 ∘ c) := by
    filter_upwards [hr] with t ht
    simp [Function.comp_apply, M.left_inv i (c t) ht]
  have hD := hd.congr_of_eventuallyEq heq
  have hfγ : MDifferentiableAt nativeModel 𝓘(ℝ) (mu1 ∘ M.inv i) ((M.chart i ∘ c) 1) := by
    simpa [Function.comp_apply, hc1] using hf.mdifferentiableAt (by norm_num)
  have h := not_critical_of_curve nativeModel hfγ
    (hγ.mdifferentiableAt (by norm_num)) hD hne
  simpa [Function.comp_apply, hc1] using h

/-- Ambient regularity of the transported defining function at every model zero in the open chart. -/
theorem r21_local_regular (M : HandleModelR21 X N S O) (i : Fin j)
    (w : MS (S i).k) (hw : w ∈ modelOpen (S i).placement (S i).k) (hz : mu1 w = 0) :
    ¬ Morse.IsCriticalPointAt nativeModel (mu1 ∘ M.inv i) (M.chart i w) := by
  rcases mu1_zero_radial_regular w hz with hx | hz'
  · apply r21_not_critical_of_model_curve M i w hw (radialCurveX w)
      (radialCurveX_contDiff w) (by simp [radialCurveX])
      (curve_eventually_region _ w hw _ (radialCurveX_contDiff w).continuous
        (by simp [radialCurveX]) (radialCurveX_domain _ w hw.1)) _
      (mu1_curveX_hasDeriv w)
    rwa [mu1_fderiv_x] at hx
  · apply r21_not_critical_of_model_curve M i w hw (radialCurveZ w)
      (radialCurveZ_contDiff w) (by simp [radialCurveZ])
      (curve_eventually_region _ w hw _ (radialCurveZ_contDiff w).continuous
        (by simp [radialCurveZ]) (radialCurveZ_domain _ w hw.1)) _
      (mu1_curveZ_hasDeriv w)
    rwa [mu1_fderiv_z] at hz'

end Poincare4D.H1.Handle.HM
