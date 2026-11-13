import HMNeatR21Global

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.HM
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

theorem curve_eventually_open {k : ℕ} (p : Placement) (w : MS k)
    (hw : w ∈ modelOpen p k) (c : ℝ → MS k) (hc : Continuous c) (hc1 : c 1 = w)
    (hr : ∀ᶠ t in 𝓝 (1:ℝ), c t ∈ modelRegion p k) :
    ∀ᶠ t in 𝓝 (1:ℝ), c t ∈ modelOpen p k := by
  have hx : IsOpen {v : MS k | ‖v.1‖ < 40} := isOpen_lt continuous_fst.norm continuous_const
  have hz : IsOpen {v : MS k | ‖v.2‖ < 40} := isOpen_lt continuous_snd.norm continuous_const
  have hb : IsOpen {v : MS k | ‖v.1‖ < 40 ∧ ‖v.2‖ < 40} := hx.inter hz
  have hh := hc.continuousAt.eventually (hb.mem_nhds (show c 1 ∈ {v : MS k | ‖v.1‖ < 40 ∧ ‖v.2‖ < 40} by simpa [hc1] using hw.2))
  filter_upwards [hh,hr] with t ht htr
  exact ⟨htr.1,ht⟩

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
  {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}

theorem oldDefining_curve_hasDeriv (M : HandleModelR21 X N S O) (i : Fin j)
    (w : MS (S i).k) (hw : w ∈ modelOpen (S i).placement (S i).k)
    (c : ℝ → MS (S i).k) (hc : ContDiff ℝ ∞ c) (hc1 : c 1 = w)
    (hr : ∀ᶠ t in 𝓝 (1:ℝ), c t ∈ modelRegion (S i).placement (S i).k) :
    HasDerivAt (oldDefining N ∘ M.chart i ∘ c)
      (deriv (oldDefining N ∘ M.chart i ∘ c) 1) 1 := by
  have hγ := r21_chart_curve_smooth M i w hw c hc hc1 hr
  exact (((oldDefining_smooth N).contMDiffAt.comp 1 hγ).contDiffAt.differentiableAt (by norm_num)).hasDerivAt

theorem patchedDefining_curve_hasDeriv (M : HandleModelR21 X N S O) (i : Fin j)
    (w : MS (S i).k) (hw : w ∈ modelOpen (S i).placement (S i).k)
    (c : ℝ → MS (S i).k) (hc : ContDiff ℝ ∞ c) (hc1 : c 1 = w)
    (hr : ∀ᶠ t in 𝓝 (1:ℝ), c t ∈ modelRegion (S i).placement (S i).k)
    (md : ℝ) (hm : HasDerivAt (mu1 ∘ c) md 1) :
    HasDerivAt (patchedDefining M ∘ M.chart i ∘ c)
      ((1-patchCutoff (patchRadius w))*deriv (oldDefining N ∘ M.chart i ∘ c) 1+
        patchCutoff (patchRadius w)*md+
        deriv (patchCutoff ∘ patchRadius ∘ c) 1*(mu1 w-oldDefining N (M.chart i w))) 1 := by
  have hg := oldDefining_curve_hasDeriv M i w hw c hc hc1 hr
  have hq : HasDerivAt (patchCutoff ∘ patchRadius ∘ c)
      (deriv (patchCutoff ∘ patchRadius ∘ c) 1) 1 :=
    ((patchCutoff_smooth.comp (patchRadius_smooth.comp hc)).differentiable (by norm_num) 1).hasDerivAt
  have hb := blend_hasDeriv hg hm hq
  have heq : (patchedDefining M ∘ M.chart i ∘ c) =ᶠ[𝓝 (1:ℝ)]
      (fun t => (1-(patchCutoff ∘ patchRadius ∘ c) t)*(oldDefining N ∘ M.chart i ∘ c) t+
        (patchCutoff ∘ patchRadius ∘ c) t*(mu1 ∘ c) t) := by
    filter_upwards [curve_eventually_open _ w hw c hc.continuous hc1 hr] with t ht
    exact patchedDefining_chart M i (c t) ht
  simpa only [Function.comp_apply,hc1] using hb.congr_of_eventuallyEq heq

theorem patchedDefining_curve_at_one (M : HandleModelR21 X N S O) (i : Fin j)
    (w : MS (S i).k) (hw : w ∈ modelOpen (S i).placement (S i).k)
    (c : ℝ → MS (S i).k) (hc : ContDiff ℝ ∞ c) (hc1 : c 1 = w)
    (hr : ∀ᶠ t in 𝓝 (1:ℝ), c t ∈ modelRegion (S i).placement (S i).k)
    (md : ℝ) (hm : HasDerivAt (mu1 ∘ c) md 1) (hq : patchCutoff (patchRadius w) = 1) :
    HasDerivAt (patchedDefining M ∘ M.chart i ∘ c) md 1 := by
  have hq1 : (patchCutoff ∘ patchRadius ∘ c) 1 = 1 := by simpa [Function.comp_apply,hc1] using hq
  have hmax : IsLocalMax (patchCutoff ∘ patchRadius ∘ c) 1 := by
    filter_upwards [] with t
    rw [hq1]
    exact (patchCutoff_bounds _).2
  simpa only [hq,sub_self,zero_mul,one_mul,zero_add,hmax.deriv_eq_zero,mul_zero,add_zero] using
    patchedDefining_curve_hasDeriv M i w hw c hc hc1 hr md hm

/-- The strict transition blend has a positive derivative along the x-radial curve. -/
theorem patchedDefining_transition_curve (M : HandleModelR21 X N S O) (i : Fin j)
    (w : MS (S i).k) (hw : w ∈ modelOpen (S i).placement (S i).k)
    (hz : patchedDefining M (M.chart i w) = 0)
    (hq : 0 < patchCutoff (patchRadius w) ∧ patchCutoff (patchRadius w) < 1) :
    ∃ d : ℝ, HasDerivAt (patchedDefining M ∘ M.chart i ∘ radialCurveX w) d 1 ∧ 0 < d := by
  have hs : 1000 < patchRadius w := by
    by_contra hn
    have he := patchCutoff_one (le_of_not_gt hn)
    linarith [hq.2]
  have he : mu1 w = mu0 w := mu1_eq_mu0_off_support w hs.le
  have hsign : 0 ≤ oldDefining N (M.chart i w) ↔ 0 ≤ mu1 w := by
    rw [oldDefining_nonneg_iff,he]
    exact M.normal i w (modelOpen_subset_region _ _ hw)
  have hzero := convex_blend_zero hq hsign (by rwa [← patchedDefining_chart M i w hw])
  have hmu0 : mu0 w = 0 := by rw [← he]; exact hzero.2
  have hA : 0 < ‖w.1‖^2 := by
    dsimp [mu0] at hmu0
    nlinarith [sq_nonneg ‖w.2‖]
  have hr := curve_eventually_region _ w hw (radialCurveX w) (radialCurveX_contDiff w).continuous
    (by simp [radialCurveX]) (radialCurveX_domain _ w hw.1)
  have hg := oldDefining_curve_hasDeriv M i w hw (radialCurveX w) (radialCurveX_contDiff w)
    (by simp [radialCurveX]) hr
  have hgnon : 0 ≤ deriv (oldDefining N ∘ M.chart i ∘ radialCurveX w) 1 := by
    apply right_deriv_nonneg hg
    · simpa [Function.comp_apply,radialCurveX] using hzero.1
    · filter_upwards [hr.filter_mono inf_le_left,self_mem_nhdsWithin] with t ht hgt
      apply (oldDefining_nonneg_iff N _).mpr
      apply (M.normal i (radialCurveX w t) ht).mpr
      change 0 ≤ ‖t • w.1‖^2-‖w.2‖^2-1
      rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      dsimp [mu0] at hmu0
      have ht1 : 1 < t := hgt
      have hp : 0 ≤ t^2-1 := by nlinarith
      nlinarith [mul_nonneg hp hA.le]
  have hmd : 0 < 2*‖w.1‖^2*(1+2*deriv beta (patchRadius w)) :=
    mul_pos (mul_pos (by norm_num) hA) (RevHHSlope.mu1_partials _).1
  let d := (1-patchCutoff (patchRadius w))*deriv (oldDefining N ∘ M.chart i ∘ radialCurveX w) 1+
    patchCutoff (patchRadius w)*(2*‖w.1‖^2*(1+2*deriv beta (patchRadius w)))
  refine ⟨d,?_,?_⟩
  · have h := patchedDefining_curve_hasDeriv M i w hw (radialCurveX w) (radialCurveX_contDiff w)
      (by simp [radialCurveX]) hr _ (mu1_curveX_hasDeriv w)
    simpa only [d,hzero.1,hzero.2,sub_self,mul_zero,add_zero,patchRadius] using h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr hq.2).le hgnon) (mul_pos hq.1 hmd)

end Poincare4D.H1.Handle.HM
