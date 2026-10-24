import ProtectedGermTarget

noncomputable section
set_option autoImplicit false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalC3ProtectedGerm
open ActualThirdCoreTrack ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)

/-- The existing actual radial rank and angular-normal kernel give rank on an
entire parameter region, rather than only at the retained point. -/
theorem markedTrack_fderiv_injective (negative : Bool) (x : ℝ × ℝ) (hx : -1<x.1) :
    Injective (fderiv ℝ (markedTrack negative) x) := by
  rw [markedTrack_derivative]
  have hn : Injective (normalColumns (crossingAngles negative).1 (crossingAngles negative).2) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    exact (angular_normal_kernel (crossingAngles negative).1 (crossingAngles negative).2 0 v
      (by simpa only [map_zero,zero_add] using hv)).2
  have ht : Injective (trackDerivative x) := by
    rw [← (trackRadii_hasFDerivAt x).fderiv]
    exact (trackRadii_rank x hx).1
  exact hn.comp ht

/-- Derivative of the genuine smooth local inverse is injective, since the
forward derivative is a left inverse. No rank assumption is introduced. -/
theorem inverse_fderiv_injective
    (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (hs : ContDiffOn ℝ ∞ e.symm e.target)
    {z : ℂ} (hz : z∈e.target) : Injective (fderiv ℝ e.symm z) := by
  have hd : DifferentiableAt ℝ e (e.symm z) :=
    (he.contDiffAt (e.open_source.mem_nhds (e.map_target hz))).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ e.symm z :=
    (hs.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hlocal : e ∘ e.symm =ᶠ[𝓝 z] id := by
    filter_upwards [e.open_target.mem_nhds hz] with a ha
    exact e.right_inv ha
  have hD : (fderiv ℝ e (e.symm z)).comp (fderiv ℝ e.symm z)=ContinuousLinearMap.id ℝ ℂ := by
    rw [← fderiv_comp z hd hd',hlocal.fderiv_eq,fderiv_id]
  intro a b hab
  have h := congrArg (fderiv ℝ e (e.symm z)) hab
  have ha := congrArg (fun L : ℂ→L[ℝ]ℂ => L a) hD
  have hb := congrArg (fun L : ℂ→L[ℝ]ℂ => L b) hD
  exact ha.symm.trans (h.trans hb)

/-- The exact native formula through the actual smooth inverse is smooth and
immersed at every point of its open domain. -/
theorem inverse_native_formula_regular
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (negative : Bool)
    (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (hs : ContDiffOn ℝ ∞ e.symm e.target)
    (z : ℂ) (hz : z∈e.target) (ht : -1<(e.symm z).1)
    (hc : markedTrack negative (e.symm z)∈c.source) :
    ContMDiffAt IPlane JFour ∞ (fun a => c (markedTrack negative (e.symm a))) z ∧
      Injective (mfderiv IPlane JFour (fun a => c (markedTrack negative (e.symm a))) z) := by
  have hsm := hs.contDiffAt (e.open_target.mem_nhds hz)
  have hm : ContDiffAt ℝ ∞ (markedTrack negative) (e.symm z) := (markedTrack_smooth negative).contDiffAt
  have hm' : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) ICoord ∞ (markedTrack negative) (e.symm z) := hm.contMDiffAt
  have hs' : ContMDiffAt IPlane 𝓘(ℝ,ℝ × ℝ) ∞ e.symm z := hsm.contMDiffAt
  have hc' := c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hc)
  refine ⟨hc'.comp z (hm'.comp z hs'),?_⟩
  have hdc := hc'.mdifferentiableAt (by simp)
  have hdm := hm'.mdifferentiableAt (by simp)
  have hds := hs'.mdifferentiableAt (by simp)
  change Injective (mfderiv IPlane JFour (c ∘ (markedTrack negative ∘ e.symm)) z)
  rw [mfderiv_comp z hdc (hdm.comp z hds),mfderiv_comp z hdm hds,
    mfderiv_eq_fderiv,mfderiv_eq_fderiv]
  exact (chart_derivative_injective c hc).comp
    ((markedTrack_fderiv_injective negative (e.symm z) ht).comp
      (inverse_fderiv_injective e he hs hz))

end Poincare4D.ActualOriginalC3ProtectedGerm
