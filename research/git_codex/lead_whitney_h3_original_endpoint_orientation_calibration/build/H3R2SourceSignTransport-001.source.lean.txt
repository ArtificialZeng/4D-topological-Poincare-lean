import H3R2GaugeTransport
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (IPlane)
open Poincare4D.ActualFixedSheetTransverseStep (SphereModel)
open Poincare4D.Section10Skeleton (Sphere2)
open Poincare4D.H3.OriginalCorner (LocalAdmission EuclideanChange realDet)
open Poincare4D.H3.OriginalSheetPair (NativeChart)
open Poincare4D.Thm51Rows34.R2 (OrientedCharts)

namespace Poincare4D.H3.OriginalNativeLens

abbrev SphereSourceChart := PartialDiffeomorph SphereModel IPlane Sphere2 ℂ ∞

def sourceR2Pullback (O : OrientedCharts ℂ Sphere2) {x : Sphere2}
    (A : LocalAdmission SphereModel (O.chart x) x) : R2OrientationPullback SphereModel O id x where
  chart := A.restriction
  center := A.restriction_source.symm ▸ A.mem
  mapped := by
    intro y hy
    exact A.sub (A.restriction_source ▸ hy)
  read := fun _ _ => rfl

def sourceTransitionSign (χ : NativeChart) (c : SphereSourceChart) (x : Sphere2) : ℤ :=
  endpointRealSign (realDet (fderiv ℝ (χ.e.symm.trans c) (χ.e x)))

private theorem transition_source_mem (a b : SphereSourceChart) {x : Sphere2}
    (ha : x ∈ a.source) (hb : x ∈ b.source) : a x ∈ (a.symm.trans b).source := by
  refine ⟨a.map_source ha,?_⟩
  change a.symm (a x) ∈ b.source
  exact (a.left_inv ha).symm ▸ hb

/-- The fixed native puncture gives one reference coordinate along the
whole original arc. The relative sign on each admitted chart is locally
constant because its true coordinate derivative is invertible. -/
theorem source_transition_sign_eventually_eq (χ : NativeChart) (c : SphereSourceChart)
    {x : Sphere2} (hχ : x ∈ χ.e.source) (hc : x ∈ c.source) :
    ∀ᶠ y in 𝓝 x, y ∈ c.source ∧ sourceTransitionSign χ c y = sourceTransitionSign χ c x := by
  let T := χ.e.symm.trans c
  let z := χ.e x
  let F := fun y : Sphere2 => realDet (fderiv ℝ T (χ.e y))
  have hT : z ∈ T.source := transition_source_mem χ.e c hχ hc
  have hDiff := (T.contMDiffOn.contMDiffAt (T.open_source.mem_nhds hT)).contDiffAt
  have hχ' : ContinuousAt χ.e x := χ.e.contMDiffOn.continuousOn.continuousAt (χ.e.open_source.mem_nhds hχ)
  have hCont : ContinuousAt F x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp (hDiff.continuousAt_fderiv (by simp) |>.comp hχ')
  have hD : (fderiv ℝ T z).IsInvertible := by
    have h := (T.isLocalDiffeomorphAt IPlane IPlane ∞ hT).isInvertible_mfderiv (by simp)
    rwa [mfderiv_eq_fderiv] at h
  have hNZ : F x ≠ 0 := by
    obtain ⟨D,h⟩ := hD
    change LinearMap.det (fderiv ℝ T z).toLinearMap ≠ 0
    rw [←h]
    exact D.toLinearEquiv.isUnit_det'.ne_zero
  rcases hNZ.lt_or_gt with hneg | hpos
  · filter_upwards [c.open_source.mem_nhds hc,
      hCont.eventually_mem (isOpen_Iio.mem_nhds hneg)] with y hy hY
    change F y < 0 at hY
    refine ⟨hy,?_⟩
    change endpointRealSign (F y) = endpointRealSign (F x)
    simp [endpointRealSign,sign_neg hY,sign_neg hneg]
  · filter_upwards [c.open_source.mem_nhds hc,
      hCont.eventually_mem (isOpen_Ioi.mem_nhds hpos)] with y hy hY
    change 0 < F y at hY
    refine ⟨hy,?_⟩
    change endpointRealSign (F y) = endpointRealSign (F x)
    simp [endpointRealSign,sign_pos hY,sign_pos hpos]

/-- Exact chain rule for changing two admitted source charts at the same
physical point of the retained source arc. -/
theorem source_transition_sign_product (χ : NativeChart) (c d : SphereSourceChart)
    {x : Sphere2} (hχ : x ∈ χ.e.source) (hc : x ∈ c.source) (hd : x ∈ d.source) :
    sourceTransitionSign χ d x =
      endpointRealSign (realDet (fderiv ℝ (c.symm.trans d) (c x))) *
        sourceTransitionSign χ c x := by
  let F := χ.e.symm.trans c
  let G := c.symm.trans d
  let K := χ.e.symm.trans d
  let z := χ.e x
  have hF : z ∈ F.source := transition_source_mem χ.e c hχ hc
  have hG : c x ∈ G.source := transition_source_mem c d hc hd
  have hValue : F z = c x := congrArg (fun p : Sphere2 => c p) (χ.e.left_inv hχ)
  have h₁ := (F.contMDiffOn.contMDiffAt (F.open_source.mem_nhds hF)).contDiffAt.differentiableAt (by simp)
  have h₂ := (G.contMDiffOn.contMDiffAt (G.open_source.mem_nhds hG)).contDiffAt.differentiableAt (by simp)
  have hAt : DifferentiableAt ℝ G (F z) := hValue.symm ▸ h₂
  have hGerm : (K : ℂ → ℂ) =ᶠ[𝓝 z] G ∘ F := by
    have hC : ContinuousAt χ.e.symm z :=
      χ.e.symm.contMDiffOn.continuousOn.continuousAt
        (χ.e.open_target.mem_nhds (χ.e.map_source hχ))
    have hx : χ.e.symm z ∈ c.source := (χ.e.left_inv hχ).symm ▸ hc
    filter_upwards [hC.eventually_mem (c.open_source.mem_nhds hx)] with y hy
    change d (χ.e.symm y) = d (c.symm (c (χ.e.symm y)))
    exact congrArg (fun p : Sphere2 => d p) (c.left_inv hy).symm
  have hChain := fderiv_comp z hAt h₁
  rw [hValue] at hChain
  have hD := hGerm.fderiv_eq.trans hChain
  change endpointRealSign (realDet (fderiv ℝ K z)) = _
  rw [hD]
  change endpointRealSign (LinearMap.det ((fderiv ℝ G (c x)).toLinearMap.comp
    (fderiv ℝ F z).toLinearMap)) = _
  rw [LinearMap.det_comp,endpoint_real_sign_mul]
  rfl

theorem source_r2_pullback_sign_agree
    (χ : NativeChart) {O : OrientedCharts ℂ Sphere2} {p q x : Sphere2}
    (C : R2OrientationPullback SphereModel O id p)
    (D : R2OrientationPullback SphereModel O id q)
    (hχ : x ∈ χ.e.source) (hc : x ∈ C.chart.source) (hd : x ∈ D.chart.source) :
    sourceTransitionSign χ C.chart x = sourceTransitionSign χ D.chart x := by
  have hPos := original_r2_pullback_positive_transition C D x hc hd
  have h := source_transition_sign_product χ C.chart D.chart hχ hc hd
  have hS : endpointRealSign (realDet (fderiv ℝ (C.chart.symm.trans D.chart) (C.chart x))) = 1 := by
    unfold endpointRealSign
    rw [sign_pos hPos]
    rfl
  rw [hS,one_mul] at h
  exact h.symm

/-- Transport compares any admitted choices at the exact two endpoints,
using a genuine R2 overlap at every local step. -/
theorem original_source_r2_sign_transport (χ : NativeChart) (O : OrientedCharts ℂ Sphere2)
    {I : Type*} [TopologicalSpace I] [PreconnectedSpace I]
    (γ : I → Sphere2) (hγ : Continuous γ) (hχ : ∀ u, γ u ∈ χ.e.source)
    (A : ∀ u, R2OrientationPullback SphereModel O id (γ u))
    (s t : I)
    (Cs : R2OrientationPullback SphereModel O id (γ s))
    (Ct : R2OrientationPullback SphereModel O id (γ t)) :
    sourceTransitionSign χ Cs.chart (γ s) = sourceTransitionSign χ Ct.chart (γ t) := by
  let g := fun u => sourceTransitionSign χ (A u).chart (γ u)
  have hLoc : IsLocallyConstant g := IsLocallyConstant.iff_eventually_eq g |>.mpr (by
    intro u
    have hh := source_transition_sign_eventually_eq χ (A u).chart (hχ u) (A u).center
    filter_upwards [(hγ.continuousAt (x := u)).eventually hh] with v hv
    exact (source_r2_pullback_sign_agree χ (A v) (A u) (hχ v) (A v).center hv.1).trans hv.2)
  exact (source_r2_pullback_sign_agree χ Cs (A s) (hχ s) Cs.center (A s).center).trans
    ((hLoc.apply_eq_of_preconnectedSpace s t).trans
      (source_r2_pullback_sign_agree χ (A t) Ct (hχ t) (A t).center Ct.center))

end Poincare4D.H3.OriginalNativeLens
