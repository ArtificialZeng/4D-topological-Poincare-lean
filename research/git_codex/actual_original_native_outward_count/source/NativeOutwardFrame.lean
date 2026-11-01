import NativeOutwardGeometry
import NativeOutwardAlgebra
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff Classical RealInnerProductSpace InnerProductSpace
namespace Poincare4D.ActualOriginalNativeOutwardCount
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open CanonicalSphereArcNormal ActualSphereCoorientationIndex ActualEndpointIntersectionCoefficients
open ActualWhitneyMeetingEndpointSignComparison ActualSphereHomologyOutwardComparison
open TransverseSphereIntersections
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- Same actual chart, at its own point: the genuine tangent-trivialization
map is the already-proved actual derivative chart equivalence. -/
theorem chart_trivialization_self (p : Sphere) :
    (trivializationAt V2 (TangentSpace 𝓘(ℝ,V2)) p).continuousLinearEquivAt ℝ p
      (by simpa only [TangentBundle.trivializationAt_baseSet] using mem_chart_source V2 p)=
      chartTangentEquiv 𝓘(ℝ,V2) p := by
  apply ContinuousLinearEquiv.ext
  funext v
  rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq]
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source V2 p)]
  change tangentCoordChange 𝓘(ℝ,V2) p p p v=chartTangentEquiv 𝓘(ℝ,V2) p v
  rw [tangentCoordChange_self (mem_extChartAt_source p),chartTangentEquiv_eq_model]
  rfl

/-- Actual positive radial-first volume supplies the prescribed outward orientation. -/
theorem metricNativeBasis_orientation (γ : ℝ → CellBoundary 3) (t : ℝ)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) ∞ γ)
    (hr : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) γ t)) :
    (metricNativeBasis γ t hγ hr).orientation=actualSphereOutwardOrientation (sourceSphere (γ t)) := by
  let b := metricNativeBasis γ t hγ hr
  let f := (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm.curryLeft
    (sourceSphere (γ t)).val).compLinearMap
      (mvfderiv 𝓘(ℝ,V2) (Subtype.val : Sphere→EuclideanSpace ℝ (Fin 3))
        (sourceSphere (γ t))).toLinearMap)
  have hp : 0<f b := metricNativeBasis_volume_positive γ t hγ hr
  symm
  change rayOfNeZero ℝ f _=rayOfNeZero ℝ b.det b.det_ne_zero
  apply (ray_eq_iff _ _).mpr
  rw [f.eq_smul_basis_det b]
  exact (sameRay_smul_left_iff_of_ne b.det_ne_zero (ne_of_gt hp)).mpr hp

/-- The entire actual metric-source/native-source derivative square. -/
theorem native_chart_columns_transport (γ : ℝ → CellBoundary 3) (t : ℝ) :
    (chartTangentEquiv 𝓘(ℝ,V2) (sourceSphere (γ t))).toContinuousLinearMap.comp
      ((mfderiv 𝓘(ℝ,V2) 𝓘(ℝ,V2) cellSphereDiffeomorph (γ t)).comp
        (sourcePair (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) γ t 1) (canonicalNativeNormal γ t)))=
      nativeChartColumns γ t := by
  apply ContinuousLinearMap.ext
  intro z
  have h := DFunLike.congr_fun (cell_source_chart_derivative (γ t))
    ((chartTangentEquiv 𝓘(ℝ,V2) (γ t))
      (sourcePair (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) γ t 1) (canonicalNativeNormal γ t) z))
  change (chartTangentEquiv 𝓘(ℝ,V2) (sourceSphere (γ t)))
    (mfderiv 𝓘(ℝ,V2) 𝓘(ℝ,V2) cellSphereDiffeomorph (γ t)
      ((chartTangentEquiv 𝓘(ℝ,V2) (γ t)).symm
        ((chartTangentEquiv 𝓘(ℝ,V2) (γ t))
          (sourcePair (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) γ t 1) (canonicalNativeNormal γ t) z))))=
    (chartTangentEquiv 𝓘(ℝ,V2) (γ t))
      (sourcePair (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) γ t 1) (canonicalNativeNormal γ t) z) at h
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  exact h

/-- Nonzero real chart determinant and its genuine outward sign. -/
theorem nativeOutwardFrameTarget_holds : nativeOutwardFrameTarget := by
  intro γ t hγ hr
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let C := chartTangentEquiv 𝓘(ℝ,V2) (sourceSphere (γ t))
  let b := (metricNativeBasis γ t hγ hr).map C.toLinearEquiv
  have hb : (b : Fin 2 → V2)=(nativeChartColumns γ t).toLinearMap ∘ e := by
    funext i
    change C (metricNativeBasis γ t hγ hr i)=_
    rw [metricNativeBasis_apply]
    have h := DFunLike.congr_fun (native_chart_columns_transport γ t) (e i)
    change C ((mfderiv 𝓘(ℝ,V2) 𝓘(ℝ,V2) cellSphereDiffeomorph (γ t))
      (sourcePair (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) γ t 1) (canonicalNativeNormal γ t) (e i)))=
        nativeChartColumns γ t (e i) at h
    rw [show e i=(EuclideanSpace.basisFun (Fin 2) ℝ) i from rfl,sourcePair_basis] at h
    exact h
  have hd : e.det b=LinearMap.det (nativeChartColumns γ t).toLinearMap := by
    rw [hb,e.det_comp,e.det_self,mul_one]
  have hn : LinearMap.det (nativeChartColumns γ t).toLinearMap≠0 :=
    hd ▸ (e.isUnit_det b).ne_zero
  refine ⟨hn,?_⟩
  have hbo : b.orientation=Orientation.map (Fin 2) C.toLinearEquiv
      (actualSphereOutwardOrientation (sourceSphere (γ t))) := by
    rw [show b=(metricNativeBasis γ t hγ hr).map C.toLinearEquiv from rfl,
      Basis.orientation_map,metricNativeBasis_orientation γ t hγ hr]
  have hpos : Orientation.map (Fin 2) C.toLinearEquiv
      (actualSphereOutwardOrientation (sourceSphere (γ t)))=e.orientation ↔
      0<LinearMap.det (nativeChartColumns γ t).toLinearMap := by
    rw [←hbo,eq_comm,e.orientation_eq_iff_det_pos,hd]
  unfold outwardChartSign
  rw [chart_trivialization_self]
  change (SignType.sign (LinearMap.det (nativeChartColumns γ t).toLinearMap) : ℤ)=
    if Orientation.map (Fin 2) C.toLinearEquiv
      (actualSphereOutwardOrientation (sourceSphere (γ t)))=e.orientation then 1 else -1
  rcases lt_or_gt_of_ne hn with hh|hh
  · rw [ite_eq_right (fun h=>(not_lt_of_ge hh.le) (hpos.mp h))]
    simp [sign_neg hh]
  · rw [ite_eq_left (hpos.mpr hh)]
    simp [sign_pos hh]

end Poincare4D.ActualOriginalNativeOutwardCount
