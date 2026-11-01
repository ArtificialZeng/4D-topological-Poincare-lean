import NativeOutwardTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff Classical RealInnerProductSpace InnerProductSpace
namespace Poincare4D.ActualOriginalNativeOutwardCount
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts NormalTubeParallelTransversality
open CanonicalSphereArcNormal ActualSphereCoorientationIndex ActualEndpointIntersectionCoefficients
open ActualWhitneyMeetingEndpointSignComparison ActualSphereHomologyOutwardComparison
open TransverseSphereIntersections
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- Genuine standard ambient volume on the radial-first actual cross frame. -/
theorem radial_cross_volume (x v : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm
      ![x,v,radialCross x v] = ‖radialCross x v‖^2 := by
  rw [Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 3) ℝ) rfl]
  change Matrix.det (Matrix.transpose ![WithLp.ofLp x,WithLp.ofLp v,WithLp.ofLp (radialCross x v)]) = _
  rw [Matrix.det_transpose,←triple_product_eq_det,
    ←triple_product_permutation (WithLp.ofLp (radialCross x v)) (WithLp.ofLp x) (WithLp.ofLp v)]
  change WithLp.ofLp (radialCross x v) ⬝ᵥ WithLp.ofLp (radialCross x v)=_
  rw [←real_inner_dot,real_inner_self_eq_norm_sq]

/-- Actual equal-set chart transport, derived from the full chart derivative square. -/
theorem sourceSphere_derivative_identity (u : CellBoundary 3) :
    mfderiv 𝓘(ℝ,V2) 𝓘(ℝ,V2) cellSphereDiffeomorph u=ContinuousLinearMap.id ℝ V2 := by
  have h := cell_source_chart_derivative u
  simp only [chartTangentEquiv_eq_model] at h
  exact h

/-- Full physical inclusion chain rule for the actual source diffeomorphism. -/
theorem sourceSphere_inclusion_derivative (u : CellBoundary 3) :
    (mfderiv 𝓘(ℝ,V2) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))
      (Subtype.val : Sphere→EuclideanSpace ℝ (Fin 3)) (sourceSphere u)).comp
        (mfderiv 𝓘(ℝ,V2) 𝓘(ℝ,V2) cellSphereDiffeomorph u)=
    mfderiv 𝓘(ℝ,V2) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))
      (Subtype.val : CellBoundary 3→EuclideanSpace ℝ (Fin 3)) u := by
  have hm : ContMDiff 𝓘(ℝ,V2) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
      (Subtype.val : Sphere→EuclideanSpace ℝ (Fin 3)) := contMDiff_coe_sphere
  have h := mfderiv_comp u (hm.mdifferentiableAt (by simp))
    (cellSphereDiffeomorph.contMDiff.mdifferentiableAt (by simp))
  have he : (Subtype.val : Sphere→EuclideanSpace ℝ (Fin 3)) ∘ cellSphereDiffeomorph=
      (Subtype.val : CellBoundary 3→EuclideanSpace ℝ (Fin 3)) := funext sourceSphere_val
  rw [he] at h
  exact h.symm

def metricNativePair (γ : ℝ → CellBoundary 3) (t : ℝ) :
    Fin 2 → TangentSpace 𝓘(ℝ,V2) (sourceSphere (γ t)) :=
  fun i=>mfderiv 𝓘(ℝ,V2) 𝓘(ℝ,V2) cellSphereDiffeomorph (γ t)
    (![mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) γ t 1,canonicalNativeNormal γ t] i)

theorem metricNativePair_eq (γ : ℝ → CellBoundary 3) (t : ℝ) :
    metricNativePair γ t=![mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) γ t 1,canonicalNativeNormal γ t] := by
  ext i
  rw [metricNativePair,sourceSphere_derivative_identity]
  rfl

/-- Real native pair transported by the actual equal-set source derivative. -/
def metricNativeBasis (γ : ℝ → CellBoundary 3) (t : ℝ)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) ∞ γ)
    (hr : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) γ t)) :
    Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ,V2) (sourceSphere (γ t))) :=
  basisOfLinearIndependentOfCardEqFinrank (b:=metricNativePair γ t)
    (by rw [metricNativePair_eq]; exact canonicalNativeNormal_independent γ hγ hr)
    (by change Fintype.card (Fin 2)=Module.finrank ℝ V2; simp [V2])

theorem metricNativeBasis_apply (γ : ℝ → CellBoundary 3) (t : ℝ)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) ∞ γ)
    (hr : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) γ t)) (i : Fin 2) :
    metricNativeBasis γ t hγ hr i=metricNativePair γ t i := by
  simp only [metricNativeBasis,coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Positive actual volume, not a chosen sign or successful orientation input. -/
theorem metricNativeBasis_volume_positive (γ : ℝ → CellBoundary 3) (t : ℝ)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) ∞ γ)
    (hr : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) γ t)) :
    0 < (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm.curryLeft
      (sourceSphere (γ t)).val).compLinearMap
        (mvfderiv 𝓘(ℝ,V2)
          (Subtype.val : Sphere→EuclideanSpace ℝ (Fin 3)) (sourceSphere (γ t))).toLinearMap)
        (metricNativeBasis γ t hγ hr) := by
  let p := γ t
  have hi (i : Fin 2) :
      mvfderiv 𝓘(ℝ,V2)
        (Subtype.val : Sphere→EuclideanSpace ℝ (Fin 3)) (sourceSphere (γ t))
          (metricNativeBasis γ t hγ hr i)=
        ![ambientVelocity γ t,radialCross p.val (ambientVelocity γ t)] i := by
    rw [metricNativeBasis_apply]
    change ((mfderiv 𝓘(ℝ,V2) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))
      (Subtype.val : Sphere→EuclideanSpace ℝ (Fin 3)) (sourceSphere (γ t))).comp
      (mfderiv 𝓘(ℝ,V2) 𝓘(ℝ,V2) cellSphereDiffeomorph (γ t)))
        (![mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V2) γ t 1,canonicalNativeNormal γ t] i)=_
    rw [sourceSphere_inclusion_derivative]
    fin_cases i
    · exact ambient_velocity_chain γ hγ t
    · exact canonicalNativeNormal_inclusion γ hγ t
  rw [AlternatingMap.compLinearMap_apply,AlternatingMap.curryLeft_apply_apply]
  have hc : Matrix.vecCons (sourceSphere (γ t)).val
      (fun i=> (mvfderiv 𝓘(ℝ,V2) (Subtype.val : Sphere→EuclideanSpace ℝ (Fin 3))
        (sourceSphere (γ t))).toLinearMap (metricNativeBasis γ t hγ hr i))=
      ![p.val,ambientVelocity γ t,radialCross p.val (ambientVelocity γ t)] := by
    funext j
    fin_cases j
    · exact sourceSphere_val (γ t)
    · exact hi 0
    · exact hi 1
  rw [hc]
  rw [radial_cross_volume,radialCross_norm_sq,p.property,ambient_velocity_orthogonal γ hγ t]
  have hv := norm_pos_iff.mpr (ambientVelocity_ne_zero γ hγ t hr)
  nlinarith

end Poincare4D.ActualOriginalNativeOutwardCount
