import ActualWhiteheadCoreRegionLift
import Mathlib.Topology.Algebra.Module.LocallyConvex

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Set Topology Real Metric unitInterval
open BingShrinking.Whitehead (spanEdge)
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)

private theorem continuous_detector (b : Bool) : Continuous (signedAngleDetector b) := by
  let r : SignedLiftComplement b → ↥((liftedSpan '' spanEdge)ᶜ) :=
    fun x => ⟨(mirrorLift b).symm x.val,fun h =>
      x.property ⟨_,h,(mirrorLift b).apply_symm_apply x.val⟩⟩
  have hr : Continuous r := ((mirrorLift b).symm.continuous.comp continuous_subtype_val).subtype_mk _
  have h : Continuous (AddCircle.homeomorphCircle'.symm ∘ normalizedLiftDetector ∘ r) :=
    AddCircle.homeomorphCircle'.symm.continuous.comp (normalizedLiftDetector.continuous.comp hr)
  cases b
  · exact h
  · exact h.neg

/-- The literal core cannot be carried by an embedded simply connected
region in the original parent solid torus. Otherwise the adjacent lift
would lie in a separated lifted copy and its exact detector would have
a single-valued real phase, contradicting its known signed winding. -/
theorem signedCore_not_in_simplyConnected_region {Z : Type*} [TopologicalSpace Z]
    [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z] (b : Bool)
    (j : C(Z,Parameters)) (hj : IsEmbedding j) :
    ¬ (∀ u : Real.Angle, signedTubeParam₀ b (zeroTubeParam u) ∈ range j) := by
  intro hcore
  obtain ⟨a,J,_,_,hJ⟩ := exists_liftedCoreRegion b j hj hcore
  let φ : C(Z,Real.Angle) := ⟨signedAngleDetector b ∘ J,(continuous_detector b).comp J.continuous⟩
  obtain ⟨w,hw⟩ := Quot.exists_rep (φ (a 0))
  have hphase : (w : Real.Angle) = φ (a 0) := hw
  obtain ⟨L,⟨_,hL⟩,_⟩ := whiteheadAngleCover.existsUnique_continuousMap_lifts φ (a 0) w hphase
  let f : C(I,ℝ) := L.comp (a.comp ⟨longitudeSource,continuous_longitudeSource⟩)
  have hl : ((↑) : ℝ → Real.Angle) ∘ f = signedAdjacentDetectorLoop b := by
    funext t
    have he : (f t : Real.Angle) = φ (a (longitudeSource t)) := congrFun hL (a (longitudeSource t))
    rw [Function.comp_apply,he]
    change signedAngleDetector b (J (a (longitudeSource t))) = signedAdjacentAngleValue b t
    apply congrArg (signedAngleDetector b)
    exact Subtype.ext (hJ (longitudeSource t))
  have hend : f 1 = f 0 := by
    change L (a (longitudeSource 1)) = L (a (longitudeSource 0))
    rw [longitudeSource_endpoints]
  have hw0 : ((AddCircle.windingNumber (FundamentalGroup.fromPath ⟦signedAdjacentDetectorLoop b⟧) : ℤ) : ℝ) = 0 := by
    calc
      _ = (f 1 - f 0) / (2 * π) := AddCircle.windingNumber_eq_div (signedAdjacentDetectorLoop b) f hl
      _ = 0 := by rw [hend,sub_self,zero_div]
  have hws := congrArg (fun k : ℤ => (k : ℝ)) (signedAdjacentDetector_winding b)
  have hcontra := hws.symm.trans hw0
  cases b <;> norm_num at hcontra

/-- In particular, the original signed prototype is geometrically
essential with respect to literal embedded closed three-balls. -/
theorem signedCore_not_in_embedded_closed_threeBall (b : Bool)
    (j : C(closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,Parameters)) (hj : IsEmbedding j) :
    ¬ (∀ u : Real.Angle, signedTubeParam₀ b (zeroTubeParam u) ∈ range j) := by
  let D := closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hD : Convex ℝ D := convex_closedBall _ _
  let : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  let : ContractibleSpace D := hD.contractibleSpace ⟨0,mem_closedBall_self (by norm_num)⟩
  exact signedCore_not_in_simplyConnected_region b j hj

end Poincare4D.ActualDesignDatum
