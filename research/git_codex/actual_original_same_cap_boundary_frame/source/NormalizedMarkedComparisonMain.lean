import MarkedComparisonNormalCore
import MarkedComparisonQuotientCore
import MarkedComparisonInverseContinuity
import GFrameBoundaryObstructionMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalSameCapBoundaryFrame
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame ActualNormalTransition
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualMarkedComparisonPhysicalRoom ActualGFrameBoundaryObstruction
open ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming

/-- The actual normalized G to marked frame comparison; every successful
room, inverse, quotient reading and extension criterion is supplied internally. -/
theorem normalizedMarkedComparisonTarget_holds : normalizedMarkedComparisonTarget := by
  intro X _ _ _ _ cap hd P G hfree c β M hsource
  obtain ⟨E,hE,horizontal⟩ := nativeFreeBoundaryJetTarget_holds X cap P G hfree
  obtain ⟨R⟩ := markedComparisonRoomTarget_holds X cap P G c β M hsource
  let C : Circle → ℂ ≃L[ℝ] ℂ :=
    markedNormalTransition (cap := cap) (c := c) (β := β) (M := M) (E := E) (horizontal := horizontal)
  have hC : Continuous (fun u => (C u).toContinuousLinearMap) :=
    markedNormalTransition_continuous cap P G c β M hsource R E hE horizontal
  have hInv : Continuous (fun u => (C u).symm.toContinuousLinearMap) :=
    continuous_inverse_operators C hC
  have hOp : ∀ (u : Circle) (w : ℂ), C u w =
      (fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) ((u:ℂ),0) (0,w)).2 :=
    markedNormalTransition_actual cap P G c β M hsource R E hE horizontal
  have diagram : ∀ (u : Circle) (q : DiskNormalQuotient cap (u:ℂ)),
      trueNormalQuotientEquiv (V := EuclideanSpace ℝ (Fin 4))
        (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour cap (u:ℂ))
        (show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from M.split u) (M.horizontal u) q =
      C u (trueNormalQuotientEquiv (V := EuclideanSpace ℝ (Fin 4))
        (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour cap (u:ℂ))
        (show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from E u) (horizontal u) q) := by
    intro u q
    exact trueNormalQuotientEquiv_change (V := EuclideanSpace ℝ (Fin 4))
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour cap (u:ℂ))
      (show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from E u)
      (show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from M.split u)
      (horizontal u) (M.horizontal u) q
  have hn : ∀ u : Circle, (C u).symm 1≠0 := by
    intro u hz
    apply (one_ne_zero : (1:ℂ)≠0)
    have hh := congrArg (C u) hz
    simpa only [(C u).apply_symm_apply,map_zero] using hh
  let reading : C(Circle,Punctured) :=
    ⟨fun u => ⟨(C u).symm 1,hn u⟩,
      (hInv.clm_apply continuous_const).subtype_mk _⟩
  have hsigma : ∀ u : Circle,
      trueNormalQuotientEquiv (V := EuclideanSpace ℝ (Fin 4))
        (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour cap (u:ℂ))
        (show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from E u)
        (horizontal u) (M.sigma.value u)=(reading u).val := by
    intro u
    have heq := (diagram u (M.sigma.value u)).symm.trans (markedSigma_coordinate_one cap c β M u)
    have hh := congrArg (C u).symm heq
    simpa only [reading,ContinuousMap.coe_mk,(C u).symm_apply_apply] using hh
  obtain ⟨D⟩ := integerLoopTarget_holds reading
  have hcriterion := actualGFrameBoundaryObstructionTarget_holds X cap hd P G hfree E hE horizontal
    M.sigma reading (fun u => (hsigma u).symm)
  exact ⟨{
    freeSplit := E
    free_actual := hE
    free_horizontal := horizontal
    room := R.room
    room_open := R.room_open
    collarRadius := R.collarRadius
    collarRadius_pos := R.collarRadius_pos
    whole_circle_room := R.whole_circle_room
    source_valid := R.source_valid
    chart_valid := R.chart_valid
    room_smooth := R.room_smooth
    transition := C
    continuous_transition := hC
    continuous_inverse := hInv
    actual_operator := hOp
    quotient_diagram := diagram
    reading := reading
    reading_value := fun _ => rfl
    sigma_free_value := hsigma
    integer := D
    extension_iff := hcriterion.trans D.null_iff
  }⟩

end Poincare4D.ActualOriginalSameCapBoundaryFrame
#print axioms Poincare4D.ActualOriginalSameCapBoundaryFrame.normalizedMarkedComparisonTarget_holds
