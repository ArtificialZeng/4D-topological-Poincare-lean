import MarkedComparisonDerivativeBridge

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalSameCapBoundaryFrame
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualNormalTransition
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualMarkedComparisonPhysicalRoom
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable (cap : ℂ → X) (P : IsolatedDoublePointPacket cap disk)
  (G : CompatiblePlumbingData cap disk P)
  (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ)
  (M : MarkedBoundaryFrame cap c β)
  (hsource : ∀ u : Circle, ((u:ℂ),β)∈c.source)
  (R : MarkedComparisonRoom cap P G c)
  (E : ∀ u : Circle, (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (cap (u:ℂ)))
  (hE : ∀ u : Circle, (E u).toContinuousLinearMap =
    mfderiv (IPlane.prod IPlane) JFour G.H ((u:ℂ),0))
  (horizontal : ∀ (u : Circle) (z : ℂ), E u (z,0)=mfderiv IPlane JFour cap (u:ℂ) z)

include hsource R hE in
/-- Native chain rule for the actual composite, in the fixed real source models. -/
theorem markedComparison_fderiv (u : Circle) :
    fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) ((u:ℂ),0) =
      (M.split u).symm.toContinuousLinearMap.comp (E u).toContinuousLinearMap := by
  have hR : ((u:ℂ),0)∈R.room := R.whole_circle_room u (mem_ball_self R.collarRadius_pos)
  have hp := R.source_valid hR
  have hG := G.smooth.contMDiffAt ((G.open_Omega.prod isOpen_ball).mem_nhds hp)
  have hc := c.symm.mdifferentiableAt (by simp) (R.chart_valid _ hR)
  have hChain := mfderiv_comp ((u:ℂ),0) hc (hG.mdifferentiableAt (by simp))
  have hb : G.H ((u:ℂ),0)=cap (u:ℂ) := G.zero _ hp.1
  have hBase : (show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from
      mfderiv (IPlane.prod IPlane) ICoord (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) ((u:ℂ),0)) =
      (show EuclideanSpace ℝ (Fin 4) →L[ℝ] (ℂ × ℂ) from
        mfderiv JFour ICoord c.symm.toPartialEquiv (G.H ((u:ℂ),0))).comp
      (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv (IPlane.prod IPlane) JFour G.H ((u:ℂ),0)) := hChain
  rw [product_mfderiv_eq_fderiv] at hBase
  have hChart : (show EuclideanSpace ℝ (Fin 4) →L[ℝ] (ℂ × ℂ) from
      mfderiv JFour ICoord c.symm.toPartialEquiv (G.H ((u:ℂ),0))) = (M.split u).symm.toContinuousLinearMap := by
    exact (congrArg (fun x : X => (show EuclideanSpace ℝ (Fin 4) →L[ℝ] (ℂ × ℂ) from
      mfderiv JFour ICoord c.symm.toPartialEquiv x)) hb).trans
      (markedSplitInverse_actual cap c β M hsource u).symm
  exact hBase.trans (congrArg₂ ContinuousLinearMap.comp hChart (hE u).symm)

/-- The real invertible normal block uses the SAME tangent quotient. -/
def markedNormalTransition (u : Circle) : ℂ ≃L[ℝ] ℂ :=
  normalChangeEquiv (V := EuclideanSpace ℝ (Fin 4))
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour cap (u:ℂ))
    (show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from E u)
    (show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from M.split u)
    (horizontal u) (M.horizontal u)

include hsource R hE in
theorem markedNormalTransition_actual (u : Circle) (w : ℂ) :
    markedNormalTransition (cap := cap) (c := c) (β := β) (M := M) (E := E) (horizontal := horizontal) u w =
      (fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) ((u:ℂ),0) (0,w)).2 := by
  rw [markedComparison_fderiv cap P G c β M hsource R E hE]
  rfl

include hsource R hE in
/-- Ordinary operator-norm continuity follows on the actual open physical room. -/
theorem markedNormalTransition_continuous :
    Continuous (fun u => (markedNormalTransition (cap := cap) (c := c) (β := β) (M := M) (E := E) (horizontal := horizontal) u).toContinuousLinearMap) := by
  have hd := R.room_smooth.continuousOn_fderiv_of_isOpen R.room_open (by simp)
  have hD := hd.comp_continuous (continuous_subtype_val.prodMk continuous_const)
    (fun u : Circle => R.whole_circle_room u (mem_ball_self R.collarRadius_pos))
  apply continuous_clm_apply.mpr
  intro w
  exact ((hD.clm_apply continuous_const).snd).congr
    (fun u => (markedNormalTransition_actual cap P G c β M hsource R E hE horizontal u w).symm)

end Poincare4D.ActualOriginalSameCapBoundaryFrame
#print axioms Poincare4D.ActualOriginalSameCapBoundaryFrame.markedNormalTransition_continuous
