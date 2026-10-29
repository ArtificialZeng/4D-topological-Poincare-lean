import NativeFreeBoundaryJetTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSameCapBoundaryFrame
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualNormalTransition ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

#check nativeFreeBoundaryJetTarget

/-- Exact real G-normal → marked-normal comparison and independently marked
sigma, with true open physical room and genuine actual-coordinate obstruction.
No determinant sign, complex linearity, or zero obstruction is assumed. -/
structure NormalizedMarkedComparison (cap : ℂ → X)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ)
    (M : MarkedBoundaryFrame cap c β) where
  freeSplit : ∀ u : Circle, (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (cap (u:ℂ))
  free_actual : ∀ u : Circle, (freeSplit u).toContinuousLinearMap =
    mfderiv (IPlane.prod IPlane) JFour G.H ((u:ℂ),0)
  free_horizontal : ∀ (u : Circle) (z : ℂ),
    freeSplit u (z,0)=mfderiv IPlane JFour cap (u:ℂ) z
  room : Set (ℂ × ℂ)
  room_open : IsOpen room
  collarRadius : ℝ
  collarRadius_pos : 0<collarRadius
  whole_circle_room : ∀ u : Circle, ball ((u:ℂ),0) collarRadius ⊆ room
  source_valid : room ⊆ G.Omega ×ˢ ball (0:ℂ) G.rho
  chart_valid : ∀ p∈room, G.H p∈c.target
  room_smooth : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) room
  transition : Circle → ℂ ≃L[ℝ] ℂ
  continuous_transition : Continuous (fun u => (transition u).toContinuousLinearMap)
  continuous_inverse : Continuous (fun u => (transition u).symm.toContinuousLinearMap)
  actual_operator : ∀ (u : Circle) (w : ℂ), transition u w =
    (fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) ((u:ℂ),0) (0,w)).2
  quotient_diagram : ∀ (u : Circle) (q : DiskNormalQuotient cap (u:ℂ)),
    trueNormalQuotientEquiv (V := EuclideanSpace ℝ (Fin 4))
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour cap (u:ℂ))
      (show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from M.split u) (M.horizontal u) q =
      transition u (trueNormalQuotientEquiv (V := EuclideanSpace ℝ (Fin 4))
        (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour cap (u:ℂ))
        (show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from freeSplit u) (free_horizontal u) q)
  reading : C(Circle,Punctured)
  reading_value : ∀ u : Circle, (reading u).val=(transition u).symm 1
  sigma_free_value : ∀ u : Circle,
    trueNormalQuotientEquiv (V := EuclideanSpace ℝ (Fin 4))
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour cap (u:ℂ))
      (show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from freeSplit u) (free_horizontal u) (M.sigma.value u) = (reading u).val
  integer : IntegerLoopData reading
  extension_iff : HasNonzeroExtension M.sigma ↔ integer.value=0

#check NormalizedMarkedComparison

/-- Full structural contract. The original-only consumer must supply hfree
from BOTH normalized endpoint identities, and M/source from the retained cap.
This raw has NO producer yet merely because the marked-section stage compiled. -/
def normalizedMarkedComparisonTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ cap)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (_hfree : G.jets.free.H=G.H)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ)
    (M : MarkedBoundaryFrame cap c β)
    (_hsource : ∀ u : Circle, ((u:ℂ),β)∈c.source),
    Nonempty (NormalizedMarkedComparison cap P G c β M)

end Poincare4D.ActualOriginalSameCapBoundaryFrame
#print axioms Poincare4D.ActualOriginalSameCapBoundaryFrame.nativeFreeBoundaryJetTarget
#print axioms Poincare4D.ActualOriginalSameCapBoundaryFrame.normalizedMarkedComparisonTarget
