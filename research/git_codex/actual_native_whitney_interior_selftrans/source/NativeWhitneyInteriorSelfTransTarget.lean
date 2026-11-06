import NativeWhitneyNullCircleImmersionTarget
import SourceCoordinates
import FiniteSelfTransversalityFinal

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualNativeWhitneyInteriorSelfTrans
open ManifoldRelativeImmersion (IPlane JFour)
open WholeWhitneyCollar (Plane lens planeModel)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualImmersionSelfPairs

/-- Relative self-transversality of the same actual interior Whitney immersion. -/
def nativeWhitneyInteriorSelfTransTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : Plane → X) (W : Set Plane),
    ContMDiff planeModel JFour ∞ d →
    (∀ z, JFour.IsInteriorPoint (d z)) →
    (∀ z ∈ lens, Injective (mfderiv planeModel JFour d z)) →
    IsOpen W → frontier lens ⊆ W → IsEmbedding (fun z : W => d z.val) →
    let S : Set ℂ := planeCoordinates ⁻¹' lens
    ∃ (K : Set Plane) (β : ℂ → X),
      IsCompact K ∧ frontier lens ⊆ interior K ∧ K ⊆ W ∧
      IsClosedEmbedding (fun z : K => β (planeCoordinates.symm z.val)) ∧
      ContMDiff IPlane JFour ∞ β ∧ (∀ z, JFour.IsInteriorPoint (β z)) ∧
      (∀ z ∈ S, Injective (mfderiv IPlane JFour β z)) ∧
      NativeSelfTransverse β S ∧ (selfPairs β S).Finite ∧
      ActualPairInvolution β S ∧ (doublePointImages β S).Finite ∧
      (∀ z ∈ K, β (planeCoordinates.symm z) = d z) ∧
      ∃ (C : Set ℂ) (H : C(unitInterval × ℂ,X)),
        IsCompact C ∧ C ⊆ (planeCoordinates ⁻¹' interior lens) \ (planeCoordinates ⁻¹' K) ∧
        (∀ z, z ∉ C → β =ᶠ[nhds z] d ∘ planeCoordinates) ∧
        (∀ z, H (0,z) = d (planeCoordinates z) ∧ H (1,z) = β z) ∧
        (∀ p, JFour.IsInteriorPoint (H p)) ∧
        (∀ t z, z ∉ (planeCoordinates ⁻¹' interior lens) \ (planeCoordinates ⁻¹' K) →
          H (t,z) = d (planeCoordinates z))

end Poincare4D.ActualNativeWhitneyInteriorSelfTrans
#print axioms Poincare4D.ActualNativeWhitneyInteriorSelfTrans.nativeWhitneyInteriorSelfTransTarget
