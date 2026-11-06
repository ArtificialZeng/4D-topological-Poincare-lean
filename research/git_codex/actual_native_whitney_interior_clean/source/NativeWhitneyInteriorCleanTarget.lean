import InteriorSelfPairs
import FiniteIsolatedDoublePoints

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneyInteriorClean
open WholeWhitneyCollar CollarFillingInsertion ManifoldRelativeImmersion ActualCollarImmersionBridge
open ActualImmersionSelfPairs ActualFiniteTripleExclusion OriginalRawGenericWhitneyFilling

/-- Relative triple removal and full boundary cleanliness for the same actual
native Whitney lens and the same protected compact collar. -/
def nativeWhitneyInteriorCleanTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (K : Set Plane),
    ContMDiff IPlane JFour ∞ β →
    (∀ z, JFour.IsInteriorPoint (β z)) →
    (∀ z ∈ planeCoordinates ⁻¹' lens, Injective (mfderiv IPlane JFour β z)) →
    NativeSelfTransverse β (planeCoordinates ⁻¹' lens) →
    IsCompact K → frontier lens ⊆ interior K →
    IsEmbedding (fun z : K => β (planeCoordinates.symm z.val)) →
    ∃ γ : ℂ → X,
      ContMDiff IPlane JFour ∞ γ ∧ (∀ z, JFour.IsInteriorPoint (γ z)) ∧
      (∀ z ∈ planeCoordinates ⁻¹' lens, Injective (mfderiv IPlane JFour γ z)) ∧
      NativeSelfTransverse γ (planeCoordinates ⁻¹' lens) ∧
      selfTriples γ (planeCoordinates ⁻¹' lens) = ∅ ∧
      (∀ z ∈ planeCoordinates ⁻¹' frontier lens, ∀ y ∈ planeCoordinates ⁻¹' lens,
        γ z = γ y → z = y) ∧
      (selfPairs γ (planeCoordinates ⁻¹' lens)).Finite ∧
      ActualPairInvolution γ (planeCoordinates ⁻¹' lens) ∧
      (doublePointImages γ (planeCoordinates ⁻¹' lens)).Finite ∧
      (selfPairs γ (planeCoordinates ⁻¹' lens) ⊆
        (planeCoordinates ⁻¹' interior lens) ×ˢ (planeCoordinates ⁻¹' interior lens)) ∧
      (∀ z ∈ K, γ (planeCoordinates.symm z) = β (planeCoordinates.symm z)) ∧
      IsEmbedding (fun z : K => γ (planeCoordinates.symm z.val)) ∧
      (∀ t : unitInterval, γ (planeCoordinates.symm (diam t)) = β (planeCoordinates.symm (diam t))) ∧
      (∀ t : unitInterval, γ (planeCoordinates.symm (upper t)) = β (planeCoordinates.symm (upper t))) ∧
      (∃ P : IsolatedDoublePointPacket γ (planeCoordinates ⁻¹' lens),
        ∀ i : P.representatives, i.val.val.1 ∈ interior (planeCoordinates ⁻¹' lens) ∧
          i.val.val.2 ∈ interior (planeCoordinates ⁻¹' lens)) ∧
      ∃ H : C(unitInterval × Lens,X),
        (∀ z : Lens, H (0,z) = β (planeCoordinates.symm z.val) ∧
          H (1,z) = γ (planeCoordinates.symm z.val)) ∧
        (∀ p, JFour.IsInteriorPoint (H p)) ∧
        ∀ t (z : Lens), z.val ∈ K → H (t,z) = β (planeCoordinates.symm z.val)

end Poincare4D.ActualNativeWhitneyInteriorClean
#print axioms Poincare4D.ActualNativeWhitneyInteriorClean.nativeWhitneyInteriorCleanTarget
