import SubordinateNativeAtlasCore
import WeightedNormalJet
import ConstructedNormalFamilyConsumer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersedNormalThickening
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ActualImmersionNormalFrame
theorem rawSubordinateNativeAtlasConsumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (hS : IsCompact S) (O : Set ℂ) (hO : IsOpen O) (hSO : S ⊆ O)
    (hr : ∀ z ∈ S, Injective (mfderiv IPlane JFour d z))
    (hi : ∀ z ∈ S, JFour.IsInteriorPoint (d z)),
    Nonempty (SubordinateNativeAtlas d S O) := subordinateNativeAtlasTarget_holds

end Poincare4D.ActualImmersedNormalThickening

#print axioms Poincare4D.ActualImmersedNormalThickening.rawSubordinateNativeAtlasConsumer
#print axioms Poincare4D.ActualImmersedNormalThickening.weighted_master_normal_first_jet
