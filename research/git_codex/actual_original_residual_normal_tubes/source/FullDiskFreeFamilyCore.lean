import SameFamilySubcoreTubeCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalResidualNormalTubes
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersedNormalThickening

/-- Actual OLD full-disk producer supplies every family/normal/jet field.
Contractibility belongs to the ORIGINAL whole source, never its residual. -/
theorem full_disk_free_family {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    [ContractibleSpace S] (himm : ∀ z∈S,Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S,JFour.IsInteriorPoint (d z)) : Nonempty (FullDiskNormalFamily d S) := by
  obtain ⟨O,hO,hSO,hrank,hinterior,v,hv,r,hr,H,hH,hzero,hjet,hfullrank⟩ :=
    actualImmersedNormalThickeningFinal X d hd S hS himm hint
  exact ⟨⟨O,hO,hSO,hrank,hinterior,v,hv,r,hr,H,hH,hzero,hjet,hfullrank⟩⟩

end Poincare4D.ActualOriginalResidualNormalTubes
#print axioms Poincare4D.ActualOriginalResidualNormalTubes.full_disk_free_family
