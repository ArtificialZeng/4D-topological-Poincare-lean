import OriginalFamilyBoundaryTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical unitInterval BigOperators
namespace Poincare4D.ActualOriginalFamilyBoundaryAvoidance
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualSmoothMorseNormalProducts WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ActualCollarImmersionBridge SameRichCollarGenericDisk CollarFillingInsertion
open NormalTubeParallelTransversality ActualWhitneyCircle ActualProtectedDiskReplacement
open CleanSphereArcs WhiskeredWhitney SignedWhitneyFillings SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries DifferentialGeometry.Topology
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


/-- Exact interval images of the SAME two smooth extensions cover the original circle. -/
theorem circle_range_eq_extension_images {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] (A : SmoothCleanArcPair JFour X) :
    range (circleMap A.pair) = A.leftExtension '' Icc (0:ℝ) 1 ∪
      A.rightExtension '' Icc (0:ℝ) 1 := by
  rw [circleMap_range]
  congr 1
  · ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.property, (A.left_agrees t).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, A.left_agrees ⟨t, ht⟩⟩
  · ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.property, (A.right_agrees t).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, A.right_agrees ⟨t, ht⟩⟩

/-- The actual protected disk frontier is exactly its original two-branch circle. -/
theorem protected_disk_frontier_image
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {r s : ℝ} {O : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
    {Q : Opens X} {S₂ : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
    {a : NormalBall r} {b : NormalBall s} {A : TubeArcData O T Q S₂ a b}
    {C : WholeCollar O T Q S₂ a b A} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}
    (B : ProtectedGenericDisk C F N) :
    B.beta '' (planeCoordinates⁻¹'frontier lens) = range (circleMap A.arcs.pair) := by
  rw [circle_range_eq_extension_images]
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨t, ht | ht⟩ := frontier_lens_edges hz
    · left
      refine ⟨t, t.property, ?_⟩
      have he : z=planeCoordinates.symm (WholeWhitneyCollar.diam t) := by
        simpa only [lensDiam, lensUpper, planeCoordinates.symm_apply_apply] using
          congrArg planeCoordinates.symm ht
      rw [he, B.left]
    · right
      refine ⟨t, t.property, ?_⟩
      have he : z=planeCoordinates.symm (upper t) := by
        simpa only [lensDiam, lensUpper, planeCoordinates.symm_apply_apply] using
          congrArg planeCoordinates.symm ht
      rw [he, B.right]
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨planeCoordinates.symm (WholeWhitneyCollar.diam t), ?_, B.left ⟨t, ht⟩⟩
      change planeCoordinates (planeCoordinates.symm _) ∈ frontier lens
      rw [planeCoordinates.apply_symm_apply]
      exact (lens_frontier_iff (lensDiam ⟨t, ht⟩)).mpr (Or.inl rfl)
    · refine ⟨planeCoordinates.symm (upper t), ?_, B.right ⟨t, ht⟩⟩
      change planeCoordinates (planeCoordinates.symm _) ∈ frontier lens
      rw [planeCoordinates.apply_symm_apply]
      exact (lens_frontier_iff (lensUpper ⟨t, ht⟩)).mpr (Or.inr rfl)

end Poincare4D.ActualOriginalFamilyBoundaryAvoidance
