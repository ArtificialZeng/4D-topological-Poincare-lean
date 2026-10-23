import HalfDiskOriginalConsumer

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualHalfDiskLensCoordinates
open ActualLensEdgeExchange WholeWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open ActualSmoothMorseNormalProducts SameRichCollarGenericDisk DifferentialGeometry.Topology

def originalCoordinateChart : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞ :=
  (lensChart.trans edgeExchangeDiffeomorph.toPartialDiffeomorph).trans
    planeCoordinates.symm.toDiffeomorph.toPartialDiffeomorph

theorem originalCoordinateChart_apply (z : ℂ) :
    originalCoordinateChart z = planeCoordinates.symm (originalCoordinates z) := rfl

theorem originalCoordinateChart_source : originalCoordinateChart.source = sourceHalfPlane := by
  ext z
  change ((z ∈ sourceHalfPlane ∧ True) ∧ True) ↔ z ∈ sourceHalfPlane
  simp

theorem originalCoordinateChart_local {z : ℂ} (hz : z ∈ sourceHalfPlane) :
    IsLocalDiffeomorphAt IPlane IPlane ∞ originalCoordinateChart z := by
  exact ⟨originalCoordinateChart, originalCoordinateChart_source.symm ▸ hz, eqOn_refl _ _⟩

theorem originalHalfDiskMap_smooth
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {β : ℂ → X} (hβ : ContMDiff IPlane JFour ∞ β) :
    ContMDiffOn IPlane JFour ∞ (originalHalfDiskMap β) sourceHalfPlane := by
  change ContMDiffOn IPlane JFour ∞ (β ∘ originalCoordinateChart) sourceHalfPlane
  rw [← originalCoordinateChart_source]
  exact hβ.comp_contMDiffOn originalCoordinateChart.contMDiffOn

theorem actual_original_halfDisk_rank
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {r s : ℝ} {O Q : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
    {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
    {a : NormalBall r} {b : NormalBall s} {A : TubeArcData O T Q S a b}
    {C : WholeCollar O T Q S a b A} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}
    (B : ProtectedGenericDisk C F N) (z : ℂ) (hz : z ∈ upperHalfDisk) :
    Injective (mfderiv IPlane JFour (originalHalfDiskMap B.beta) z) := by
  have hzS := halfDisk_in_source hz
  have hloc := originalCoordinateChart_local hzS
  have ht : originalCoordinateChart z ∈ planeCoordinates ⁻¹' lens := by
    change planeCoordinates (planeCoordinates.symm (originalCoordinates z)) ∈ lens
    rw [planeCoordinates.apply_symm_apply, ← originalCoordinates_image]
    exact mem_image_of_mem originalCoordinates hz
  change Injective (mfderiv IPlane JFour (B.beta ∘ originalCoordinateChart) z)
  rw [mfderiv_comp z (B.smooth.mdifferentiableAt (by simp))
    (hloc.mdifferentiableAt (by simp))]
  exact (B.rank _ ht).comp ((hloc.mfderivToContinuousLinearEquiv (by simp)).injective)

end Poincare4D.ActualHalfDiskLensCoordinates
