import CompactObstacleResidualCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualOriginalCrossDiskResidualNext
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion SameRichCollarGenericDisk ActualCollarImmersionBridge
open NormalTubeParallelTransversality ActualWhitneyCircle
open ActualProtectedDiskReplacement CollarFillingInsertion

/-- Exact expanded original ProtectedGenericDisk consumer. -/
theorem actual_original_protected_cross_residual :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s) (A : TubeArcData O T Q S a b)
    (C : WholeCollar O T Q S a b A) (F : C(Lens,X)) (N : Set WholeWhitneyCollar.Plane)
    (B : ProtectedGenericDisk C F N)
    (ι : Type) [Fintype ι] (e : ι → ℂ → X) (K : ι → Set ℂ),
    (∀ i, ContMDiff IPlane JFour ∞ (e i)) → (∀ i, IsCompact (K i)) →
    (∀ i z, z∈planeCoordinates ⁻¹' frontier lens → B.beta z∉e i '' K i) →
    Nonempty (CompactObstacleResidualData B.beta e K
      (planeCoordinates ⁻¹' interior B.K)) := by
  exact originalProtectedCrossResidualTarget_holds

/-- The full original closed-source hit set is finite once the actual relative
preparation has established finiteness on the produced compact residual.
No new whole-source capture assumption appears here. -/
theorem CompactObstacleResidualData.finite_whole_hits
    {X ι : Type} [TopologicalSpace X] {d : ℂ → X}
    {e : ι → ℂ → X} {K : ι → Set ℂ} {Ω : Set ℂ}
    (R : CompactObstacleResidualData d e K Ω) (β : ℂ → X)
    (hrep : RelativeReplacement d β ((planeCoordinates ⁻¹' interior lens) \ closure R.V))
    (hfinite : ∀ i, {z : ℂ | z∈(planeCoordinates ⁻¹' lens) \ R.V ∧ β z∈e i '' K i}.Finite) :
    ∀ i, {z : ℂ | z∈planeCoordinates ⁻¹' lens ∧ β z∈e i '' K i}.Finite := by
  intro i
  apply (hfinite i).subset
  intro z hz
  exact ⟨R.replacement_capture β hrep i z hz.1 hz.2,hz.2⟩

/-- The exact open-lens hit consumer required before the round-source transfer. -/
theorem CompactObstacleResidualData.finite_interior_hits
    {X ι : Type} [TopologicalSpace X] {d : ℂ → X}
    {e : ι → ℂ → X} {K : ι → Set ℂ} {Ω : Set ℂ}
    (R : CompactObstacleResidualData d e K Ω) (β : ℂ → X)
    (hrep : RelativeReplacement d β ((planeCoordinates ⁻¹' interior lens) \ closure R.V))
    (hfinite : ∀ i, {z : ℂ | z∈(planeCoordinates ⁻¹' lens) \ R.V ∧ β z∈e i '' K i}.Finite) :
    ∀ i, {z : ℂ | z∈planeCoordinates ⁻¹' interior lens ∧ β z∈e i '' K i}.Finite := by
  intro i
  apply (R.finite_whole_hits β hrep hfinite i).subset
  intro z hz
  exact ⟨show planeCoordinates z ∈ lens from interior_subset hz.1,hz.2⟩

end Poincare4D.ActualOriginalCrossDiskResidualNext
#print axioms Poincare4D.ActualOriginalCrossDiskResidualNext.actual_original_protected_cross_residual
#print axioms Poincare4D.ActualOriginalCrossDiskResidualNext.CompactObstacleResidualData.finite_whole_hits
#print axioms Poincare4D.ActualOriginalCrossDiskResidualNext.CompactObstacleResidualData.finite_interior_hits
