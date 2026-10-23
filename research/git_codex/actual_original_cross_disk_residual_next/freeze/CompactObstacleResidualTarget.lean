import OriginalCrossResidualTarget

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

/-- ONE source collar for the SAME original disk and EVERY fixed compact
obstacle image. The residual is exactly closedLens \ V, and the permitted
region is exactly openLens \ closure V. They are not conflated. -/
structure CompactObstacleResidualData {X ι : Type} [TopologicalSpace X]
    (d : ℂ → X) (e : ι → ℂ → X) (K : ι → Set ℂ) (Ω : Set ℂ) where
  V : Set ℂ
  open_V : IsOpen V
  frontier_V : (planeCoordinates ⁻¹' frontier lens) ⊆ V
  closure_sub : closure V ⊆ Ω
  compact_closure : IsCompact (closure V)
  closure_avoid : ∀ i, Disjoint (d '' closure V) (e i '' K i)
  compact_residual : IsCompact ((planeCoordinates ⁻¹' lens) \ V)
  residual_interior : ((planeCoordinates ⁻¹' lens) \ V) ⊆ planeCoordinates ⁻¹' interior lens
  open_permitted : IsOpen ((planeCoordinates ⁻¹' interior lens) \ closure V)
  old_movable : ∀ i z, z∈planeCoordinates ⁻¹' lens → d z∈e i '' K i →
    z ∈ ((planeCoordinates ⁻¹' lens) \ V) ∩
      ((planeCoordinates ⁻¹' interior lens) \ closure V)
  replacement_fixed : ∀ β : ℂ → X,
    RelativeReplacement d β ((planeCoordinates ⁻¹' interior lens) \ closure V) →
    EqOn β d (closure V)
  replacement_capture : ∀ β : ℂ → X,
    RelativeReplacement d β ((planeCoordinates ⁻¹' interior lens) \ closure V) →
    ∀ i z, z∈planeCoordinates ⁻¹' lens → β z∈e i '' K i →
      z∈(planeCoordinates ⁻¹' lens) \ V

/-- Topological producer, requiring only continuity for the SAME finite
obstacle images. Frontier avoidance is explicit input, not supplied here. -/
def compactObstacleResidualTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    (ι : Type) [Fintype ι] (d : ℂ → X), Continuous d →
    ∀ (e : ι → ℂ → X) (K : ι → Set ℂ),
    (∀ i, Continuous (e i)) → (∀ i, IsCompact (K i)) →
    (∀ i z, z∈planeCoordinates ⁻¹' frontier lens → d z∉e i '' K i) →
    ∀ Ω : Set ℂ, IsOpen Ω → (planeCoordinates ⁻¹' frontier lens) ⊆ Ω →
    Nonempty (CompactObstacleResidualData d e K Ω)

/-- Original protected generic disk and genuine fixed globally smooth maps.
All source, collar, filling, and obstacle maps are retained literally. -/
def originalProtectedCrossResidualTarget : Prop :=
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
      (planeCoordinates ⁻¹' interior B.K))

end Poincare4D.ActualOriginalCrossDiskResidualNext
#print axioms Poincare4D.ActualOriginalCrossDiskResidualNext.compactObstacleResidualTarget
#print axioms Poincare4D.ActualOriginalCrossDiskResidualNext.originalProtectedCrossResidualTarget
