import OriginalFamilyCrossCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical unitInterval BigOperators
namespace Poincare4D.ActualOriginalFamilyCrossPreparation
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualSmoothMorseNormalProducts WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ActualCollarImmersionBridge SameRichCollarGenericDisk CollarFillingInsertion
open NormalTubeParallelTransversality ActualWhitneyCircle ActualProtectedDiskReplacement
open CleanSphereArcs WhiskeredWhitney SignedWhitneyFillings SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries DifferentialGeometry.Topology
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


theorem actual_exact_lens_sphere_parameter :
  ContMDiff ActualFixedSheetTransverseStep.SphereModel IPlane ∞ lensSphereParameter ∧
    range lensSphereParameter = planeCoordinates⁻¹'lens :=
  exactLensSphereParameterTarget_holds

theorem actual_original_family_cross_preparation :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (ι : Type) [Fintype ι]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S₂ : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : ι → TubeArcData O T Q S₂ a b)
    (C : ∀ i, WholeCollar O T Q S₂ a b (A i))
    (F : ι → C(Lens,X)) (N : ι → Set WholeWhitneyCollar.Plane)
    (B : ∀ i, ProtectedGenericDisk (C i) (F i) (N i)),
    Pairwise (fun i j => Disjoint (range (circleMap (A i).arcs.pair))
      (range (circleMap (A j).arcs.pair))) →
    ∃ (V : ι → Set ℂ) (Bfinal : ∀ i, ProtectedGenericDisk (C i) (F i) (N i)),
      (∀ i, IsOpen (V i) ∧ (planeCoordinates⁻¹'frontier lens)⊆V i ∧
        V i⊆planeCoordinates⁻¹'interior (B i).K ∧
        V i⊆planeCoordinates⁻¹'interior (Bfinal i).K ∧
        EqOn (Bfinal i).beta (B i).beta (V i) ∧
        RelativeReplacement (B i).beta (Bfinal i).beta
          ((planeCoordinates⁻¹'interior lens)\closure (V i))) ∧
      (∀ i j, i≠j → Disjoint ((Bfinal i).beta '' (planeCoordinates⁻¹'lens))
        (range (circleMap (A j).arcs.pair))) ∧
      (∀ i j, i≠j →
        {p : ℂ × ℂ | p.1∈planeCoordinates⁻¹'lens ∧ p.2∈planeCoordinates⁻¹'lens ∧
          (Bfinal i).beta p.1=(Bfinal j).beta p.2}.Finite) ∧
      (∀ i j, i≠j →
        {z : ℂ | z∈planeCoordinates⁻¹'lens ∧
          (Bfinal i).beta z∈(Bfinal j).beta '' (planeCoordinates⁻¹'lens)}.Finite) ∧
      (∀ i j, i≠j → Disjoint ((Bfinal i).beta '' (planeCoordinates⁻¹'lens))
        ((Bfinal j).beta '' (planeCoordinates⁻¹'frontier lens))) ∧
      ∀ i z, z∈planeCoordinates⁻¹'frontier lens → ∀ j, j≠i →
        (Bfinal i).beta z∉(Bfinal j).beta '' (planeCoordinates⁻¹'lens) :=
  originalFamilyCrossPreparationTarget_holds

end Poincare4D.ActualOriginalFamilyCrossPreparation
