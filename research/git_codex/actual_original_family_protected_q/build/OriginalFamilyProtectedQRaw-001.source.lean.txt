import OriginalFamilyProtectedQConsumer
import OriginalDoubleSheetCore
import OriginalFamilyProtectedQRawType
import NativeProtectedFamilyCore
import NativeRoundPositionMain
import RoundTransportCore
import OriginalMixedPositionMain
import ManifoldFiniteFamilyDiskClearing

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical BigOperators
namespace Poincare4D.ActualOriginalFamilyProtectedQ
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualSmoothMorseNormalProducts WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ActualCollarImmersionBridge SameRichCollarGenericDisk CollarFillingInsertion
open NormalTubeParallelTransversality ActualWhitneyCircle ActualProtectedDiskReplacement
open CleanSphereArcs WhiskeredWhitney SignedWhitneyFillings SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries DifferentialGeometry.Topology
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualNativeDualClearingNext ActualRoundMixedTransport ActualRoundLensSource
open ActualNativeRoundPositionProducer ActualNativeStartData
open ManifoldArcRealization.FiniteFamilyDiskClearing
open ActualProtectedFiniteFamilyClearing

theorem actual_original_family_protected_q :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (ι : Type) [Fintype ι]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S₂ : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : ι → TubeArcData O T Q S₂ a b)
    (gammaL gammaR : ι → ℝ → CellBoundary 3)
    (E : ∀ i, OpenTwoMatchedEdges O T Q S₂ a b (A i) (gammaL i) (gammaR i))
    (W : ∀ i, OpenWholeCollar O T Q S₂ a b (E i))
    (F : ι → C(Lens,X)) (N : ι → Set WholeWhitneyCollar.Plane)
    (B : ∀ i, ProtectedGenericDisk (W i).collar (F i) (N i)),
    (∀ i, RichBoundaryGeometry (W i)) →
    ∀ (f g : C(CleanSphereArcs.SphereTwo,X)),
    (∀ u, f u = normalSlice O T a (cellBoundary3Sphere.symm u)) →
    (∀ u, g u = normalSlice Q S₂ b (cellBoundary3Sphere.symm u)) →
    (range f ∩ range g).Finite →
    (∀ i, SphereSheetArcConclusion f g
      ((A i).arcs.leftExtension 0) ((A i).arcs.leftExtension 1) (A i).arcs.pair) →
    Pairwise (fun i j => Disjoint (range (circleMap (A i).arcs.pair))
      (range (circleMap (A j).arcs.pair))) →
    ∃ (V : ι → Set ℂ) (Bfinal : ∀ i, ProtectedGenericDisk (W i).collar (F i) (N i)),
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
      (∀ i z, z∈planeCoordinates⁻¹'frontier lens → ∀ j, j≠i →
        (Bfinal i).beta z∉(Bfinal j).beta '' (planeCoordinates⁻¹'lens)) ∧
      (∀ i, (originalInteriorSheetPairs (Bfinal i).beta (normalSlice O T a)).Finite ∧
        ∀ q ∈ originalInteriorSheetPairs (Bfinal i).beta (normalSlice O T a),
          ∀ h : normalSlice O T a q.2 = (Bfinal i).beta q.1,
          IsCompl (mfderiv IPlane JFour (Bfinal i).beta q.1).range
            (((tangentTransport h).toContinuousLinearMap.comp
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) JFour (normalSlice O T a) q.2)).range)) ∧
      (∀ i z, z∈planeCoordinates⁻¹'lens →
        (Bfinal i).beta z∈range (normalSlice O T a) → ∀ j, j≠i →
        (Bfinal i).beta z∉(Bfinal j).beta '' (planeCoordinates⁻¹'lens)) ∧
      (∀ i, ∀ q ∈ originalInteriorSheetPairs (Bfinal i).beta (normalSlice O T a),
        ∀ z ∈ planeCoordinates⁻¹'lens,
          (Bfinal i).beta z = (Bfinal i).beta q.1 → z = q.1) ∧
      (∀ i, {z : ℂ | planeCoordinates z∈interior lens ∧
        (Bfinal i).beta z∈range (normalSlice Q S₂ b)}.Finite) ∧
      ∀ i z, planeCoordinates z∈interior lens →
        (Bfinal i).beta z∈range (normalSlice O T a) →
        (Bfinal i).beta z∉range (normalSlice Q S₂ b)
 :=
  originalFamilyProtectedQLeavesTarget_holds

#print axioms actual_original_family_protected_q

theorem actual_original_family_double_sheet :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (ι : Type) [Fintype ι]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S₂ : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : ι → TubeArcData O T Q S₂ a b)
    (gammaL gammaR : ι → ℝ → CellBoundary 3)
    (E : ∀ i, OpenTwoMatchedEdges O T Q S₂ a b (A i) (gammaL i) (gammaR i))
    (W : ∀ i, OpenWholeCollar O T Q S₂ a b (E i))
    (F : ι → C(Lens,X)) (N : ι → Set WholeWhitneyCollar.Plane)
    (B : ∀ i, ProtectedGenericDisk (W i).collar (F i) (N i)),
    (∀ i, RichBoundaryGeometry (W i)) →
    ∀ (f g : C(CleanSphereArcs.SphereTwo,X)),
    (∀ u, f u = normalSlice O T a (cellBoundary3Sphere.symm u)) →
    (∀ u, g u = normalSlice Q S₂ b (cellBoundary3Sphere.symm u)) →
    (range f ∩ range g).Finite →
    (∀ i, SphereSheetArcConclusion f g
      ((A i).arcs.leftExtension 0) ((A i).arcs.leftExtension 1) (A i).arcs.pair) →
    Pairwise (fun i j => Disjoint (range (circleMap (A i).arcs.pair))
      (range (circleMap (A j).arcs.pair))) →
    ∃ (V : ι → Set ℂ) (Bfinal : ∀ i, ProtectedGenericDisk (W i).collar (F i) (N i)),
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
      (∀ i z, z∈planeCoordinates⁻¹'frontier lens → ∀ j, j≠i →
        (Bfinal i).beta z∉(Bfinal j).beta '' (planeCoordinates⁻¹'lens)) ∧
      (∀ i, (originalInteriorSheetPairs (Bfinal i).beta (normalSlice O T a)).Finite ∧
        ∀ q ∈ originalInteriorSheetPairs (Bfinal i).beta (normalSlice O T a),
          ∀ h : normalSlice O T a q.2 = (Bfinal i).beta q.1,
          IsCompl (mfderiv IPlane JFour (Bfinal i).beta q.1).range
            (((tangentTransport h).toContinuousLinearMap.comp
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) JFour (normalSlice O T a) q.2)).range)) ∧
      (∀ i z, z∈planeCoordinates⁻¹'lens →
        (Bfinal i).beta z∈range (normalSlice O T a) → ∀ j, j≠i →
        (Bfinal i).beta z∉(Bfinal j).beta '' (planeCoordinates⁻¹'lens)) ∧
      (∀ i, (originalInteriorSheetPairs (Bfinal i).beta (normalSlice Q S₂ b)).Finite) ∧
      ∀ i z, planeCoordinates z∈interior lens →
        (Bfinal i).beta z∈range (normalSlice O T a) →
        (Bfinal i).beta z∉range (normalSlice Q S₂ b)
 :=
  originalFamilyDoubleSheetTarget_holds

#print axioms actual_original_family_double_sheet

theorem actual_original_family_protected_q_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (ι : Type) [Fintype ι]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S₂ : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : ι → TubeArcData O T Q S₂ a b)
    (gammaL gammaR : ι → ℝ → CellBoundary 3)
    (E : ∀ i, OpenTwoMatchedEdges O T Q S₂ a b (A i) (gammaL i) (gammaR i))
    (W : ∀ i, OpenWholeCollar O T Q S₂ a b (E i))
    (F : ι → C(Lens,X)) (N : ι → Set WholeWhitneyCollar.Plane)
    (B : ∀ i, ProtectedGenericDisk (W i).collar (F i) (N i)),
    (∀ i, RichBoundaryGeometry (W i)) →
    ∀ (f g : C(CleanSphereArcs.SphereTwo,X)),
    (∀ u, f u = normalSlice O T a (cellBoundary3Sphere.symm u)) →
    (∀ u, g u = normalSlice Q S₂ b (cellBoundary3Sphere.symm u)) →
    (range f ∩ range g).Finite →
    (∀ i, SphereSheetArcConclusion f g
      ((A i).arcs.leftExtension 0) ((A i).arcs.leftExtension 1) (A i).arcs.pair) →
    Pairwise (fun i j => Disjoint (range (circleMap (A i).arcs.pair))
      (range (circleMap (A j).arcs.pair))) →
    ∃ (V : ι → Set ℂ) (Bfinal : ∀ i, ProtectedGenericDisk (W i).collar (F i) (N i)),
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
      (∀ i z, z∈planeCoordinates⁻¹'frontier lens → ∀ j, j≠i →
        (Bfinal i).beta z∉(Bfinal j).beta '' (planeCoordinates⁻¹'lens)) ∧
      (∀ i, (originalInteriorSheetPairs (Bfinal i).beta (normalSlice O T a)).Finite ∧
        ∀ q ∈ originalInteriorSheetPairs (Bfinal i).beta (normalSlice O T a),
          ∀ h : normalSlice O T a q.2 = (Bfinal i).beta q.1,
          IsCompl (mfderiv IPlane JFour (Bfinal i).beta q.1).range
            (((tangentTransport h).toContinuousLinearMap.comp
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) JFour (normalSlice O T a) q.2)).range)) ∧
      (∀ i z, z∈planeCoordinates⁻¹'lens →
        (Bfinal i).beta z∈range (normalSlice O T a) → ∀ j, j≠i →
        (Bfinal i).beta z∉(Bfinal j).beta '' (planeCoordinates⁻¹'lens)) ∧
      (∀ i, ∀ q ∈ originalInteriorSheetPairs (Bfinal i).beta (normalSlice O T a),
        ∀ z ∈ planeCoordinates⁻¹'lens,
          (Bfinal i).beta z = (Bfinal i).beta q.1 → z = q.1) ∧
      (∀ i, {z : ℂ | planeCoordinates z∈interior lens ∧
        (Bfinal i).beta z∈range (normalSlice Q S₂ b)}.Finite) ∧
      (∀ i z, planeCoordinates z∈interior lens → (Bfinal i).beta z∈range (normalSlice O T a) →
        (Bfinal i).beta z∉range (normalSlice Q S₂ b)) ∧
      IsClosed (range (normalSlice Q S₂ b)) ∧
      (∀ i, originalInteriorSheetPosition (Bfinal i).beta (normalSlice O T a)) ∧
      ∀ α : ι → ℂ → WholeWhitneyCollar.Plane,
        (∀ i, Continuous (α i)) →
        (∀ i, ContDiffOn ℝ ∞ (α i) roundCornersᶜ) →
        (∀ i, EqOn (α i) roundLensFormula (closedBall (0:ℂ) 1)) →
        (∀ i z, z∈closedBall (0:ℂ) 1 → z∉roundCorners →
          Injective (fderiv ℝ (α i) z)) →
        (∀ i,
          let δ := roundDiskMap (Bfinal i).beta (α i)
          let Eδ := roundExceptionSet δ
          Continuous δ ∧ Eδ.Finite ∧ ContMDiffOn IPlane JFour ∞ δ Eδᶜ ∧
          (∀ z∈closedBall (0:ℂ) 1, z∉Eδ →
            Injective (mfderiv IPlane JFour δ z) ∧
            ∀ w∈closedBall (0:ℂ) 1, δ w=δ z → w=z) ∧
          {z : ℂ | ‖z‖<1 ∧ δ z∈range (normalSlice O T a)}.Finite ∧
          (∀ z : ℂ, ‖z‖<1 → δ z∈range (normalSlice O T a) → z∉Eδ) ∧
          (-Complex.I)∈sphere (0:ℂ) 1 ∧ (-Complex.I)∉Eδ) ∧
        (FamilyPosition (I:=sphereComplexModel) (J:=JFour) (originalSphereMap O T a)
          (fun i=>roundDiskMap (Bfinal i).beta (α i))
          (fun i=>roundExceptionSet (roundDiskMap (Bfinal i).beta (α i)))
          (fun _=>(-Complex.I))) ∧
        (∀ i, {z : ℂ | ‖z‖<1 ∧ roundDiskMap (Bfinal i).beta (α i) z∈range (normalSlice Q S₂ b)}.Finite) ∧
        (∀ i, roundDiskMap (Bfinal i).beta (α i) (-Complex.I)∉range (normalSlice Q S₂ b)) ∧
        (∀ i z, z∈interiorHits (originalSphereMap O T a) (roundDiskMap (Bfinal i).beta (α i)) →
          roundDiskMap (Bfinal i).beta (α i) z∉range (normalSlice Q S₂ b)) ∧
        ∀ P : Set (CellBoundary 3),
          (∀ x∈P, originalSphereMap O T a x∈
            boundaries (fun i=>roundDiskMap (Bfinal i).beta (α i)) ∪ range (normalSlice Q S₂ b)) →
          ∃ cleared : C(CellBoundary 3,X),
            FamilyPosition (I:=sphereComplexModel) (J:=JFour) cleared
              (fun i=>roundDiskMap (Bfinal i).beta (α i))
              (fun i=>roundExceptionSet (roundDiskMap (Bfinal i).beta (α i))) (fun _=>(-Complex.I)) ∧
            (∀ i, Disjoint (range cleared) (roundDiskMap (Bfinal i).beta (α i) '' ball (0:ℂ) 1)) ∧
            Nonempty ((originalSphereMap O T a).HomotopyRel cleared P) ∧
            (∀ x∈P, cleared x=originalSphereMap O T a x) ∧
            BoundaryAgreement (originalSphereMap O T a) cleared
              (fun i=>roundDiskMap (Bfinal i).beta (α i)) ∧
            ProtectedAgreement (originalSphereMap O T a) cleared (range (normalSlice Q S₂ b)) ∧
            RegularStep (I:=sphereComplexModel) (J:=JFour) P (originalSphereMap O T a) cleared
 :=
  originalFamilyProtectedQConsumerTarget_holds

#print axioms actual_original_family_protected_q_consumer

end Poincare4D.ActualOriginalFamilyProtectedQ
