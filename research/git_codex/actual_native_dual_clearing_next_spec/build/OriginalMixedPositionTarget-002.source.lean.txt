import SameRichTarget
import RetainedFamilyTarget

/-! Exact missing ORIGINAL mixed-position goals. These definitions assert no proof.
The first sheet is fixed. The second goal permits a new relatively perturbed disk;
it never asserts that an arbitrary existing ProtectedGenericDisk is transverse
to that sheet. A thinner whole-frontier germ of the SAME collar is retained. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeDualClearingNext
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualImmersionSelfPairs SameRichCollarGenericDisk
open ActualCollarImmersionBridge
open NormalTubeParallelTransversality ActualWhitneyCircle CleanSphereArcs
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Actual mixed coincidence parameters, strictly in the original lens interior. -/
def originalInteriorSheetPairs {X : Type} [TopologicalSpace X]
    (beta : ℂ → X) (f : CellBoundary 3 → X) : Set (ℂ × CellBoundary 3) :=
  {q | planeCoordinates q.1 ∈ interior lens ∧ beta q.1 = f q.2}

/-- The actual finite transverse hits needed before making StartData. The last
clause keeps these hits away from disk double points; it is an OUTPUT. -/
def originalInteriorSheetPosition {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (beta : ℂ → X) (f : CellBoundary 3 → X) : Prop :=
  (originalInteriorSheetPairs beta f).Finite ∧
  (∀ q ∈ originalInteriorSheetPairs beta f, ∀ h : f q.2 = beta q.1,
    IsCompl (mfderiv IPlane JFour beta q.1).range
      (((tangentTransport h).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) JFour f q.2)).range)) ∧
  ∀ q ∈ originalInteriorSheetPairs beta f, ∀ z ∈ planeCoordinates ⁻¹' lens,
    beta z = beta q.1 → z = q.1

/-- First geometric leaf: SAME already prescribed collar, real whole-sheet arc
avoidance from the original retained family, and no mixed-position premise.
It asks for actual interior avoidance on a thinner full-frontier neighborhood. -/
def originalCollarFirstSheetIsolationTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (gammaL gammaR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A gammaL gammaR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X))
    (N : Set WholeWhitneyCollar.Plane) (B : ProtectedGenericDisk W.collar F N),
    RichBoundaryGeometry W →
    ∀ (f g : C(CleanSphereArcs.SphereTwo,X)),
    (∀ u, f u = normalSlice O T a (cellBoundary3Sphere.symm u)) →
    (∀ u, g u = normalSlice Q S b (cellBoundary3Sphere.symm u)) →
    SphereSheetArcConclusion f g (A.arcs.leftExtension 0) (A.arcs.leftExtension 1)
      A.arcs.pair →
    ∃ V : Set ℂ, IsOpen V ∧ (planeCoordinates ⁻¹' frontier lens) ⊆ V ∧
      V ⊆ planeCoordinates ⁻¹' interior B.K ∧
      ∀ z ∈ V, planeCoordinates z ∈ interior lens →
        B.beta z ∉ range (normalSlice O T a)

/-- Genuine next producer, still UNPROVED: perturb the disk relative to a whole
open germ of its SAME collar. Both original normal slices and all actual boundary
parameters remain fixed. The arbitrary old disk itself need not be generic.
No successful FamilyPosition, cleared interior, or geometric dual is input. -/
def originalRelativeMixedPositionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (gammaL gammaR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A gammaL gammaR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X))
    (N : Set WholeWhitneyCollar.Plane) (B : ProtectedGenericDisk W.collar F N),
    RichBoundaryGeometry W →
    ∀ (f g : C(CleanSphereArcs.SphereTwo,X)),
    (∀ u, f u = normalSlice O T a (cellBoundary3Sphere.symm u)) →
    (∀ u, g u = normalSlice Q S b (cellBoundary3Sphere.symm u)) →
    SphereSheetArcConclusion f g (A.arcs.leftExtension 0) (A.arcs.leftExtension 1)
      A.arcs.pair →
    ∃ (V : Set ℂ) (Bnew : ProtectedGenericDisk W.collar F N),
      IsOpen V ∧ (planeCoordinates ⁻¹' frontier lens) ⊆ V ∧
      V ⊆ planeCoordinates ⁻¹' interior B.K ∧
      V ⊆ planeCoordinates ⁻¹' interior Bnew.K ∧
      EqOn Bnew.beta B.beta V ∧
      RelativeReplacement B.beta Bnew.beta
        ((planeCoordinates ⁻¹' interior lens) \ closure V) ∧
      originalInteriorSheetPosition Bnew.beta (normalSlice O T a) ∧
      (∀ t : unitInterval,
        Bnew.beta (planeCoordinates.symm (WholeWhitneyCollar.diam t)) =
          A.arcs.leftExtension t) ∧
      (∀ t : unitInterval,
        Bnew.beta (planeCoordinates.symm (upper t)) = A.arcs.rightExtension t)

#print axioms originalCollarFirstSheetIsolationTarget
#print axioms originalRelativeMixedPositionTarget
end Poincare4D.ActualNativeDualClearingNext
