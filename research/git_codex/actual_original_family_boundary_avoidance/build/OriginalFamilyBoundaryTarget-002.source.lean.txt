import TargetCurveFamilyMain
import SmoothSignedBoundaries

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

/-- Same fixed original family; only its original boundary separation is input. -/
def originalFamilyBoundaryAvoidanceTarget : Prop :=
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
    ∃ (V : ι → Set ℂ) (Bnew : ∀ i, ProtectedGenericDisk (C i) (F i) (N i)),
      (∀ i, IsOpen (V i) ∧ (planeCoordinates⁻¹'frontier lens)⊆V i ∧
        V i⊆planeCoordinates⁻¹'interior (B i).K ∧
        V i⊆planeCoordinates⁻¹'interior (Bnew i).K ∧ EqOn (Bnew i).beta (B i).beta (V i) ∧
        RelativeReplacement (B i).beta (Bnew i).beta
          ((planeCoordinates⁻¹'interior lens)\closure (V i))) ∧
      (∀ i j, i≠j → Disjoint ((Bnew i).beta '' (planeCoordinates⁻¹'lens))
        (range (circleMap (A j).arcs.pair))) ∧
      (∀ i j, i≠j → Disjoint ((Bnew i).beta '' (planeCoordinates⁻¹'lens))
        ((Bnew j).beta '' (planeCoordinates⁻¹'frontier lens))) ∧
      ∀ i z, z∈planeCoordinates⁻¹'frontier lens → ∀ j, j≠i →
        (Bnew i).beta z∉(Bnew j).beta '' (planeCoordinates⁻¹'lens)

/-- Raw signed producer supplies the separation for SAME chosen arcs; the
subsequent original disk family is not reselected or relabeled. -/
def signedOriginalFamilyBoundaryAvoidanceTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f g : C(CleanSphereArcs.SphereTwo,X)), Injective f → Injective g →
    ContMDiff (𝓡 2) JFour ∞ f → ContMDiff (𝓡 2) JFour ∞ g →
    (∀ x, Injective (mfderiv (𝓡 2) JFour f x)) →
    (∀ x, Injective (mfderiv (𝓡 2) JFour g x)) →
    ∀ (hfinite : (range f ∩ range g).Finite) (W : SheetWhiskers f g)
      (sign : ActualIntersection f g → ℤ),
    (∀ x, sign x=1 ∨ sign x= -1) →
    (let _ := hfinite.fintype
      ∑ x : ActualIntersection f g, Finsupp.single (actualIntersectionLabel W x) (sign x)=
        (0 : FundamentalGroup X W.base →₀ ℤ)) →
    ∃ mate : ActualIntersection f g ≃ ActualIntersection f g,
      Involutive mate ∧ (∀ x, mate x≠x) ∧
      (∀ x, actualIntersectionLabel W (mate x)=actualIntersectionLabel W x) ∧
      (∀ x, sign (mate x)= -sign x) ∧
      (∀ x, ∃! p : PositiveIndex sign, x=p.val ∨ x=mate p.val) ∧
      ∃ (L : PositiveIndex sign → LiftedSmoothPair JFour f g)
        (D : PositiveIndex sign → C(ClosedDisk,X)),
        SignedFamilyGeometry f g mate sign (fun p => (L p).smooth.pair) D ∧
        Pairwise (fun p q => Disjoint (range (circleMap (L p).smooth.pair))
          (range (circleMap (L q).smooth.pair))) ∧
  ∀ (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S₂ : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : PositiveIndex sign → TubeArcData O T Q S₂ a b),
    (∀ i, (A i).arcs=(L i).smooth) →
    ∀ (C : ∀ i, WholeCollar O T Q S₂ a b (A i))
    (F : PositiveIndex sign → C(Lens,X)) (N : PositiveIndex sign → Set WholeWhitneyCollar.Plane)
    (B : ∀ i, ProtectedGenericDisk (C i) (F i) (N i)),
    ∃ (V : PositiveIndex sign → Set ℂ) (Bnew : ∀ i, ProtectedGenericDisk (C i) (F i) (N i)),
      (∀ i, IsOpen (V i) ∧ (planeCoordinates⁻¹'frontier lens)⊆V i ∧
        V i⊆planeCoordinates⁻¹'interior (B i).K ∧
        V i⊆planeCoordinates⁻¹'interior (Bnew i).K ∧ EqOn (Bnew i).beta (B i).beta (V i) ∧
        RelativeReplacement (B i).beta (Bnew i).beta
          ((planeCoordinates⁻¹'interior lens)\closure (V i))) ∧
      (∀ i j, i≠j → Disjoint ((Bnew i).beta '' (planeCoordinates⁻¹'lens))
        (range (circleMap (A j).arcs.pair))) ∧
      (∀ i j, i≠j → Disjoint ((Bnew i).beta '' (planeCoordinates⁻¹'lens))
        ((Bnew j).beta '' (planeCoordinates⁻¹'frontier lens))) ∧
      ∀ i z, z∈planeCoordinates⁻¹'frontier lens → ∀ j, j≠i →
        (Bnew i).beta z∉(Bnew j).beta '' (planeCoordinates⁻¹'lens)

end Poincare4D.ActualOriginalFamilyBoundaryAvoidance
