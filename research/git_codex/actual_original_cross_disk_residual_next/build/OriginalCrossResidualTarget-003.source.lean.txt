import ProtectedMixedRegion
import RoundLensImageCore
import ProtectedPreparationMain

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualOriginalCrossDiskResidualNext
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualImmersionSelfPairs SameRichCollarGenericDisk
open ActualCollarImmersionBridge NormalTubeParallelTransversality ActualWhitneyCircle
open ActualProtectedDiskReplacement CollarFillingInsertion ActualFiniteTripleExclusion

/-- Missing genuine target-curve avoidance. The curves take values in X, not
in the source of d. Only existing coincidences must be movable. -/
def fixedTargetCurveAvoidanceTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (ι : Type) [Fintype ι] (γ : ι → ℝ → X)
    (_hγ : ∀ i, ContMDiff 𝓘(ℝ,ℝ) JFour ∞ (γ i))
    (d : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ d)
    (S U A : Set ℂ), IsCompact S → IsOpen U → IsCompact A → A ⊆ S →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) → NativeSelfTransverse d S → selfTriples d S=∅ →
    (∀ x∈A, ∀ y∈S, d x=d y → x=y) →
    (∀ i z, z∈S → ∀ t∈Icc (0:ℝ) 1, d z=γ i t → z∈U) →
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ NativeSelfTransverse β S ∧ selfTriples β S=∅ ∧
      (∀ x∈A, ∀ y∈S, β x=β y → x=y) ∧ RelativeReplacement d β U ∧
      ∀ i, Disjoint (β '' S) (γ i '' Icc (0:ℝ) 1)

/-- Source-local compact residual after the genuine boundary-vs-whole-disk
avoidance producer. It correctly asserts movability of OLD hits, not C⊆U.
Every replacement relative to U has ALL its new interior hits captured in C. -/
def closedDiskCrossResidualTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    (ι : Type) [Fintype ι] (d : ι → ℂ → X), (∀ i, Continuous (d i)) →
    (∀ i j, i≠j → Disjoint (d i '' (planeCoordinates ⁻¹' frontier lens))
      (d j '' (planeCoordinates ⁻¹' lens))) →
    ∀ Ω : Set ℂ, IsOpen Ω → (planeCoordinates ⁻¹' frontier lens) ⊆ Ω →
    ∃ V : Set ℂ, IsOpen V ∧ (planeCoordinates ⁻¹' frontier lens) ⊆ V ∧
      closure V ⊆ Ω ∧ IsCompact (closure V) ∧
      IsCompact ((planeCoordinates ⁻¹' lens) \ V) ∧
      ((planeCoordinates ⁻¹' lens) \ V) ⊆ planeCoordinates ⁻¹' interior lens ∧
      IsOpen ((planeCoordinates ⁻¹' interior lens) \ closure V) ∧
      (∀ i j, i≠j → ∀ z∈(planeCoordinates ⁻¹' lens),
        d i z ∈ d j '' (planeCoordinates ⁻¹' lens) →
        z ∈ ((planeCoordinates ⁻¹' lens) \ V) ∩
          ((planeCoordinates ⁻¹' interior lens) \ closure V)) ∧
      (∀ i j, i≠j → ∀ β : ℂ → X,
        RelativeReplacement (d i) β ((planeCoordinates ⁻¹' interior lens) \ closure V) →
        ∀ z∈planeCoordinates ⁻¹' interior lens,
          β z ∈ d j '' (planeCoordinates ⁻¹' lens) →
            z ∈ (planeCoordinates ⁻¹' lens) \ V)

/-- Original protected family: only the previously produced SAME whole
boundary-circle separation is an input. Cross-disk avoidance, neighborhoods,
and replacement disks are all outputs. This does not prove FamilyPosition. -/
def originalFamilyBoundaryAvoidanceTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (ι : Type) [Fintype ι] (A : ι → TubeArcData O T Q S a b)
    (C : ∀ i, WholeCollar O T Q S a b (A i))
    (F : ι → C(Lens,X)) (N : ι → Set WholeWhitneyCollar.Plane)
    (B : ∀ i, ProtectedGenericDisk (C i) (F i) (N i)),
    Pairwise (fun i j => Disjoint (range (circleMap (A i).arcs.pair))
      (range (circleMap (A j).arcs.pair))) →
    ∃ (Bnew : ∀ i, ProtectedGenericDisk (C i) (F i) (N i)) (V : Set ℂ),
      IsOpen V ∧ (planeCoordinates ⁻¹' frontier lens) ⊆ V ∧
      (∀ i, V ⊆ planeCoordinates ⁻¹' interior (B i).K ∧
        V ⊆ planeCoordinates ⁻¹' interior (Bnew i).K ∧
        EqOn (Bnew i).beta (B i).beta V ∧
        RelativeReplacement (B i).beta (Bnew i).beta
          ((planeCoordinates ⁻¹' interior lens) \ closure V)) ∧
      ∀ i j, i≠j → Disjoint ((Bnew i).beta '' (planeCoordinates ⁻¹' lens))
        ((Bnew j).beta '' (planeCoordinates ⁻¹' frontier lens))

end Poincare4D.ActualOriginalCrossDiskResidualNext
#print axioms Poincare4D.ActualOriginalCrossDiskResidualNext.originalFamilyBoundaryAvoidanceTarget
