import UnitCapInsertionMain
import MarkedBoundaryFrameMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapPrescribedSection
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion
open ActualOriginalSameCapBoundaryFrame ActualWhitneyBoundaryFraming

/-- The literal OLD c first-column class along the SAME caller-chosen new cap.
No old horizontal splitting, normal basis or whole collar is copied. -/
structure UnitCapPrescribedSectionData
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
    {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
    {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}
    (L : UnitCapIntegerInsertionData E m caller) where
  boundary_eq : ∀ u : Circle,L.capNew (u : ℂ)=c ((u : ℂ),beta)
  non_tangent : ∀ u : Circle,
    markedColumn L.capNew c beta boundary_eq u 0 ∉
      (mfderiv IPlane JFour L.capNew (u : ℂ)).range
  sigma : ActualBoundarySection L.capNew disk (Homeomorph.refl _)
  sigma_value : ∀ u : Circle,
    sigma.value u=Submodule.Quotient.mk (markedColumn L.capNew c beta boundary_eq u 0)

/-- Strong target: L is an INPUT and cannot be replaced by another insertion.
All successful normal data must be produced from the primitive OLD collar. -/
def unitCapPrescribedSectionChosenTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (_hc : ContMDiff IPlane JFour ∞ cap)
    (_himm : ∀ z∈closedBall (0 : ℂ) 1,Injective (mfderiv IPlane JFour cap z))
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
    (L : UnitCapIntegerInsertionData E m caller),
    0<a →
    (∀ z : ℂ,|‖z‖-1|<a → cap z=c (z,beta)) →
    (∀ u : Circle,((u : ℂ),beta)∈c.source) →
    Nonempty (UnitCapPrescribedSectionData L)

/-- Actual primitive-only insertion consumer: no L, successful section,
non-tangency or new normal matching is an input. SAME E is retained. -/
def unitCapPrescribedSectionInsertionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (_hc : ContMDiff IPlane JFour ∞ cap)
    (_himm : ∀ z∈closedBall (0 : ℂ) 1,Injective (mfderiv IPlane JFour cap z))
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ),
    0<caller → 0<a →
    (∀ z : ℂ,|‖z‖-1|<a → cap z=c (z,beta)) →
    (∀ u : Circle,((u : ℂ),beta)∈c.source) →
    ∃ L : UnitCapIntegerInsertionData E m caller,Nonempty (UnitCapPrescribedSectionData L)
end Poincare4D.ActualUnitCapPrescribedSection
#print axioms Poincare4D.ActualUnitCapPrescribedSection.unitCapPrescribedSectionChosenTarget
#print axioms Poincare4D.ActualUnitCapPrescribedSection.unitCapPrescribedSectionInsertionTarget
