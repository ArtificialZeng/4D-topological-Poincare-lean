import UnitCapSectionCore
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapPrescribedSection
theorem actual_chosen_unit_cap_prescribed_section : unitCapPrescribedSectionChosenTarget :=
  unitCapPrescribedSectionChosenTarget_holds
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion

/-- Expanded literal chosen-L contract: this very L remains the index of the
output section. The target cannot silently choose another inserted cap. -/
theorem chosen_unit_cap_section_expanded
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
    (himm : ∀ z∈closedBall (0 : ℂ) 1,Injective (mfderiv IPlane JFour cap z))
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
    (L : UnitCapIntegerInsertionData E m caller)
    (ha : 0<a) (hcol : ∀ z : ℂ,|‖z‖-1|<a → cap z=c (z,beta))
    (hsource : ∀ u : Circle,((u : ℂ),beta)∈c.source) :
    Nonempty (UnitCapPrescribedSectionData L) :=
  actual_chosen_unit_cap_prescribed_section X cap hc himm c theta0 beta a U E m caller L ha hcol hsource
end Poincare4D.ActualUnitCapPrescribedSection
#print axioms Poincare4D.ActualUnitCapPrescribedSection.actual_chosen_unit_cap_prescribed_section
