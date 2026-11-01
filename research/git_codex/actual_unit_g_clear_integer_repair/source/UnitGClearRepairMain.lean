import UnitGClearRepairCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitGClearIntegerRepair
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitCapPrescribedSection
open ActualOriginalSameCapBoundaryFrame ActualUnitCapRelativeNormalMatching
open ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualNormalQuotientBundle
open ActualUnitCapCommonOrientation ActualUnitCapRelativeIntegerChange
open ActualUnitCapGClearMixedTransfer

theorem actual_unit_g_clear_integer_repair : unitGClearIntegerRepairTarget :=
  unitGClearIntegerRepairTarget_holds

/-- Exact expanded primitive consumer; O/E/F and actual integer repair/mixed
incidence are produced internally from the stated original geometric feeds. -/
theorem actual_unit_g_clear_integer_repair_literal :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ) (_hC : IsCompact C) (_hg : ContinuousOn g C)
    (hc : ContMDiff IPlane JFour ∞ cap)
    (_himm : ∀ z∈disk,Injective (mfderiv IPlane JFour cap z))
    (_oldHint : ∀ z∈disk,JFour.IsInteriorPoint (cap z))
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (_hU : ∀ x∈U,JFour.IsInteriorPoint x) (caller : ℝ)
    (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma),
    IsOpen U → cap (theta0 : ℂ)∈U → cap (theta0 : ℂ)∉g '' C →
    0<caller → 0<a →
    (∀ z : ℂ,|‖z‖-1|<a → cap z=c (z,beta)) →
    (∀ u : Circle,((u : ℂ),beta)∈c.source) →
    Nonempty (UnitGClearIntegerRepairData M Dold g C theta0 a U caller) := actual_unit_g_clear_integer_repair

end Poincare4D.ActualUnitGClearIntegerRepair
#print axioms Poincare4D.ActualUnitGClearIntegerRepair.actual_unit_g_clear_integer_repair
