import RepairedFiniteCore
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRepairedCapFinitePlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualOriginalSameCapBoundaryFrame
open ActualIntegerFramingObstruction ActualUnitCapSelfPairPreservation ActualRepairedCapNativeLedger
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalBoundarySelfCleaning
open ActualOriginalInteriorSelfPlumbing ActualOriginalFiniteSelfPlumbing
theorem actual_repaired_cap_finite_plumbing : repairedFinitePlumbingChosenTarget := repairedFinitePlumbingChosenTarget_holds

theorem actual_repaired_cap_finite_plumbing_literal :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ) (hc : ContMDiff IPlane JFour ∞ cap)
    (_hg : ContMDiff IPlane JFour ∞ g) (_hC : IsCompact C)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (beta : ℂ)
    (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (theta0 : Circle) (a : ℝ) (U : Set X) (caller : ℝ)
    (R : UnitSelfGClearRepairData M Dold g C theta0 a U caller),
    NativeCapLedger cap g C →
    (∀ z∈disk,JFour.IsInteriorPoint (cap z)) →
    (∀ p∈U,JFour.IsInteriorPoint p) →
    (∀ x∈disk,∀ y∈C,cap x=g y → x∈interior disk ∧ y∈interior C) →
    ∀ m : ℤ,Nonempty (RepairedFinitePlumbingData R m) := actual_repaired_cap_finite_plumbing

theorem actual_repaired_cap_finite_plumbing_primitive : repairedFinitePlumbingPrimitiveTarget := repairedFinitePlumbingPrimitiveTarget_holds

theorem actual_repaired_cap_finite_plumbing_primitive_literal :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ) (_hC : IsCompact C)
    (_hg : ContMDiff IPlane JFour ∞ g) (hc : ContMDiff IPlane JFour ∞ cap)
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
    (∀ u : Circle,((u : ℂ),beta)∈c.source) → NativeCapLedger cap g C →
    (∀ x∈disk,∀ y∈C,cap x=g y → x∈interior disk ∧ y∈interior C) →
    ∃ R : UnitSelfGClearRepairData M Dold g C theta0 a U caller,
      ∀ m : ℤ,RepairedNativeLedger R m ∧ Nonempty (RepairedFinitePlumbingData R m) := actual_repaired_cap_finite_plumbing_primitive

end Poincare4D.ActualRepairedCapFinitePlumbing
#print axioms Poincare4D.ActualRepairedCapFinitePlumbing.actual_repaired_cap_finite_plumbing
#print axioms Poincare4D.ActualRepairedCapFinitePlumbing.actual_repaired_cap_finite_plumbing_primitive
