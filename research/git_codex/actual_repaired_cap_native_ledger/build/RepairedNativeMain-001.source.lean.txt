import RepairedNativeCore
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRepairedCapNativeLedger
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open ActualOriginalBoundarySelfCleaning ActualOriginalMixedTransversality
open ActualDoublePointNormalForm ActualOriginalIsolatedMixedPlumbing
open ActualUnitCapSelfPairPreservation ActualOriginalSameCapBoundaryFrame
open ActualIntegerFramingObstruction ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

theorem actual_repaired_cap_native_ledger : repairedNativeLedgerChosenTarget := repairedNativeLedgerChosenTarget_holds

theorem actual_repaired_cap_native_ledger_literal :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ) (hc : ContMDiff IPlane JFour ∞ cap)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (beta : ℂ)
    (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (theta0 : Circle) (a : ℝ) (U : Set X) (caller : ℝ)
    (R : UnitSelfGClearRepairData M Dold g C theta0 a U caller),
    NativeCapLedger cap g C → ∀ m : ℤ,RepairedNativeLedger R m := actual_repaired_cap_native_ledger

theorem actual_repaired_cap_native_ledger_primitive : repairedNativeLedgerPrimitiveTarget := repairedNativeLedgerPrimitiveTarget_holds

theorem actual_repaired_cap_native_ledger_primitive_literal :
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
    (∀ u : Circle,((u : ℂ),beta)∈c.source) → NativeCapLedger cap g C →
    ∃ R : UnitSelfGClearRepairData M Dold g C theta0 a U caller,
      ∀ m : ℤ,RepairedNativeLedger R m := actual_repaired_cap_native_ledger_primitive

end Poincare4D.ActualRepairedCapNativeLedger
#print axioms Poincare4D.ActualRepairedCapNativeLedger.actual_repaired_cap_native_ledger
#print axioms Poincare4D.ActualRepairedCapNativeLedger.actual_repaired_cap_native_ledger_primitive
