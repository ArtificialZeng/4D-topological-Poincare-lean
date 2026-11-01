import UnitSelfRepair
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapSelfPairPreservation
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitPolarTwistPatch ActualUnitCapIntegerInsertion
open ActualIntegerFrequencyTwistPatch ActualGlobalBoundaryTwistInsertion
open ActualOriginalSameCapBoundaryFrame ActualIntegerFramingObstruction
open ActualUnitGClearIntegerRepair ActualUnitCapGClearMixedTransfer
open ActualUnitCapCommonOrientation ActualUnitCapRelativeIntegerChange


theorem actual_unit_self_model_zero : unitSelfModelZeroTarget := unitSelfModelZeroTarget_holds

theorem actual_unit_self_model_zero_literal :
  ∀ (m : ℤ) (q : ActualBoundaryTwistStrip.Plane),
    multiPatch m q 1=0 → multiPatch m q 3=0 →
      multiPatch m q=ClosedBoundaryTwistPatch.straightBaseline q := actual_unit_self_model_zero

theorem actual_unit_self_collar_room : unitSelfCollarRoomTarget := unitSelfCollarRoomTarget_holds

theorem actual_unit_self_collar_room_literal :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (_hc : ContinuousOn cap disk)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X),
    0<a → IsOpen U → cap (theta0 : ℂ)∈U → ((theta0 : ℂ),beta)∈c.source →
    (∀ z∈disk,cap z=cap (theta0 : ℂ) → z=(theta0 : ℂ)) →
      Nonempty (UnitSelfIsolationRoom cap c theta0 beta a U) := actual_unit_self_collar_room

theorem actual_chosen_unit_cap_self_pairs : unitSelfPairChosenTarget := unitSelfPairChosenTarget_holds

theorem actual_chosen_unit_cap_self_pairs_literal :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (O : Set X)
    (E : PolarRoom cap c theta0 beta a O) (m : ℤ) (caller : ℝ)
    (L : UnitCapIntegerInsertionData E m caller),
    (∀ z : ℂ,|‖z‖-1|<a → cap z=c (z,beta)) →
    SourceCollarIsolated cap c beta a O → Nonempty (UnitCapSelfPairData L) := actual_chosen_unit_cap_self_pairs

theorem actual_unit_self_g_clear_integer_repair : unitSelfGClearRepairTarget := unitSelfGClearRepairTarget_holds

theorem actual_unit_self_g_clear_integer_repair_literal :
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
    (∀ z∈disk,cap z=cap (theta0 : ℂ) → z=(theta0 : ℂ)) →
      Nonempty (UnitSelfGClearRepairData M Dold g C theta0 a U caller) := actual_unit_self_g_clear_integer_repair

end Poincare4D.ActualUnitCapSelfPairPreservation
#print axioms Poincare4D.ActualUnitCapSelfPairPreservation.actual_unit_self_model_zero
#print axioms Poincare4D.ActualUnitCapSelfPairPreservation.actual_unit_self_collar_room
#print axioms Poincare4D.ActualUnitCapSelfPairPreservation.actual_chosen_unit_cap_self_pairs
#print axioms Poincare4D.ActualUnitCapSelfPairPreservation.actual_unit_self_g_clear_integer_repair
