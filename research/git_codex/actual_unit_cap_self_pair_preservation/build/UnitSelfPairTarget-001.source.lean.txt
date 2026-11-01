import UnitGClearRepairMain
import UnitPolarCoordinates
import FrequencyGeometry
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

def unitSelfModelZeroTarget : Prop :=
  ∀ (m : ℤ) (q : ActualBoundaryTwistStrip.Plane),
    multiPatch m q 1=0 → multiPatch m q 3=0 →
      multiPatch m q=ClosedBoundaryTwistPatch.straightBaseline q

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

def SourceCollarIsolated (cap : ℂ → X)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (beta : ℂ) (a : ℝ) (O : Set X) : Prop :=
  ∀ z∈disk,cap z∈O → |‖z‖-1|<a ∧ (z,beta)∈c.source

/-- Real ambient room from compact remaining source, not collar InjOn. -/
structure UnitSelfIsolationRoom (cap : ℂ → X)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X) where
  U0 : Set X
  open_U0 : IsOpen U0
  subset_U : U0⊆U
  contains_anchor : cap (theta0 : ℂ)∈U0
  source_isolated : SourceCollarIsolated cap c beta a U0

/-- Actual complete ordered self source-pairs and equality germs for SAME L.
No full oldReady/free/canonical normal2disk data is copied to capNew. -/
structure UnitCapSelfPairData {cap : ℂ → X}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
    {theta0 : Circle} {beta : ℂ} {a : ℝ} {O : Set X}
    {E : PolarRoom cap c theta0 beta a O} {m : ℤ} {caller : ℝ}
    (L : UnitCapIntegerInsertionData E m caller) where
  relation : ∀ x∈disk,∀ y∈disk,x≠y → (L.capNew x=L.capNew y ↔ cap x=cap y)
  source_pairs :
    {p : ℂ × ℂ | p.1∈disk ∧ p.2∈disk ∧ p.1≠p.2 ∧ L.capNew p.1=L.capNew p.2}=
      {p : ℂ × ℂ | p.1∈disk ∧ p.2∈disk ∧ p.1≠p.2 ∧ cap p.1=cap p.2}
  germs : ∀ x∈disk,∀ y∈disk,x≠y →
    (cap x=cap y ∨ L.capNew x=L.capNew y) →
      (L.capNew=ᶠ[𝓝 x] cap) ∧ (L.capNew=ᶠ[𝓝 y] cap)
  actual_point_equalities : ∀ x∈disk,∀ y∈disk,x≠y →
    (cap x=cap y ∨ L.capNew x=L.capNew y) → L.capNew x=cap x ∧ L.capNew y=cap y
  native_derivatives : ∀ x∈disk,∀ y∈disk,x≠y →
    (cap x=cap y ∨ L.capNew x=L.capNew y) →
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour L.capNew x)=
        (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour cap x) ∧
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour L.capNew y)=
        (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour cap y)

def unitSelfCollarRoomTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (_hc : ContinuousOn cap disk)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X),
    0<a → IsOpen U → cap (theta0 : ℂ)∈U → ((theta0 : ℂ),beta)∈c.source →
    (∀ z∈disk,cap z=cap (theta0 : ℂ) → z=(theta0 : ℂ)) →
      Nonempty (UnitSelfIsolationRoom cap c theta0 beta a U)

def unitSelfPairChosenTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (O : Set X)
    (E : PolarRoom cap c theta0 beta a O) (m : ℤ) (caller : ℝ)
    (L : UnitCapIntegerInsertionData E m caller),
    (∀ z : ℂ,|‖z‖-1|<a → cap z=c (z,beta)) →
    SourceCollarIsolated cap c beta a O → Nonempty (UnitCapSelfPairData L)

structure UnitSelfGClearRepairData {cap : ℂ → X}
    {hc : ContMDiff IPlane JFour ∞ cap}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {beta : ℂ}
    (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (g : ℂ → X) (C : Set ℂ) (theta0 : Circle) (a : ℝ) (U : Set X) (caller : ℝ) where
  room : UnitSelfIsolationRoom cap c theta0 beta a U
  repaired : UnitGClearIntegerRepairData M Dold g C theta0 a room.U0 caller
  all_self : ∀ m : ℤ,UnitCapSelfPairData (repaired.F.L m)

def unitSelfGClearRepairTarget : Prop :=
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
      Nonempty (UnitSelfGClearRepairData M Dold g C theta0 a U caller)
end Poincare4D.ActualUnitCapSelfPairPreservation
#print axioms Poincare4D.ActualUnitCapSelfPairPreservation.unitSelfModelZeroTarget
#print axioms Poincare4D.ActualUnitCapSelfPairPreservation.unitSelfCollarRoomTarget
#print axioms Poincare4D.ActualUnitCapSelfPairPreservation.unitSelfPairChosenTarget
#print axioms Poincare4D.ActualUnitCapSelfPairPreservation.unitSelfGClearRepairTarget
