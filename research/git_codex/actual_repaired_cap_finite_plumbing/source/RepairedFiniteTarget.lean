import RepairedNativeMain
import IsolatedMixedPlumbingCore
import FiniteMixedPlumbingCore
import ClosedMixedPairCore
import FixedBoundaryEnrichment
import InteriorSelfPlumbingCore
import FiniteSelfPhysicalCore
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
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- SAME returned repaired cap, SAME g/source sets and SAME actual mixed Q.
No successful chart/room/family/recognition is accepted as a construction input. -/
structure RepairedFinitePlumbingData {cap g : ℂ → X} {C : Set ℂ}
    {hc : ContMDiff IPlane JFour ∞ cap}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {beta : ℂ}
    {M : MarkedBoundaryFrame cap c beta}
    {Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma}
    {theta0 : Circle} {a : ℝ} {U : Set X} {caller : ℝ}
    (R : UnitSelfGClearRepairData M Dold g C theta0 a U caller) (m : ℤ) where
  Q : FiniteMixedPlumbingFamily (R.repaired.F.L m).capNew g disk C
  recognition : ∀ p : MixedPairs (R.repaired.F.L m).capNew g disk C,
    ClosedMixedPairRecognition (Q.localData p)
  full_self : FullSelfPlumbingOn (R.repaired.F.L m).capNew disk
  selfFamily : FiniteSelfPlumbingFamily (R.repaired.F.L m).capNew g disk C Q

/-- Chosen SAME-R raw internally supplies native ledger and real new interior
obligations. The mixed source-interior premise is honestly OLD cap geometry. -/
def repairedFinitePlumbingChosenTarget : Prop :=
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
    ∀ m : ℤ,Nonempty (RepairedFinitePlumbingData R m)

/-- Primitive old feeds only: real parent repair and actual ledger are supplied
internally. OLD BoundarySelfClean discharges unique anchor through the parent. -/
def repairedFinitePlumbingPrimitiveTarget : Prop :=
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
      ∀ m : ℤ,RepairedNativeLedger R m ∧ Nonempty (RepairedFinitePlumbingData R m)
end Poincare4D.ActualRepairedCapFinitePlumbing
#print axioms Poincare4D.ActualRepairedCapFinitePlumbing.repairedFinitePlumbingChosenTarget
#print axioms Poincare4D.ActualRepairedCapFinitePlumbing.repairedFinitePlumbingPrimitiveTarget
