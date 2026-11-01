import RepairedFiniteMain
import UnitCommonOrientationTarget
import SmoothCoordinatesTarget
import GlobalPlumbingTarget
import PlumbingPastingUniform
import FinitePlumbingRoomsConsumer
import IsolatedDoublePointTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRepairedCapPrescribedSeedCompatibility
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalSameCapBoundaryFrame
open ActualIntegerFramingObstruction ActualUnitCapSelfPairPreservation
open ActualRepairedCapNativeLedger ActualRepairedCapFinitePlumbing
open ActualOriginalFiniteSelfPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalIsolatedMixedPlumbing OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualFinitePlumbingRooms
open ActualSmoothNormalTrivialization

/-- Given genuine smooth quotient/ambient-frame data, integrate exactly its
actual frame to an immersed positive-radius physical seed. No frame is reselected. -/
def givenSmoothCoordinatesFreeSeedTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (_hS : IsCompact S) (B : SmoothNormalCoordinateData d hd S),
    ∃ F : FreeImmersion d S,F.v=B.frame ∧ F.Omega⊆(B.room.omega : Set ℂ)

/-- Strong selected-data raw: SAME repaired R/F/L, SAME selected Q/self cells,
physical labels and chart/radius, plus the actual Match normal seed. Final H's
whole-foot vertical jet is deliberately not claimed to equal that free seed. -/
def repairedSelectedSeedCompatibilityTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ) (hc : ContMDiff IPlane JFour ∞ cap)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (beta : ℂ)
    (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (theta0 : Circle) (a : ℝ) (U : Set X) (caller : ℝ)
    (R : UnitSelfGClearRepairData M Dold g C theta0 a U caller),
    NativeCapLedger cap g C →
    ∀ (m : ℤ) (D : RepairedFinitePlumbingData R m),
    let f := (R.repaired.F.L m).capNew
    let B := (R.repaired.F.Match m).integer.coordinates
    let SF := D.selfFamily
    ∃ (P : IsolatedDoublePointPacket f disk)
      (e : P.representatives ≃ SelfCenters f disk)
      (G : CompatiblePlumbingData f disk P),
      G.jets.free.v=B.frame ∧
      G.jets.free.Omega⊆(B.room.omega : Set ℂ) ∧
      (∀ i : P.representatives,
        (e i).val=f i.val.val.1 ∧
        i.val.val.1=SF.leftPoint (e i) ∧ i.val.val.2=SF.rightPoint (e i)) ∧
      (∀ i : P.representatives,
        (P.normal_form i).chart=((SF.localData (e i)).localData.plumbing.normalForm).chart ∧
        (P.normal_form i).radius=((SF.localData (e i)).localData.plumbing.normalForm).radius) ∧
      (∀ i : P.representatives,P.target i⊆selfCell (SF.localData (e i))) ∧
      (∀ i : P.representatives,
        closedRoom P i G.jets.rooms.radius⊆selfCell (SF.localData (e i))) ∧
      (∀ i : P.representatives,
        Disjoint (P.target i)
          (⋃ p : MixedPairs f g disk C,mixedCell (D.Q.localData p)))
end Poincare4D.ActualRepairedCapPrescribedSeedCompatibility
#print axioms Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.givenSmoothCoordinatesFreeSeedTarget
#print axioms Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.repairedSelectedSeedCompatibilityTarget
