import ProtectedMarkedWholeCutMain
import SameGMarkedRadialGaugeMain
import NormalDiskRoundMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualProtectedRoundMarkedWholeCut
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualSameGProtectedAmbientCollar
open ActualSameGNormalDiskRounding ActualSameGInverseNormalDiskControl
open ActualUnitCapWholeOuterMark ActualOriginalFiniteSourceFootNormalization
open ActualRealizedPlumbingCut ActualWholeFiniteCutComparison ActualPlumbingCutPresentation
open ActualProtectedMarkedWholeCut ActualSameGMarkedRadialGauge ActualContinuousNormalDiskRounding

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}

def combinedAmbient {Dov : SameGMarkedOverlap cap g C P G c β a S R U}
    (B : ProtectedAmbientCollar Dov) (W : SameGMarkedRadialGauge Dov) (t : ℝ) : X ≃ₜ X :=
  (B.H t).toHomeomorph.trans (W.J t)

/-- Exactly the prior per-caller actual anisotropic-cut callback. -/
def ParentMarkedCutSupply (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (B : ProtectedAmbientCollar Dov) (n : ℕ) (κ : P.representatives ≃ Fin n)
    (sign : Fin n → Bool) : Prop :=
  ∀ rmax : ℝ,0<rmax → ∃ (aCut rCut : ℝ) (haCut : CutRadius G aCut),
    0<rCut ∧ rCut<min rmax G.rho ∧ rCut/2<aCut ∧
    ∃ Rc : RealizedCut G aCut rCut haCut,
      Nonempty (ProtectedMarkedWholeCutData Dov B n κ sign aCut rCut haCut Rc)

/-- Whole round IMAGE, retaining literal inverse-normal radial angular marking.
The inherited parent data, comparison, chi and all old fields are unchanged. -/
structure ProtectedRoundMarkedWholeCutData
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (B : ProtectedAmbientCollar Dov) (W : SameGMarkedRadialGauge Dov)
    (n : ℕ) (κ : P.representatives ≃ Fin n) (sign : Fin n → Bool)
    (aCut rCut : ℝ) (haCut : CutRadius G aCut)
    (Rc : RealizedCut G aCut rCut haCut)
    extends ProtectedMarkedWholeCutData Dov B n κ sign aCut rCut haCut Rc where
  inverse_into_gauge : ∀ (theta : Circle) (w : closedBall (0:ℂ) (rCut/2)),
    (circleNormalBlock Dov theta).inverse w.val∈closedBall (0:ℂ) W.sigma
  joint_forward : Continuous (fun p : ℝ × X => combinedAmbient B W p.1 p.2)
  joint_inverse : Continuous (fun p : ℝ × X => (combinedAmbient B W p.1).symm p.2)
  common_support_compact : IsCompact (B.support∪W.support)
  common_support_in_U : B.support∪W.support⊆U
  outside_common_support : ∀ t x,x∉B.support∪W.support →
    combinedAmbient B W t x=x ∧ (combinedAmbient B W t).symm x=x
  fixed_cap : ∀ t x,x∈disk → combinedAmbient B W t (cap x)=cap x ∧
    (combinedAmbient B W t).symm (cap x)=cap x
  fixed_g : ∀ t y,y∈C → combinedAmbient B W t (g y)=g y ∧
    (combinedAmbient B W t).symm (g y)=g y
  combined_closed : ∀ t : ℝ,IsClosedEmbedding
    (fun q => combinedAmbient B W t (realizedMap Rc comparison.equiv q))
  combined_in_U : ∀ t : ℝ,
    range (fun q => combinedAmbient B W t (realizedMap Rc comparison.equiv q))⊆U
  combined_initial : ∀ q,
    combinedAmbient B W 0 (realizedMap Rc comparison.equiv q)=realizedMap Rc comparison.equiv q
  parameter : Circle × closedBall (0:ℂ) (rCut/2) ≃ₜ Circle × closedBall (0:ℂ) (rCut/2)
  parameter_fst : ∀ p,(parameter p).1=p.1
  parameter_snd : ∀ p,((parameter p).2:ℂ)=
    radialRound (circleNormalBlock Dov p.1).inverse p.2.val
  outer_round : ∀ (theta : Circle) (w : closedBall (0:ℂ) (rCut/2)),
    combinedAmbient B W 1 (realizedMap Rc comparison.equiv
      (FiniteKinkPlumbing.outerMark sign (reflectedStandardOuter n χ normal_radius theta w)))=
      markedBoundaryPhysical c β (theta.val,radialRound (circleNormalBlock Dov theta).inverse w.val)
  outer_range : range (fun p : Circle × closedBall (0:ℂ) (rCut/2) =>
    combinedAmbient B W 1 (realizedMap Rc comparison.equiv
      (FiniteKinkPlumbing.outerMark sign (reflectedStandardOuter n χ normal_radius p.1 p.2))))=
    range (markedBoundaryClosedMap c β rCut)

def protectedRoundMarkedWholeCutFactoryTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (B : ProtectedAmbientCollar Dov) (W : SameGMarkedRadialGauge Dov)
    (n : ℕ) (κ : P.representatives ≃ Fin n) (sign : Fin n → Bool),
    ParentMarkedCutSupply Dov B n κ sign → ∀ rmax : ℝ,0<rmax →
    ∃ (aCut rCut : ℝ) (haCut : CutRadius G aCut),
      0<rCut ∧ rCut<min rmax G.rho ∧ rCut/2<aCut ∧
      ∃ Rc : RealizedCut G aCut rCut haCut,
        Nonempty (ProtectedRoundMarkedWholeCutData Dov B W n κ sign aCut rCut haCut Rc)

def protectedRoundMarkedWholeCutTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (B : ProtectedAmbientCollar Dov)
    (n : ℕ) (κ : P.representatives ≃ Fin n) (sign : Fin n → Bool),
    ParentMarkedCutSupply Dov B n κ sign →
    ∃ W : SameGMarkedRadialGauge Dov,∀ rmax : ℝ,0<rmax →
    ∃ (aCut rCut : ℝ) (haCut : CutRadius G aCut),
      0<rCut ∧ rCut<min rmax G.rho ∧ rCut/2<aCut ∧
      ∃ Rc : RealizedCut G aCut rCut haCut,
        Nonempty (ProtectedRoundMarkedWholeCutData Dov B W n κ sign aCut rCut haCut Rc)

end Poincare4D.ActualProtectedRoundMarkedWholeCut
#print axioms Poincare4D.ActualProtectedRoundMarkedWholeCut.protectedRoundMarkedWholeCutFactoryTarget
#print axioms Poincare4D.ActualProtectedRoundMarkedWholeCut.protectedRoundMarkedWholeCutTarget
