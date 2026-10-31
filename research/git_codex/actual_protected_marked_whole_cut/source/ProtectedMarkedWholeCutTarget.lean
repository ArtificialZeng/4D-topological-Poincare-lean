import OriginalProtectedAmbientConsumer
import InverseNormalDiskTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualProtectedMarkedWholeCut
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

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- This is exactly the existing original whole-outer callback. A later
original-only consumer supplies it from the unchanged selected ledger. -/
def WholeOuterCutSupply (cap : ℂ → X) (P : IsolatedDoublePointPacket cap disk)
    (G : CompatiblePlumbingData cap disk P) (U : Set X)
    (n : ℕ) (κ : P.representatives ≃ Fin n) (sign : Fin n → Bool) : Prop :=
  ∀ rmax : ℝ, 0<rmax → ∃ (aCut rCut : ℝ) (haCut : CutRadius G aCut),
    0<rCut ∧ rCut<min rmax G.rho ∧ rCut/2<aCut ∧
    ∃ Rc : RealizedCut G aCut rCut haCut, range Rc.realization⊆U ∧
      Nonempty (UnitWholeOuterMarkData cap P G aCut rCut haCut n κ sign Rc)

variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}

/-- The ENTIRE same physical cut is transported, with exact anisotropic
prescribed marking. No claim identifies A^-1(w) with a round or radial w. -/
structure ProtectedMarkedWholeCutData
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (B : ProtectedAmbientCollar Dov)
    (n : ℕ) (κ : P.representatives ≃ Fin n) (sign : Fin n → Bool)
    (aCut rCut : ℝ) (haCut : CutRadius G aCut)
    (Rc : RealizedCut G aCut rCut haCut)
    extends UnitWholeOuterMarkData cap P G aCut rCut haCut n κ sign Rc where
  original_in_U : range Rc.realization⊆U
  inverse_into : ∀ (theta : Circle) (w : closedBall (0:ℂ) (rCut/2)),
    (circleNormalBlock Dov theta).inverse w.val∈closedBall (0:ℂ) B.sigma
  transported_closed : ∀ t : ℝ, IsClosedEmbedding
    (fun q => B.H t (realizedMap Rc comparison.equiv q))
  transported_in_U : ∀ t : ℝ,
    range (fun q => B.H t (realizedMap Rc comparison.equiv q))⊆U
  initial : ∀ q, B.H 0 (realizedMap Rc comparison.equiv q)=realizedMap Rc comparison.equiv q
  outer_marked : ∀ (theta : Circle) (w : closedBall (0:ℂ) (rCut/2)),
    B.H 1 (realizedMap Rc comparison.equiv
      (FiniteKinkPlumbing.outerMark sign (reflectedStandardOuter n χ normal_radius theta w)))=
      markedBoundaryPhysical c β (theta.val,(circleNormalBlock Dov theta).inverse w.val)

def protectedMarkedWholeCutFactoryTarget : Prop :=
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
    WholeOuterCutSupply cap P G U n κ sign → ∀ rmax : ℝ, 0<rmax →
    ∃ (aCut rCut : ℝ) (haCut : CutRadius G aCut),
      0<rCut ∧ rCut<min rmax G.rho ∧ rCut/2<aCut ∧
      ∃ Rc : RealizedCut G aCut rCut haCut,
        Nonempty (ProtectedMarkedWholeCutData Dov B n κ sign aCut rCut haCut Rc)

def protectedMarkedWholeCutTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (_hfree : G.jets.free.H=G.H)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (n : ℕ) (κ : P.representatives ≃ Fin n) (sign : Fin n → Bool),
    WholeOuterCutSupply cap P G U n κ sign →
    ∃ B : ProtectedAmbientCollar Dov, ∀ rmax : ℝ, 0<rmax →
    ∃ (aCut rCut : ℝ) (haCut : CutRadius G aCut),
      0<rCut ∧ rCut<min rmax G.rho ∧ rCut/2<aCut ∧
      ∃ Rc : RealizedCut G aCut rCut haCut,
        Nonempty (ProtectedMarkedWholeCutData Dov B n κ sign aCut rCut haCut Rc)

end Poincare4D.ActualProtectedMarkedWholeCut
