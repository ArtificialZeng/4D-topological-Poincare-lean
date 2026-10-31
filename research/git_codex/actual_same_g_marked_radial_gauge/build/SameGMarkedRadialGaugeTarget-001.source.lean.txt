import ProtectedAmbientMain
import InverseNormalDiskCore
import Mathlib.Topology.UrysohnsLemma

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGMarkedRadialGauge
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualSameGProtectedAmbientCollar
open ActualSameGNormalDiskRounding ActualSameGInverseNormalDiskControl

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}

/-- Actual base localization, including real separation from the phase singularity. -/
structure MarkedGaugeBaseData (Dov : SameGMarkedOverlap cap g C P G c β a S R U) where
  bump : C(ℂ,ℝ)
  one : ∀ theta : Circle,bump theta.val=1
  bounds : ∀ z : ℂ,bump z∈Icc (0:ℝ) 1
  compact : IsCompact (tsupport bump)
  support_in_base : tsupport bump ⊆ markedBoundaryAnnulus Dov.placed.placed.child.delta \ {0}

def normalGaugeVector (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (t : ℝ) (theta : Circle) (v : ℂ) : ℂ :=
  ((1-t)+t*(‖circleNormalBlock Dov theta v‖/‖v‖)) • v

/-- TOP radial shape correction on the same marked chart. Angular normal
transport remains explicit; no smoothness at normal zero is asserted. -/
structure SameGMarkedRadialGauge
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U) where
  sigma : ℝ
  sigma_pos : 0<sigma
  sigma_lt : sigma<Dov.placed.placed.child.radius
  J : ℝ → X ≃ₜ X
  joint_forward : Continuous (fun p : ℝ × X => J p.1 p.2)
  joint_inverse : Continuous (fun p : ℝ × X => (J p.1).symm p.2)
  initial : J 0=Homeomorph.refl X
  support : Set X
  support_compact : IsCompact support
  support_in_marked : support⊆protectedPhysical Dov
  support_in_U : support⊆U
  outside_support : ∀ t : ℝ,EqOn (J t) id supportᶜ ∧ EqOn (J t).symm id supportᶜ
  fixed_cap : ∀ (t : ℝ) (x : ℂ),x∈disk → J t (cap x)=cap x
  inverse_fixed_cap : ∀ (t : ℝ) (x : ℂ),x∈disk → (J t).symm (cap x)=cap x
  fixed_g : ∀ (t : ℝ) (y : ℂ),y∈C → J t (g y)=g y
  inverse_fixed_g : ∀ (t : ℝ) (y : ℂ),y∈C → (J t).symm (g y)=g y
  domain_valid : ∀ (t : ℝ),t∈Icc (0:ℝ) 1 →
    ∀ (theta : Circle) (v : ℂ),v∈closedBall (0:ℂ) sigma →
    (theta.val,v)∈oldMarkedDomain Dov ∧
      (theta.val,normalGaugeVector Dov t theta v)∈oldMarkedDomain Dov
  tracking : ∀ (t : ℝ),t∈Icc (0:ℝ) 1 →
    ∀ (theta : Circle) (v : ℂ),v∈closedBall (0:ℂ) sigma →
    J t (markedBoundaryPhysical c β (theta.val,v))=
      markedBoundaryPhysical c β (theta.val,normalGaugeVector Dov t theta v)
  terminal : ∀ (theta : Circle) (v : ℂ),v∈closedBall (0:ℂ) sigma →
    J 1 (markedBoundaryPhysical c β (theta.val,v))=
      markedBoundaryPhysical c β
        (theta.val,(‖circleNormalBlock Dov theta v‖/‖v‖) • v)

def markedGaugeBaseTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U), Nonempty (MarkedGaugeBaseData Dov)

def normalGaugeBoundsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U),
    ∃ m M : ℝ,0<m ∧ m≤M ∧
      (∀ theta u : Circle,m≤‖circleNormalBlock Dov theta u.val‖ ∧
        ‖circleNormalBlock Dov theta u.val‖≤M) ∧
      Continuous (fun p : Circle × Circle => ‖circleNormalBlock Dov p.1 p.2.val‖)

def sameGMarkedRadialGaugeTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U), Nonempty (SameGMarkedRadialGauge Dov)

end Poincare4D.ActualSameGMarkedRadialGauge
