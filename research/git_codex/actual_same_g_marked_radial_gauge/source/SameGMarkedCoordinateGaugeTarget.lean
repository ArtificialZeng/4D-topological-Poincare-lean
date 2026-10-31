import SameGMarkedRadialGaugeTarget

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

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}

/-- Actual global coordinate homeomorphisms with support in the SAME marked
domain. The physical consumer derives all relative geometry from this output. -/
structure MarkedCoordinateRadialGauge
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U) where
  sigma : ℝ
  sigma_pos : 0<sigma
  sigma_lt : sigma<Dov.placed.placed.child.radius
  Phi : ℝ → (ℂ × ℂ) ≃ₜ (ℂ × ℂ)
  joint_forward : Continuous (fun p : ℝ × (ℂ × ℂ) => Phi p.1 p.2)
  joint_inverse : Continuous (fun p : ℝ × (ℂ × ℂ) => (Phi p.1).symm p.2)
  initial : Phi 0=Homeomorph.refl (ℂ × ℂ)
  support : Set (ℂ × ℂ)
  support_compact : IsCompact support
  support_in_marked : support⊆oldMarkedDomain Dov
  outside_support : ∀ (t : ℝ) (p : ℂ × ℂ),p∉support → Phi t p=p
  fixed_zero : ∀ (t : ℝ) (z : ℂ),Phi t (z,0)=(z,0)
  domain_valid : ∀ (t : ℝ),t∈Icc (0:ℝ) 1 →
    ∀ (theta : Circle) (v : ℂ),v∈closedBall (0:ℂ) sigma →
    (theta.val,v)∈oldMarkedDomain Dov ∧
      (theta.val,normalGaugeVector Dov t theta v)∈oldMarkedDomain Dov
  tracking : ∀ (t : ℝ),t∈Icc (0:ℝ) 1 →
    ∀ (theta : Circle) (v : ℂ),v∈closedBall (0:ℂ) sigma →
    Phi t (theta.val,v)=(theta.val,normalGaugeVector Dov t theta v)

def markedCoordinateRadialGaugeTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U),
    Nonempty (MarkedCoordinateRadialGauge Dov)

end Poincare4D.ActualSameGMarkedRadialGauge
