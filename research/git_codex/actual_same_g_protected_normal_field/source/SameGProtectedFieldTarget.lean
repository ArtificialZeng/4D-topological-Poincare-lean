import NormalGermFootMain
import ProtectedNormalFieldMain
import ProtectedBoundarySeedTarget
import ActualVariableEulerMain
import GammaComplementMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGProtectedNormalField
open Set Function Metric Topology
open scoped Manifold ContDiff BigOperators
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualSameGProtectedAmbientCollar
open ActualIntegerFramingObstruction ActualOriginalNormalGermFootInputs
open ActualProtectedBoundaryNormalSeed ActualRelativeProtectedNormalField
open ActualSameGGlobalPushOff ActualSameGGlobalSignedPushOff ActualSameGPushOffNativeSign
open ActualSameGVariablePushOffCollisions ActualSameGVariableFieldEuler ActualBoundaryIntegerDegreeBridge
open ActualPrescribedGammaComplementHomotopy

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {beta : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c beta a}
  {R : MarkedBoundaryRefinement cap g C c beta a S} {U : Set X}

/-- The field, radius, delta, finite regular zeros and actual Euler/path are
all outputs on SAME G/GD/Dov/B. No successful seed or field is an input. -/
structure SameGProtectedNormalFieldData
    (Dov : SameGMarkedOverlap cap g C P G c beta a S R U)
    (B : ProtectedAmbientCollar Dov) (M : MarkedBoundaryFrame cap c beta)
    (D : NormalizedMarkedComparison cap P G c beta M) (GD : SameGGlobalPushOffData G) where
  gamma : GammaComplementHomotopyData Dov B M D
  seed : ProtectedBoundarySeed (wholeSourceFeet G) (normalGerm Dov) (GD.epsilon/2) gamma.radius
  h : ℂ → ℂ
  smooth : ContDiff ℝ ∞ h
  protected_trace : EqOn h seed.h0 (wholeSourceFeet G ∪ sphere (0 : ℂ) 1)
  seed_close : ∀ z,dist (h z) (seed.h0 z)<GD.epsilon/4
  small : ∀ z,‖h z‖<GD.epsilon
  feet : EqOn h (fun _ => seed.delta) (wholeSourceFeet G)
  constraints : VariableFieldConstraints GD h seed.delta
  boundary : ∀ theta : Circle,h (theta : ℂ)=seed.r • (D.reading theta).val
  boundary_nonzero : ∀ z∈sphere (0 : ℂ) 1,h z≠0
  regular : ∀ z∈zeroSource disk h,LinearMap.det (fderiv ℝ h z).toLinearMap≠0
  finite_zeros : (zeroSource disk h).Finite
  radius_lt_B : seed.r<B.sigma
  euler : ActualVariableFieldEulerData GD h seed.delta smooth boundary_nonzero
  boundary_integer : integerWinding (boundaryLoop zero_lt_one smooth.continuous.continuousOn
    boundary_nonzero)=D.integer.value
  actual_total : actualVariableHitTotal G h=D.integer.value+
    (letI : Fintype P.representatives := P.representatives_finite.fintype
     2 * ∑ i : P.representatives,originalNativeTag G i)
  path : C(unitInterval × Circle,protectedComplement cap g C U)
  initial : ∀ theta : Circle,(path (0,theta)).val=G.H ((theta : ℂ),h theta)
  terminal : ∀ theta : Circle,(path (1,theta)).val=
    markedBoundaryPhysical c beta ((theta : ℂ),seed.r • (1 : ℂ))
  ambient : ∀ q : unitInterval × Circle,(path q).val=
    B.H (q.1 : ℝ) (G.H ((q.2 : ℂ),h q.2))

/-- Actual generic original-overlap assembly; GD and B are preserved. There is
no global field, finite/regular zero, seed, mask or Euler success input. -/
def sameGProtectedNormalFieldTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (_hc : ContMDiff IPlane JFour ∞ cap) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (_hfree : G.jets.free.H=G.H) (_oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (beta : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c beta a)
    (R : MarkedBoundaryRefinement cap g C c beta a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c beta a S R U)
    (B : ProtectedAmbientCollar Dov) (M : MarkedBoundaryFrame cap c beta)
    (D : NormalizedMarkedComparison cap P G c beta M) (GD : SameGGlobalPushOffData G),
    Nonempty (SameGProtectedNormalFieldData Dov B M D GD)
end Poincare4D.ActualSameGProtectedNormalField
#print axioms Poincare4D.ActualSameGProtectedNormalField.sameGProtectedNormalFieldTarget
