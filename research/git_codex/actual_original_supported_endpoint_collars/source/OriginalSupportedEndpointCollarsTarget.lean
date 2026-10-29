import OriginalFiniteSupportedKMain
import ResidualFamilyPhysicalCore
import BoundaryWindowSupplyCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSupportedEndpointCollars
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalTubeWindows ActualOriginalSameFamilySourceRooms ActualOriginalAttachingCollar
open ActualOriginalFootProduct ActualOriginalAnnularNormalTransition
open ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate ActualResidualFamilyPhysicalRoom
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
variable (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (Q : ∀ i,OriginalKFootBranch (branchBundle D i (B i)))
  (P : OriginalFiniteSupportedKAggregate D B H Q)
variable (RC : ResidualFamilyPhysicalRoom D.capTube
    (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
  (RO : ResidualFamilyPhysicalRoom D.opposingTube
    (taggedKAggregate D B H Q P.rooms P.single false) P.radius)

def branchEndpointBase (i : BranchIndex cap g S C) : Set ℂ :=
  if branchIsCap i = true then RC.coordinate.base else RO.coordinate.base

def endpointCommonRadius : ℝ := min RC.coordinate.radius RO.coordinate.radius

def branchEndpointDomain (i : BranchIndex cap g S C) : Set (ℂ × ℂ) :=
  branchEndpointBase D B H Q P RC RO i ×ˢ ball (0:ℂ) (endpointCommonRadius D B H Q P RC RO)

def endpointPhysical (i : BranchIndex cap g S C) (p : ℂ × ℂ) : X :=
  (branchBundle D i (B i)).F.H (taggedKAggregate D B H Q P.rooms P.single (branchIsCap i) (1,p))

/-- A WHOLE smaller CLOSED original radial/normal collar in the actual new
branch base and ONE common normal strip, with exact original parameters. -/
structure OriginalSupportedEndpointCollar (i : BranchIndex cap g S C) where
  circle_residual : sourceBranchCircle D B i ⊆
    (if branchIsCap i = true then capResidual J else opposingResidual J)
  circle_new_base : sourceBranchCircle D B i ⊆ branchEndpointBase D B H Q P RC RO i
  eps : ℝ
  eps_pos : 0 < eps
  eps_cutoff_lt : eps < (P.single i).cutoff.innerWidth
  eps_old_lt : eps < (branchBundle D i (B i)).selected.collar.room.eps
  eta : ℝ
  eta_pos : 0 < eta
  eta_common_lt : eta < endpointCommonRadius D B H Q P RC RO
  eta_old_lt : eta < (branchBundle D i (B i)).selected.collar.room.eta
  source_domain : ∀ p : CollarParameters eps eta,
    collarSource (branchBundle D i (B i)).center (branchBundle D i (B i)).P.plumbing.radius eps eta p ∈
      branchEndpointDomain D B H Q P RC RO i
  old_source_domain : ∀ p : CollarParameters eps eta,
    collarSource (branchBundle D i (B i)).center (branchBundle D i (B i)).P.plumbing.radius eps eta p ∈
      (branchBundle D i (B i)).selected.product.base ×ˢ
        ball (0:ℂ) (branchBundle D i (B i)).selected.product.radius
  parameter_agreement : ∀ p : CollarParameters eps eta,
    collarSource (branchBundle D i (B i)).center (branchBundle D i (B i)).P.plumbing.radius eps eta p =
      collarSource (branchBundle D i (B i)).center (branchBundle D i (B i)).P.plumbing.radius
        (branchBundle D i (B i)).selected.collar.room.eps
        (branchBundle D i (B i)).selected.collar.room.eta
        (parameterInclusion eps_old_lt.le eta_old_lt.le p)
  endpoint_coordinate : ∀ p : CollarParameters eps eta,
    taggedKAggregate D B H Q P.rooms P.single (branchIsCap i)
      (1,collarSource (branchBundle D i (B i)).center (branchBundle D i (B i)).P.plumbing.radius eps eta p) =
      (branchBundle D i (B i)).selected.product.K
        (collarSource (branchBundle D i (B i)).center (branchBundle D i (B i)).P.plumbing.radius eps eta p)
  endpoint_old_collar : ∀ p : CollarParameters eps eta,
    endpointPhysical D B H Q P i
      (collarSource (branchBundle D i (B i)).center (branchBundle D i (B i)).P.plumbing.radius eps eta p) =
      bundleMap (branchBundle D i (B i)) (branchBundle D i (B i)).selected.collar.room.eps
        (branchBundle D i (B i)).selected.collar.room.eta
        (parameterInclusion eps_old_lt.le eta_old_lt.le p)
  native_chart : ∀ p : CollarParameters eps eta,
    (branchBundle D i (B i)).P.plumbing.normalForm.chart
      (endpointPhysical D B H Q P i
        (collarSource (branchBundle D i (B i)).center (branchBundle D i (B i)).P.plumbing.radius eps eta p)) =
      (outputNormalization (branchBundle D i (B i)).side).symm
        (((branchBundle D i (B i)).P.plumbing.radius+(p.2.1:ℝ))*(p.1:ℂ),
          centerNormal (branchBundle D i (B i)).selected.foot p.2.2.val)
  parameter_unique : Injective (fun p : CollarParameters eps eta => endpointPhysical D B H Q P i
    (collarSource (branchBundle D i (B i)).center (branchBundle D i (B i)).P.plumbing.radius eps eta p))

def AllOriginalSupportedEndpointCollars : Prop :=
  ∀ i, Nonempty (OriginalSupportedEndpointCollar D B H Q P RC RO i)

def originalSupportedEndpointCollarsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C)
    (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (H : SeparatedOriginalCollars D B) (Q : ∀ i,OriginalKFootBranch (branchBundle D i (B i)))
    (P : OriginalFiniteSupportedKAggregate D B H Q)
    (RC : ResidualFamilyPhysicalRoom D.capTube (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
    (RO : ResidualFamilyPhysicalRoom D.opposingTube (taggedKAggregate D B H Q P.rooms P.single false) P.radius),
    ResidualSourceBoundary J → AllOriginalSupportedEndpointCollars D B H Q P RC RO

end Poincare4D.ActualOriginalSupportedEndpointCollars
#print axioms Poincare4D.ActualOriginalSupportedEndpointCollars.originalSupportedEndpointCollarsTarget
