import OriginalSupportedEndpointCollarsCore
import FiniteAttachingWindowCore
import ControlledCollarShrinkCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSupportedEndpointMatchingWindows
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ActualOriginalFiniteMixedPlumbing
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalTubeWindows ActualOriginalOpenWindows ActualOriginalAttachingCollar
open ActualOriginalFootProduct ActualOriginalAnnularNormalTransition ActualOriginalFootCell
open ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate ActualResidualFamilyPhysicalRoom
open ActualOriginalSameFamilySourceRooms ActualOriginalSupportedEndpointCollars
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}

def matchingSource (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (N : SeparatedOriginalCollars D B) (i : BranchIndex cap g S C)
    (p : CollarParameters (N.shrink i).collar.room.eps (N.shrink i).collar.room.eta) : ℂ × ℂ :=
  collarSource (branchBundle D i (B i)).center (branchBundle D i (B i)).P.plumbing.radius
    (N.shrink i).collar.room.eps (N.shrink i).collar.room.eta p

def matchingParameter (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (N : SeparatedOriginalCollars D B) (W : FiniteAttachingWindows D B N)
    (i : BranchIndex cap g S C) (y : oldWindow N i) :
    OpenWindowParameters (N.shrink i).collar.room.eps (N.shrink i).collar.room.eta :=
  (W.recognition i).homeomorph.symm y

def matchingInverseSource (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (N : SeparatedOriginalCollars D B) (W : FiniteAttachingWindows D B N)
    (i : BranchIndex cap g S C) (y : oldWindow N i) : ℂ × ℂ :=
  matchingSource D B N i (strictToClosed (matchingParameter D B N W i y))

variable (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (Q : ∀ i,OriginalKFootBranch (branchBundle D i (B i)))
  (P : OriginalFiniteSupportedKAggregate D B H Q)
  (RC : ResidualFamilyPhysicalRoom D.capTube (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
  (RO : ResidualFamilyPhysicalRoom D.opposingTube (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
  (E : ∀ i,OriginalSupportedEndpointCollar D B H Q P RC RO i)
  (epsBound etaBound : BranchIndex cap g S C → ℝ)

/-- NEW smaller separated/window metadata. Original H in P and endpointPhysical
is retained literally; this packet does not replace H or any old map. -/
structure SupportedEndpointMatchingWindows where
  separated : SeparatedOriginalCollars D B
  separated_V : separated.V = H.V
  windows : FiniteAttachingWindows D B separated
  eps_endpoint_lt : ∀ i,(separated.shrink i).collar.room.eps < (E i).eps
  eta_endpoint_lt : ∀ i,(separated.shrink i).collar.room.eta < (E i).eta
  eps_old_separated_lt : ∀ i,(separated.shrink i).collar.room.eps < (H.shrink i).collar.room.eps
  eta_old_separated_lt : ∀ i,(separated.shrink i).collar.room.eta < (H.shrink i).collar.room.eta
  eps_bound_lt : ∀ i,(separated.shrink i).collar.room.eps < epsBound i
  eta_bound_lt : ∀ i,(separated.shrink i).collar.room.eta < etaBound i
  closed_source_domain : ∀ i (p : CollarParameters (separated.shrink i).collar.room.eps
      (separated.shrink i).collar.room.eta),
    matchingSource D B separated i p ∈ branchEndpointDomain D B H Q P RC RO i
  endpoint_agreement : ∀ i (p : CollarParameters (separated.shrink i).collar.room.eps
      (separated.shrink i).collar.room.eta),
    endpointPhysical D B H Q P i (matchingSource D B separated i p) =
      bundleMap (branchBundle D i (B i)) (separated.shrink i).collar.room.eps
        (separated.shrink i).collar.room.eta p
  closed_in_old_V : ∀ i,range (bundleMap (branchBundle D i (B i))
    (separated.shrink i).collar.room.eps (separated.shrink i).collar.room.eta) ⊆ H.V i
  closure_endpoint_range : ∀ i,closure (oldWindow separated i) =
    range (fun p : CollarParameters (separated.shrink i).collar.room.eps (separated.shrink i).collar.room.eta =>
      endpointPhysical D B H Q P i (matchingSource D B separated i p))
  circle_image_in_window : ∀ i,(branchBundle D i (B i)).d '' sourceBranchCircle D B i ⊆ oldWindow separated i
  closed_native_chart : ∀ i (p : CollarParameters (separated.shrink i).collar.room.eps
      (separated.shrink i).collar.room.eta),
    (branchBundle D i (B i)).P.plumbing.normalForm.chart
      (endpointPhysical D B H Q P i (matchingSource D B separated i p)) =
      (outputNormalization (branchBundle D i (B i)).side).symm
        ((((branchBundle D i (B i)).P.plumbing.radius+(p.2.1:ℝ)):ℂ)*(p.1:ℂ),
          centerNormal (branchBundle D i (B i)).selected.foot p.2.2.val)
  inverse_source : ∀ i (y : oldWindow separated i),
    matchingInverseSource D B separated windows i y ∈ branchEndpointDomain D B H Q P RC RO i
  inverse_endpoint : ∀ i (y : oldWindow separated i),
    endpointPhysical D B H Q P i (matchingInverseSource D B separated windows i y) = y.val
  inverse_native_chart : ∀ i (y : oldWindow separated i),
    (branchBundle D i (B i)).P.plumbing.normalForm.chart y.val =
      (outputNormalization (branchBundle D i (B i)).side).symm
        ((((branchBundle D i (B i)).P.plumbing.radius+
          ((matchingParameter D B separated windows i y).2.1:ℝ)):ℂ)*
            ((matchingParameter D B separated windows i y).1:ℂ),
          centerNormal (branchBundle D i (B i)).selected.foot
            (matchingParameter D B separated windows i y).2.2.val)
  inverse_cell : ∀ i (y : oldWindow separated i),
    y.val ∈ mixedCell (branchBundle D i (B i)).P ↔ ((matchingParameter D B separated windows i y).2.1:ℝ) ≤ 0
  inverse_frontier : ∀ i (y : oldWindow separated i),
    y.val ∈ frontier (mixedCell (branchBundle D i (B i)).P) ↔
      ((matchingParameter D B separated windows i y).2.1:ℝ) = 0

def supportedEndpointMatchingWindowsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C)
    (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (H : SeparatedOriginalCollars D B) (Q : ∀ i,OriginalKFootBranch (branchBundle D i (B i)))
    (P : OriginalFiniteSupportedKAggregate D B H Q)
    (RC : ResidualFamilyPhysicalRoom D.capTube (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
    (RO : ResidualFamilyPhysicalRoom D.opposingTube (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
    (E : ∀ i,OriginalSupportedEndpointCollar D B H Q P RC RO i)
    (epsBound etaBound : BranchIndex cap g S C → ℝ),
    (∀ i,0 < epsBound i) → (∀ i,0 < etaBound i) →
    Nonempty (SupportedEndpointMatchingWindows D B H Q P RC RO E epsBound etaBound)

def supportedEndpointMatchingWindowsDefaultTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C)
    (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (H : SeparatedOriginalCollars D B) (Q : ∀ i,OriginalKFootBranch (branchBundle D i (B i)))
    (P : OriginalFiniteSupportedKAggregate D B H Q)
    (RC : ResidualFamilyPhysicalRoom D.capTube (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
    (RO : ResidualFamilyPhysicalRoom D.opposingTube (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
    (E : ∀ i,OriginalSupportedEndpointCollar D B H Q P RC RO i),
    Nonempty (SupportedEndpointMatchingWindows D B H Q P RC RO E (fun i => (E i).eps) (fun i => (E i).eta))

end Poincare4D.ActualSupportedEndpointMatchingWindows
#print axioms Poincare4D.ActualSupportedEndpointMatchingWindows.supportedEndpointMatchingWindowsTarget
#print axioms Poincare4D.ActualSupportedEndpointMatchingWindows.supportedEndpointMatchingWindowsDefaultTarget
