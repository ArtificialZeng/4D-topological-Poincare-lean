import SupportedOverlapLocalizationCore
import OriginalSupportedEndpointCollarsCore
import SupportedMatchingWindowsMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSupportedInnerEndpointCollars
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ActualOriginalFiniteMixedPlumbing
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalTubeWindows ActualOriginalOpenWindows ActualOriginalAttachingCollar
open ActualOriginalFootProduct ActualOriginalAnnularNormalTransition ActualOriginalFootCell
open ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate ActualResidualFamilyPhysicalRoom
open ActualOriginalSameFamilySourceRooms ActualOriginalSupportedEndpointCollars
open ActualSupportedEndpointMatchingWindows ActualOriginalSupportedOverlap

/-- Same u/cut/w values, with CLOSED inner inequalities made genuinely STRICT
in the outer collar; no successful inverse/circle assumption. -/
def closedInnerToStrictOuter {eps eta epsOuter etaOuter : ℝ}
    (he : eps < epsOuter) (hn : eta < etaOuter) (p : CollarParameters eps eta) :
    OpenWindowParameters epsOuter etaOuter :=
  (p.1,⟨p.2.1.val,⟨(neg_lt_neg he).trans_le p.2.1.property.1,p.2.1.property.2.trans_lt he⟩⟩,
    ⟨p.2.2.val,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp p.2.2.property).trans_lt hn)⟩)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
variable (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (Q : ∀ i,OriginalKFootBranch (branchBundle D i (B i)))
  (P : OriginalFiniteSupportedKAggregate D B H Q)
  (RC : ResidualFamilyPhysicalRoom D.capTube (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
  (RO : ResidualFamilyPhysicalRoom D.opposingTube (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
  (E : ∀ i,OriginalSupportedEndpointCollar D B H Q P RC RO i)
  (epsBound etaBound : BranchIndex cap g S C → ℝ)
  (M : SupportedEndpointMatchingWindows D B H Q P RC RO E epsBound etaBound)
  (Loc : SupportedOverlapLocalization D B H Q P RC RO E epsBound etaBound M)

/-- Actual individual new normal strip (not the larger old room). -/
def restrictedFamilyDomain (tag : Bool) : Set (ℂ × ℂ) :=
  (if tag = true then Loc.refinements.cap.room.coordinate.base else Loc.refinements.opposing.room.coordinate.base) ×ˢ
    ball (0:ℂ) (if tag = true then Loc.refinements.cap.room.coordinate.radius else Loc.refinements.opposing.room.coordinate.radius)

/-- Honest new physical endpoint image, using SAME H composed actual aggregate.
This is not an unchanged-H SubcoreTube image. -/
def restrictedTubeImage (tag : Bool) : Set X :=
  supportedFamilyEndpoint D B H Q P tag '' restrictedFamilyDomain D B H Q P RC RO E epsBound etaBound M Loc tag

/-- Actual Enew and inner packet are PRODUCED from old hSource and actual Loc.
Every inner closed parameter lies in the NEW min-radius source domain. -/
structure SupportedInnerEndpointCollars where
  endpoint : ∀ i,OriginalSupportedEndpointCollar D B H Q P
    Loc.refinements.cap.room Loc.refinements.opposing.room i
  inner : SupportedEndpointMatchingWindows D B H Q P
    Loc.refinements.cap.room Loc.refinements.opposing.room endpoint
    (fun i => (M.separated.shrink i).collar.room.eps)
    (fun i => (M.separated.shrink i).collar.room.eta)
  common_radius_eq : endpointCommonRadius D B H Q P Loc.refinements.cap.room Loc.refinements.opposing.room =
    overlapCommonRadius D B H Q P RC RO E epsBound etaBound M Loc.refinements
  common_pos : 0 < endpointCommonRadius D B H Q P Loc.refinements.cap.room Loc.refinements.opposing.room
  circle_new_source : ∀ i z,z ∈ sourceBranchCircle D B i →
    (z,(0:ℂ)) ∈ branchEndpointDomain D B H Q P Loc.refinements.cap.room Loc.refinements.opposing.room i
  source_new_domain : ∀ i (p : CollarParameters (inner.separated.shrink i).collar.room.eps
      (inner.separated.shrink i).collar.room.eta),
    matchingSource D B inner.separated i p ∈
      branchEndpointDomain D B H Q P Loc.refinements.cap.room Loc.refinements.opposing.room i
  source_overlap_domain : ∀ i (p : CollarParameters (inner.separated.shrink i).collar.room.eps
      (inner.separated.shrink i).collar.room.eta),
    matchingSource D B inner.separated i p ∈
      overlapFamilyDomain D B H Q P RC RO E epsBound etaBound M Loc.refinements (branchIsCap i)
  parameter_inclusion : ∀ i (p : CollarParameters (inner.separated.shrink i).collar.room.eps
      (inner.separated.shrink i).collar.room.eta),
    matchingSource D B inner.separated i p = matchingSource D B M.separated i
      (parameterInclusion (inner.eps_bound_lt i).le (inner.eta_bound_lt i).le p)
  strict_parameter_eq : ∀ i (p : CollarParameters (inner.separated.shrink i).collar.room.eps
      (inner.separated.shrink i).collar.room.eta),
    strictToClosed (closedInnerToStrictOuter (inner.eps_bound_lt i) (inner.eta_bound_lt i) p) =
      parameterInclusion (inner.eps_bound_lt i).le (inner.eta_bound_lt i).le p
  endpoint_outer_pointwise : ∀ i (p : CollarParameters (inner.separated.shrink i).collar.room.eps
      (inner.separated.shrink i).collar.room.eta),
    endpointPhysical D B H Q P i (matchingSource D B inner.separated i p) =
      strictWindowMap (branchBundle D i (B i)) (M.separated.shrink i).collar
        (closedInnerToStrictOuter (inner.eps_bound_lt i) (inner.eta_bound_lt i) p)
  closed_in_outer_open : ∀ i,range (fun p : CollarParameters (inner.separated.shrink i).collar.room.eps
      (inner.separated.shrink i).collar.room.eta =>
    endpointPhysical D B H Q P i (matchingSource D B inner.separated i p)) ⊆ oldWindow M.separated i
  closed_in_new_tube : ∀ i,range (fun p : CollarParameters (inner.separated.shrink i).collar.room.eps
      (inner.separated.shrink i).collar.room.eta =>
    endpointPhysical D B H Q P i (matchingSource D B inner.separated i p)) ⊆
      restrictedTubeImage D B H Q P RC RO E epsBound etaBound M Loc (branchIsCap i)
  closed_cell : ∀ i (p : CollarParameters (inner.separated.shrink i).collar.room.eps
      (inner.separated.shrink i).collar.room.eta),
    endpointPhysical D B H Q P i (matchingSource D B inner.separated i p) ∈ mixedCell (branchBundle D i (B i)).P ↔
      (p.2.1:ℝ) ≤ 0
  closed_frontier : ∀ i (p : CollarParameters (inner.separated.shrink i).collar.room.eps
      (inner.separated.shrink i).collar.room.eta),
    endpointPhysical D B H Q P i (matchingSource D B inner.separated i p) ∈ frontier (mixedCell (branchBundle D i (B i)).P) ↔
      (p.2.1:ℝ) = 0
  core_in_closed_inner : ∀ i,range (bundleCore (branchBundle D i (B i))) ⊆
    range (fun p : CollarParameters (inner.separated.shrink i).collar.room.eps (inner.separated.shrink i).collar.room.eta =>
      endpointPhysical D B H Q P i (matchingSource D B inner.separated i p))
  closed_in_old_V : ∀ i,range (fun p : CollarParameters (inner.separated.shrink i).collar.room.eps
      (inner.separated.shrink i).collar.room.eta =>
    endpointPhysical D B H Q P i (matchingSource D B inner.separated i p)) ⊆ H.V i
  closed_images_disjoint : Pairwise (fun i j => Disjoint
    (range (fun p : CollarParameters (inner.separated.shrink i).collar.room.eps (inner.separated.shrink i).collar.room.eta =>
      endpointPhysical D B H Q P i (matchingSource D B inner.separated i p)))
    (range (fun p : CollarParameters (inner.separated.shrink j).collar.room.eps (inner.separated.shrink j).collar.room.eta =>
      endpointPhysical D B H Q P j (matchingSource D B inner.separated j p))))
  compact_closed_support : IsCompact (⋃ i,range (fun p : CollarParameters (inner.separated.shrink i).collar.room.eps
      (inner.separated.shrink i).collar.room.eta =>
    endpointPhysical D B H Q P i (matchingSource D B inner.separated i p)))

def supportedInnerEndpointCollarsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C)
    (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (H : SeparatedOriginalCollars D B) (Q : ∀ i,OriginalKFootBranch (branchBundle D i (B i)))
    (P : OriginalFiniteSupportedKAggregate D B H Q)
    (RC : ResidualFamilyPhysicalRoom D.capTube (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
    (RO : ResidualFamilyPhysicalRoom D.opposingTube (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
    (E : ∀ i,OriginalSupportedEndpointCollar D B H Q P RC RO i)
    (epsBound etaBound : BranchIndex cap g S C → ℝ)
    (M : SupportedEndpointMatchingWindows D B H Q P RC RO E epsBound etaBound)
    (Loc : SupportedOverlapLocalization D B H Q P RC RO E epsBound etaBound M),
    ResidualSourceBoundary J →
    Nonempty (SupportedInnerEndpointCollars D B H Q P RC RO E epsBound etaBound M Loc)

end Poincare4D.ActualSupportedInnerEndpointCollars
#print axioms Poincare4D.ActualSupportedInnerEndpointCollars.supportedInnerEndpointCollarsTarget
