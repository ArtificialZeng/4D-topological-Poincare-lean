import SameFamilySourceRoomsMain
import SourceSupportedKFamilyCore
import FiniteSupportedZeroMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteSupportedKAggregate
open Set Function Filter Metric Topology
open scoped ContDiff Manifold BigOperators
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalResidualNormalTubes
open ActualOriginalFiniteCollars ActualOriginalTubeWindows ActualOriginalResidualPlumbingOverlap
open ActualFootProductIsotopy ActualOriginalSameFamilySourceRooms ActualSourceSupportedKFamily
open ActualFiniteDisjointSupportedZeroFamily
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}

abbrev FamilyBranchIndex (cap g : ℂ → X) (S C : Set ℂ) (tag : Bool) :=
  {i : BranchIndex cap g S C // branchIsCap i = tag}

@[instance_reducible] def familyBranchFintype (J : JointFinitePlumbing cap g S C) (tag : Bool) :
    Fintype (FamilyBranchIndex cap g S C tag) := by
  let : Finite (BranchIndex cap g S C) := original_branch_index_finite J
  exact Fintype.ofFinite _

variable (D : ResidualTubePair cap g S C J) (B : ∀ i, BranchPacket D i)
  (H : SeparatedOriginalCollars D B)
  (Q : ∀ i, OriginalKFootBranch (branchBundle D i (B i)))
  (R : OriginalSameFamilySourceRooms D B H Q)
  (Xi : ∀ i, SourceSupportedKFamily (branchBundle D i (B i)) (Q i) (R.W i))

def taggedSingleFamily (tag : Bool) (i : FamilyBranchIndex cap g S C tag) :
    ℝ × (ℂ × ℂ) → ℂ × ℂ :=
  sourceSupportedKFamily (branchBundle D i.val (B i.val)) (Xi i.val).cutoff.chi

def taggedSingleSupport (tag : Bool) (i : FamilyBranchIndex cap g S C tag) : Set ℂ :=
  tsupport (Xi i.val).cutoff.chi

/-- Literal p + finite sum of actual Xi_i(s,p)-p, with the CORRECT family tag. -/
def taggedKAggregate (tag : Bool) (q : ℝ × (ℂ × ℂ)) : ℂ × ℂ :=
  @finiteSupportedAggregate (FamilyBranchIndex cap g S C tag) (familyBranchFintype J tag)
    (taggedSingleFamily D B H Q R Xi tag) q

def taggedKSupport (tag : Bool) : Set ℂ := ⋃ i : FamilyBranchIndex cap g S C tag,
  taggedSingleSupport D B H Q R Xi tag i

/-- Actual choices are exposed. No source room, cutoff, single supported family,
common radius, or successful aggregate is an additional premise. -/
structure OriginalFiniteSupportedKAggregate where
  rooms : OriginalSameFamilySourceRooms D B H Q
  single : ∀ i, SourceSupportedKFamily (branchBundle D i (B i)) (Q i) (rooms.W i)
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : ∀ i, radius ≤ (Q i).isotopy.radius
  support_closed : ∀ i, IsClosed (tsupport (single i).cutoff.chi)
  support_in_caller : ∀ i, tsupport (single i).cutoff.chi ⊆ rooms.W i
  same_family_support_disjoint : Pairwise (fun i j => branchIsCap i = branchIsCap j →
    Disjoint (tsupport (single i).cutoff.chi) (tsupport (single j).cutoff.chi))
  support_compact : ∀ tag, IsCompact (taggedKSupport D B H Q rooms single tag)
  support_in_callers : ∀ tag, taggedKSupport D B H Q rooms single tag ⊆
    ⋃ i : FamilyBranchIndex cap g S C tag, rooms.W i.val
  joint_smooth : ∀ tag, ContDiffOn ℝ ∞ (taggedKAggregate D B H Q rooms single tag)
    (univ ×ˢ (univ ×ˢ ball (0:ℂ) radius))
  zero : ∀ tag (s : ℝ) (z : ℂ), taggedKAggregate D B H Q rooms single tag (s,(z,0)) = (z,0)
  zero_invertible : ∀ tag (s : ℝ) (z : ℂ),
    (fderiv ℝ (fun p => taggedKAggregate D B H Q rooms single tag (s,p)) (z,0)).IsInvertible
  horizontal : ∀ tag (s : ℝ) (z a : ℂ),
    fderiv ℝ (fun p => taggedKAggregate D B H Q rooms single tag (s,p)) (z,0) (a,0) = (a,0)
  start : ∀ tag p, taggedKAggregate D B H Q rooms single tag (0,p) = p
  on_support : ∀ tag (i : FamilyBranchIndex cap g S C tag) (s : ℝ) p,
    p.1 ∈ tsupport (single i.val).cutoff.chi →
    taggedKAggregate D B H Q rooms single tag (s,p) =
      sourceSupportedKFamily (branchBundle D i.val (B i.val)) (single i.val).cutoff.chi (s,p)
  outside_support : ∀ tag (s : ℝ) p, p.1 ∉ taggedKSupport D B H Q rooms single tag →
    taggedKAggregate D B H Q rooms single tag (s,p) = p
  finish_closed_collar : ∀ i (p : ℂ × ℂ),
    p.1 ∈ cthickening (single i).cutoff.innerWidth (sourceBranchCircle D B i) →
    taggedKAggregate D B H Q rooms single (branchIsCap i) (1,p) =
      (branchBundle D i (B i)).selected.product.K p
  finish_radial : ∀ i (u : Circle) (cut : ℝ),
    cut ∈ Icc (-(single i).cutoff.innerWidth) (single i).cutoff.innerWidth → ∀ w : ℂ,
    taggedKAggregate D B H Q rooms single (branchIsCap i)
      (1,((branchBundle D i (B i)).center +
        ((branchBundle D i (B i)).P.plumbing.radius+cut)*(u:ℂ),w)) =
      (branchBundle D i (B i)).selected.product.K
        ((branchBundle D i (B i)).center +
          ((branchBundle D i (B i)).P.plumbing.radius+cut)*(u:ℂ),w)
  empty : ∀ tag, IsEmpty (FamilyBranchIndex cap g S C tag) → ∀ q,
    taggedKAggregate D B H Q rooms single tag q = q.2

def originalFiniteSupportedKAggregateTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C)
    (D : ResidualTubePair cap g S C J) (B : ∀ i, BranchPacket D i)
    (H : SeparatedOriginalCollars D B)
    (Q : ∀ i, OriginalKFootBranch (branchBundle D i (B i))),
    Nonempty (OriginalFiniteSupportedKAggregate D B H Q)

end Poincare4D.ActualOriginalFiniteSupportedKAggregate
#print axioms Poincare4D.ActualOriginalFiniteSupportedKAggregate.originalFiniteSupportedKAggregateTarget
