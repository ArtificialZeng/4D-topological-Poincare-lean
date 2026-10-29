import OriginalKFootCore
import WindowOwnershipCore
import FiniteDisjointCollarCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSameFamilySourceRooms
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalResidualNormalTubes
open ActualOriginalFiniteCollars ActualOriginalTubeWindows ActualOriginalResidualPlumbingOverlap
open ActualFootProductIsotopy
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}

def sourceBranchCircle (D : ResidualTubePair cap g S C J)
    (B : ∀ i, BranchPacket D i) (i : BranchIndex cap g S C) : Set ℂ :=
  sphere (branchBundle D i (B i)).center (branchBundle D i (B i)).P.plumbing.radius

def taggedSourceCircle (D : ResidualTubePair cap g S C J)
    (B : ∀ i, BranchPacket D i) (i : BranchIndex cap g S C) : Set (Bool × ℂ) :=
  ({branchIsCap i} : Set Bool) ×ˢ sourceBranchCircle D B i

def sourceBranchAnnulus (D : ResidualTubePair cap g S C J)
    (B : ∀ i, BranchPacket D i)
    (Q : ∀ i, OriginalKFootBranch (branchBundle D i (B i)))
    (i : BranchIndex cap g S C) : Set ℂ :=
  sourceAnnulus (branchBundle D i (B i)).center
    (branchBundle D i (B i)).P.plumbing.radius (Q i).annulus.width

/-- SAME D/B/H/Q, finite source callers with the genuine cap/g family tag.
Different source families may overlap in ℂ. Empty branch index is included. -/
structure OriginalSameFamilySourceRooms (D : ResidualTubePair cap g S C J)
    (B : ∀ i, BranchPacket D i) (H : SeparatedOriginalCollars D B)
    (Q : ∀ i, OriginalKFootBranch (branchBundle D i (B i))) where
  index_finite : Finite (BranchIndex cap g S C)
  circle_compact : ∀ i, IsCompact (sourceBranchCircle D B i)
  same_family_circle_disjoint : Pairwise (fun i j => branchIsCap i = branchIsCap j →
    Disjoint (sourceBranchCircle D B i) (sourceBranchCircle D B j))
  tagged_compact : ∀ i, IsCompact (taggedSourceCircle D B i)
  tagged_disjoint : Pairwise (fun i j => Disjoint (taggedSourceCircle D B i) (taggedSourceCircle D B j))
  W : BranchIndex cap g S C → Set ℂ
  W_open : ∀ i, IsOpen (W i)
  circle_in : ∀ i, sourceBranchCircle D B i ⊆ W i
  annulus_in : ∀ i, W i ⊆ sourceBranchAnnulus D B Q i
  same_family_disjoint : Pairwise (fun i j => branchIsCap i = branchIsCap j → Disjoint (W i) (W j))

def originalSameFamilySourceRoomsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C)
    (D : ResidualTubePair cap g S C J) (B : ∀ i, BranchPacket D i)
    (H : SeparatedOriginalCollars D B)
    (Q : ∀ i, OriginalKFootBranch (branchBundle D i (B i))),
    Nonempty (OriginalSameFamilySourceRooms D B H Q)

end Poincare4D.ActualOriginalSameFamilySourceRooms
#print axioms Poincare4D.ActualOriginalSameFamilySourceRooms.originalSameFamilySourceRoomsTarget
