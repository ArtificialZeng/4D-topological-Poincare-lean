import SameFamilySourceRoomsTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalSameFamilySourceRooms
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalResidualNormalTubes
open ActualOriginalFiniteCollars ActualOriginalTubeWindows ActualOriginalResidualPlumbingOverlap
open ActualOriginalFootCell ActualFootProductIsotopy
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
variable (D : ResidualTubePair cap g S C J) (B : ∀ i, BranchPacket D i)
  (H : SeparatedOriginalCollars D B)
  (Q : ∀ i, OriginalKFootBranch (branchBundle D i (B i)))

/-- All SIX actual branch cases: both cap-self sides are cap; both opposing
self sides are g. This is the family tag, not the local side component. -/
lemma branch_source_family_map (i : BranchIndex cap g S C) :
    (branchBundle D i (B i)).d = if branchIsCap i = true then cap else g := by
  rcases i with ⟨(p|q|q),b⟩ <;> cases b <;> rfl

lemma same_family_source_map {i j : BranchIndex cap g S C}
    (htag : branchIsCap i = branchIsCap j) :
    (branchBundle D i (B i)).d = (branchBundle D j (B j)).d := by
  rw [branch_source_family_map D B i,branch_source_family_map D B j,htag]

/-- The REAL source circle maps into the REAL physical core. Surjectivity of
footCircle is used, not any inference from circle centers. -/
lemma source_circle_physical_core (i : BranchIndex cap g S C) {z : ℂ}
    (hz : z ∈ sourceBranchCircle D B i) :
    (branchBundle D i (B i)).d z ∈ range (bundleCore (branchBundle D i (B i))) := by
  obtain ⟨u,hu⟩ := footCircle_surjective (branchBundle D i (B i)).center
    (branchBundle D i (B i)).P.plumbing.radius_pos z hz
  refine ⟨u,?_⟩
  change (branchBundle D i (B i)).d
    ((branchBundle D i (B i)).center +
      (branchBundle D i (B i)).P.plumbing.radius * (u:ℂ)) = _
  rw [hu]

lemma source_circle_compact (i : BranchIndex cap g S C) :
    IsCompact (sourceBranchCircle D B i) := isCompact_sphere _ _

include H in
lemma original_same_family_circle_disjoint : Pairwise (fun i j =>
    branchIsCap i = branchIsCap j →
    Disjoint (sourceBranchCircle D B i) (sourceBranchCircle D B j)) := by
  intro i j hij htag
  apply Set.disjoint_left.mpr
  intro z hzi hzj
  have hi := source_circle_physical_core D B i hzi
  have hj := source_circle_physical_core D B j hzj
  have heq : (branchBundle D i (B i)).d z = (branchBundle D j (B j)).d z :=
    congrFun (same_family_source_map D B htag) z
  rw [←heq] at hj
  exact Set.disjoint_left.mp (H.core_disjoint hij) hi hj

lemma tagged_source_circle_compact (i : BranchIndex cap g S C) :
    IsCompact (taggedSourceCircle D B i) :=
  isCompact_singleton.prod (source_circle_compact D B i)

include H in
lemma tagged_source_circles_disjoint : Pairwise (fun i j =>
    Disjoint (taggedSourceCircle D B i) (taggedSourceCircle D B j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro ⟨tag,z⟩ hi hj
  have htag : branchIsCap i = branchIsCap j :=
    (mem_singleton_iff.mp hi.1).symm.trans (mem_singleton_iff.mp hj.1)
  exact Set.disjoint_left.mp (original_same_family_circle_disjoint D B H hij htag) hi.2 hj.2

lemma source_branch_annulus_open (i : BranchIndex cap g S C) :
    IsOpen (sourceBranchAnnulus D B Q i) := isOpen_thickening

lemma source_circle_in_actual_annulus (i : BranchIndex cap g S C) :
    sourceBranchCircle D B i ⊆ sourceBranchAnnulus D B Q i :=
  self_subset_thickening (Q i).annulus.width_pos _

end Poincare4D.ActualOriginalSameFamilySourceRooms
#print axioms Poincare4D.ActualOriginalSameFamilySourceRooms.original_same_family_circle_disjoint
#print axioms Poincare4D.ActualOriginalSameFamilySourceRooms.tagged_source_circles_disjoint
