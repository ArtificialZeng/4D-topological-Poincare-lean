import OriginalFiniteSupportedKTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalFiniteSupportedKAggregate
open Set Function Filter Metric Topology
open scoped ContDiff Manifold BigOperators
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalResidualNormalTubes
open ActualOriginalFiniteCollars ActualOriginalTubeWindows ActualOriginalResidualPlumbingOverlap
open ActualFootProductIsotopy ActualOriginalSameFamilySourceRooms ActualSourceSupportedKFamily
open ActualFiniteDisjointSupportedZeroFamily

/-- Finite fold with positive default 1. It also works for EMPTY indices. -/
lemma common_positive_normal_radius {ι : Type} [Fintype ι]
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) : ∃ r : ℝ, 0 < r ∧ ∀ i, r ≤ a i := by
  classical
  suffices ∀ t : Finset ι, ∃ r : ℝ, 0 < r ∧ ∀ i ∈ t, r ≤ a i by
    obtain ⟨r,hr,hbound⟩ := this Finset.univ
    exact ⟨r,hr,fun i => hbound i (Finset.mem_univ i)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert i t hi ih =>
    obtain ⟨r,hr,hbound⟩ := ih
    refine ⟨min r (a i),lt_min hr (ha i),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hbound j hj)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
variable (D : ResidualTubePair cap g S C J) (B : ∀ i, BranchPacket D i)
  (H : SeparatedOriginalCollars D B)
  (Q : ∀ i, OriginalKFootBranch (branchBundle D i (B i)))
  (R : OriginalSameFamilySourceRooms D B H Q)
  (Xi : ∀ i, SourceSupportedKFamily (branchBundle D i (B i)) (Q i) (R.W i))

lemma single_support_in_actual_caller (i : BranchIndex cap g S C) :
    tsupport (Xi i).cutoff.chi ⊆ R.W i :=
  fun _ hz => ((Xi i).cutoff.support_caller_annulus hz).1

lemma actual_single_supports_same_family_disjoint : Pairwise (fun i j => branchIsCap i = branchIsCap j →
    Disjoint (tsupport (Xi i).cutoff.chi) (tsupport (Xi j).cutoff.chi)) := by
  intro i j hij htag
  exact (R.same_family_disjoint hij htag).mono
    (single_support_in_actual_caller D B H Q R Xi i)
    (single_support_in_actual_caller D B H Q R Xi j)

lemma tagged_single_supports_disjoint (tag : Bool) : Pairwise (fun i j : FamilyBranchIndex cap g S C tag =>
    Disjoint (taggedSingleSupport D B H Q R Xi tag i) (taggedSingleSupport D B H Q R Xi tag j)) := by
  intro i j hij
  have hval : i.val ≠ j.val := fun h => hij (Subtype.ext h)
  exact actual_single_supports_same_family_disjoint D B H Q R Xi hval
    (i.property.trans j.property.symm)

lemma actual_tagged_support_compact (tag : Bool) :
    IsCompact (taggedKSupport D B H Q R Xi tag) := by
  let : Fintype (FamilyBranchIndex cap g S C tag) := familyBranchFintype J tag
  exact isCompact_iUnion (fun i => (Xi i.val).cutoff.compact_tsupport)

lemma actual_tagged_support_in_callers (tag : Bool) :
    taggedKSupport D B H Q R Xi tag ⊆ ⋃ i : FamilyBranchIndex cap g S C tag, R.W i.val := by
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨i,single_support_in_actual_caller D B H Q R Xi i.val hi⟩

lemma single_family_radius_restriction (rho : ℝ)
    (hbound : ∀ i, rho ≤ (Q i).isotopy.radius) (i : BranchIndex cap g S C) :
    ContDiffOn ℝ ∞ (sourceSupportedKFamily (branchBundle D i (B i)) (Xi i).cutoff.chi)
      (univ ×ˢ (univ ×ˢ ball (0:ℂ) rho)) :=
  (Xi i).joint_smooth.mono (fun _ hp => ⟨hp.1,hp.2.1,ball_subset_ball (hbound i) hp.2.2⟩)

/-- Given the explicit positive common bound, the actual Xi supply EVERY finite
aggregator input. The final original producer supplies these choices and bound. -/
lemma produce_actual_tagged_aggregate (rho : ℝ) (hr : 0 < rho)
    (hbound : ∀ i, rho ≤ (Q i).isotopy.radius) (tag : Bool) :
    Nonempty (@FiniteSupportedZeroFamily (FamilyBranchIndex cap g S C tag) (familyBranchFintype J tag)
      (taggedSingleFamily D B H Q R Xi tag) (taggedSingleSupport D B H Q R Xi tag) rho) := by
  let : Fintype (FamilyBranchIndex cap g S C tag) := familyBranchFintype J tag
  exact finiteSupportedZeroFamilyTarget_holds (FamilyBranchIndex cap g S C tag) rho
    (taggedSingleFamily D B H Q R Xi tag) (taggedSingleSupport D B H Q R Xi tag) hr
    (fun i => single_family_radius_restriction D B H Q R Xi rho hbound i.val)
    (fun i => (Xi i.val).zero) (fun i => (Xi i.val).zero_invertible)
    (fun i => (Xi i.val).start) (fun _ => isClosed_tsupport _)
    (tagged_single_supports_disjoint D B H Q R Xi tag) (fun i => (Xi i.val).outside_support)

end Poincare4D.ActualOriginalFiniteSupportedKAggregate
#print axioms Poincare4D.ActualOriginalFiniteSupportedKAggregate.produce_actual_tagged_aggregate
