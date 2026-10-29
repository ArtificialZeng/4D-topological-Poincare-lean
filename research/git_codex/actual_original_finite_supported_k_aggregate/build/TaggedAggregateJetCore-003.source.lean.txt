import OriginalTaggedSupportCore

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

lemma one_mem_tsupport {chi : ℂ → ℝ} {z : ℂ} (hchi : chi z = 1) : z ∈ tsupport chi := by
  apply subset_tsupport chi
  change chi z ≠ 0
  rw [hchi]
  exact one_ne_zero

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
variable (D : ResidualTubePair cap g S C J) (B : ∀ i, BranchPacket D i)
  (H : SeparatedOriginalCollars D B)
  (Q : ∀ i, OriginalKFootBranch (branchBundle D i (B i)))
  (R : OriginalSameFamilySourceRooms D B H Q)
  (Xi : ∀ i, SourceSupportedKFamily (branchBundle D i (B i)) (Q i) (R.W i))
  (rho : ℝ)
  (G : ∀ tag, @FiniteSupportedZeroFamily (FamilyBranchIndex cap g S C tag) (familyBranchFintype J tag)
    (taggedSingleFamily D B H Q R Xi tag) (taggedSingleSupport D B H Q R Xi tag) rho)

include G in
lemma actual_tagged_aggregate_horizontal (tag : Bool) (s : ℝ) (z a : ℂ) :
    fderiv ℝ (fun p => taggedKAggregate D B H Q R Xi tag (s,p)) (z,0) (a,0) = (a,0) := by
  classical
  let : Fintype (FamilyBranchIndex cap g S C tag) := familyBranchFintype J tag
  change fderiv ℝ (fun p => finiteSupportedAggregate (taggedSingleFamily D B H Q R Xi tag) (s,p))
    (z,0) (a,0) = (a,0)
  by_cases hz : z ∈ taggedKSupport D B H Q R Xi tag
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rw [(G tag).complete_jet_on_support i s z hi]
    exact (Xi i.val).horizontal s z a
  · rw [(G tag).complete_jet_outside s z hz]
    rfl

include G in
/-- Exact SAME K on the WHOLE positive closed source collar, all normals.
The original source parameter is unchanged. -/
lemma actual_tagged_aggregate_finish_closed_collar (i : BranchIndex cap g S C) (p : ℂ × ℂ)
    (hp : p.1 ∈ cthickening (Xi i).cutoff.innerWidth (sourceBranchCircle D B i)) :
    taggedKAggregate D B H Q R Xi (branchIsCap i) (1,p) =
      (branchBundle D i (B i)).selected.product.K p := by
  let : Fintype (FamilyBranchIndex cap g S C (branchIsCap i)) := familyBranchFintype J (branchIsCap i)
  have hs : p.1 ∈ tsupport (Xi i).cutoff.chi :=
    one_mem_tsupport ((Xi i).cutoff.one_cthickening p.1 hp)
  exact ((G (branchIsCap i)).on_support ⟨i,rfl⟩ 1 p hs).trans ((Xi i).finish_closed_collar p hp)

include G in
lemma actual_tagged_aggregate_finish_radial (i : BranchIndex cap g S C) (u : Circle) (cut : ℝ)
    (hcut : cut ∈ Icc (-(Xi i).cutoff.innerWidth) (Xi i).cutoff.innerWidth) (w : ℂ) :
    taggedKAggregate D B H Q R Xi (branchIsCap i)
      (1,((branchBundle D i (B i)).center +
        ((branchBundle D i (B i)).P.plumbing.radius+cut)*(u:ℂ),w)) =
      (branchBundle D i (B i)).selected.product.K
        ((branchBundle D i (B i)).center +
          ((branchBundle D i (B i)).P.plumbing.radius+cut)*(u:ℂ),w) := by
  let : Fintype (FamilyBranchIndex cap g S C (branchIsCap i)) := familyBranchFintype J (branchIsCap i)
  let p : ℂ × ℂ := ((branchBundle D i (B i)).center +
    ((branchBundle D i (B i)).P.plumbing.radius+cut)*(u:ℂ),w)
  have hs : p.1 ∈ tsupport (Xi i).cutoff.chi := one_mem_tsupport ((Xi i).cutoff.one_radial u cut hcut)
  exact ((G (branchIsCap i)).on_support ⟨i,rfl⟩ 1 p hs).trans ((Xi i).finish_radial u cut hcut w)

end Poincare4D.ActualOriginalFiniteSupportedKAggregate
#print axioms Poincare4D.ActualOriginalFiniteSupportedKAggregate.actual_tagged_aggregate_finish_closed_collar
