import OriginalBranchGeometryCore
import Mathlib.Order.Filter.Bases.Finite

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteCollars
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalFiniteMixedPlumbing ActualOriginalFiniteSelfPlumbing
open ActualOriginalJointPlumbing ActualOriginalJointWholeSource ActualOriginalResidualNormalTubes
open ActualOriginalResidualPlumbingOverlap

lemma scaled_circle_ne_zero (r : ℝ) (hr : 0<r) (u : Circle) : (r:ℂ)*(u:ℂ)≠0 := by
  intro h
  have hn := congrArg norm h
  simp [Complex.norm_real,Real.norm_of_nonneg hr.le] at hn
  exact hr.ne' hn

lemma distinct_axis_circles (r : ℝ) (hr : 0<r) (b c : Bool) (hbc : b≠c) (u v : Circle) :
    axisValue b (r*(u:ℂ))≠axisValue c (r*(v:ℂ)) := by
  cases b <;> cases c
  · exact False.elim (hbc rfl)
  · intro h
    exact scaled_circle_ne_zero r hr u (congrArg Prod.fst h)
  · intro h
    exact scaled_circle_ne_zero r hr u (congrArg Prod.snd h)
  · exact False.elim (hbc rfl)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
  (D : ResidualTubePair cap g S C J) (B : ∀ i : BranchIndex cap g S C,BranchPacket D i)

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma original_branch_index_finite (J : JointFinitePlumbing cap g S C) : Finite (BranchIndex cap g S C) := by
  let : Finite (MixedPairs cap g S C) := J.mixed.finite_pairs.to_subtype
  let : Finite (SelfCenters cap S) := J.capSelf.finite_images.to_subtype
  let : Finite (SelfCenters g C) := J.opposingSelf.finite_images.to_subtype
  infer_instance

lemma original_core_disjoint : Pairwise (fun i j =>
    Disjoint (range (bundleCore (branchBundle D i (B i))))
      (range (bundleCore (branchBundle D j (B j))))) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro z hi hj
  by_cases hcell : i.1=j.1
  · obtain ⟨u,hu⟩ := hi
    obtain ⟨v,hv⟩ := hj
    have hbc : i.2≠j.2 := fun hb => hij (Prod.ext hcell hb)
    have hr : 0<cellRadius J i.1 := by
      rw [←branch_radius_eq D i (B i)]
      exact (branchBundle D i (B i)).P.plumbing.radius_pos
    have heq := congrArg (cellChart J i.1) (hu.trans hv.symm)
    have hChart := original_branch_chart D j (B j) v
    rw [←hcell] at hChart
    rw [original_branch_chart D i (B i) u,hChart] at heq
    exact distinct_axis_circles _ hr i.2 j.2 hbc u v heq
  · exact Set.disjoint_left.mp (J.cells_disjoint hcell)
      (original_branch_cell D i (B i) hi) (original_branch_cell D j (B j) hj)

/-- Finite compact-set Hausdorff separation, including empty index types.
No global NormalSpace assumption and no point-center shortcut. -/
theorem finite_compact_open_separation {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {I : Type} [Finite I] (K : I → Set Y) (hK : ∀ i,IsCompact (K i))
    (hd : Pairwise (fun i j => Disjoint (K i) (K j))) :
    ∃ V : I → Set Y,(∀ i,IsOpen (V i)) ∧ (∀ i,K i⊆V i) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) := by
  have hfilters : Pairwise (fun i j => Disjoint (𝓝ˢ (K i)) (𝓝ˢ (K j))) :=
    fun i j h => (SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd h)).disjoint_nhdsSet
  obtain ⟨V,hV,hDis⟩ := hfilters.exists_mem_filter_basis_of_disjoint (fun i => hasBasis_nhdsSet (K i))
  exact ⟨V,fun i => (hV i).1,fun i => (hV i).2,hDis⟩

end Poincare4D.ActualOriginalFiniteCollars
