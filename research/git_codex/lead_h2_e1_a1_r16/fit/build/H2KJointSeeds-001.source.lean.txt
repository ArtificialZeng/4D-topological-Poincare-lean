import H2KJointLayout
import H2KSlabSeeds
import H2KRoundedAdapter

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem boundary_in_carrier (D : RelTriad U) : D.boundary ⊆ D.carrier := by
  rw [D.boundary_eq]
  exact union_subset (union_subset D.lower_in D.side_in) D.upper_in

theorem slabSide_nonempty_of_frontier (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole)
    (h : (frontier (baseFor O i j)).Nonempty) : (slabTriad O i j).side.Nonempty := by
  obtain ⟨p,hp⟩ := h
  exact ⟨foot U p,⟨(p,collarZero),⟨hp,le_rfl,(shortDepth_pos O i).le⟩,rfl⟩⟩

theorem joint_side_residents (O : AnchoredOutput seed) (i : ℕ) :
    (yTriad O i).side.Nonempty ∧ (qTriad O i).side.Nonempty := by
  let D := designedFit O i
  have hm := Nat.zero_lt_of_lt ((canonical_selection O).1.2.2.1 i).1
  obtain ⟨x,hx⟩ := slabSide_nonempty_of_frontier O i .yToward
    (upperPatch_frontier D.toFittedPatches hm D.yToward_compact D.yToward_interior D.yToward_side
      (fun _ h => Or.inl (Or.inl h)))
  obtain ⟨y,hy⟩ := slabSide_nonempty_of_frontier O i .qAway
    (upperPatch_frontier D.toFittedPatches hm D.qAway_compact D.qAway_interior D.qAway_side
      (fun _ h => Or.inl (Or.inr h)))
  exact ⟨⟨x,Or.inr (Or.inr hx)⟩,⟨y,Or.inr (Or.inl hy)⟩⟩

theorem joint_face_residents (O : AnchoredOutput seed) (i : ℕ) :
    ((yTriad O i).lower.Nonempty ∧ (yTriad O i).upper.Nonempty) ∧
      ((qTriad O i).lower.Nonempty ∧ (qTriad O i).upper.Nonempty) :=
  ⟨a3_marked_residents (joint_side_residents O i).1,
    a3_marked_residents (joint_side_residents O i).2⟩

private theorem interior_point_union {A B : RelTriad U}
    (hd : Disjoint A.carrier B.carrier) {x : W U}
    (hi : x ∈ interior A.carrier) (hn : x ∉ A.boundary) :
    x ∈ interior (disjointTriadUnion A B hd).carrier ∧ x ∉ (disjointTriadUnion A B hd).boundary := by
  refine ⟨interior_mono subset_union_left hi,?_⟩
  rintro (h | h)
  · exact hn h
  · exact disjoint_left.1 hd (interior_subset hi) (boundary_in_carrier B h)

private theorem interior_point_union_right {A B : RelTriad U}
    (hd : Disjoint A.carrier B.carrier) {x : W U}
    (hi : x ∈ interior B.carrier) (hn : x ∉ B.boundary) :
    x ∈ interior (disjointTriadUnion A B hd).carrier ∧ x ∉ (disjointTriadUnion A B hd).boundary := by
  refine ⟨interior_mono subset_union_right hi,?_⟩
  rintro (h | h)
  · exact disjoint_left.1 hd (boundary_in_carrier A h) (interior_subset hi)
  · exact hn h

theorem joint_seed_points (O : AnchoredOutput seed) (i : ℕ) :
    (∃ x ∈ interior (yTriad O i).carrier, x ∉ (yTriad O i).boundary ∧ slabHeight O i .yAway x = 1/2) ∧
    (∃ x ∈ interior (qTriad O i).carrier, x ∉ (qTriad O i).boundary ∧ slabHeight O i .qAway x = 1/2) := by
  constructor
  · obtain ⟨x,hx,hN,hh⟩ := slab_pocket O i .yAway
    have hy : x ∈ interior (ySlabMarks O i).carrier ∧ x ∉ (ySlabMarks O i).boundary :=
      interior_point_union _ hx hN
    have hz : x ∈ interior (yTriad O i).carrier ∧ x ∉ (yTriad O i).boundary :=
      interior_point_union_right _ hy.1 hy.2
    exact ⟨x,hz.1,hz.2,hh⟩
  · obtain ⟨x,hx,hN,hh⟩ := slab_pocket O i .qAway
    have hy : x ∈ interior (qSlabMarks O i).carrier ∧ x ∉ (qSlabMarks O i).boundary :=
      interior_point_union _ hx hN
    have hz : x ∈ interior (qTriad O i).carrier ∧ x ∉ (qTriad O i).boundary :=
      interior_point_union_right _ hy.1 hy.2
    exact ⟨x,hz.1,hz.2,hh⟩

/-- A marked boundary has neighborhoods whose closures miss a chosen
actual interior seed. This verifies geometric seed space independently
of the later smooth construction of the protected product bands. -/
theorem seed_off_closed_mark_neighborhood (D : RelTriad U) {x : W U}
    (hx : x ∈ interior D.carrier) (hb : x ∉ D.boundary) :
    ∃ N : Opens (W U), D.boundary ⊆ N ∧ x ∈ interior D.carrier \ closure (N : Set (W U)) := by
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) := nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  have hc : IsCompact D.boundary := by
    rw [D.boundary_eq]
    exact (D.lower_compact.union D.side_compact).union D.upper_compact
  obtain ⟨K,hK,hix,hKc⟩ := exists_compact_between (isCompact_singleton (x := x)) hc.isClosed.isOpen_compl
    (singleton_subset_iff.mpr hb)
  refine ⟨⟨Kᶜ,hK.isClosed.isOpen_compl⟩,fun y hy h => hKc h hy,⟨hx,?_⟩⟩
  intro h
  have h' : x ∈ (interior K)ᶜ :=
    closure_minimal (compl_subset_compl.2 interior_subset) isOpen_interior.isClosed_compl h
  exact h' (hix (mem_singleton x))

end Poincare4D.H2K
