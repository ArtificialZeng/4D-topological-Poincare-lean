import H2KMarkFootprintDepth
import H2KMarkAwayClearance
import H2KMarkRepairWitness

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport
open CoordinateFootprint

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem ball_on_union_frontier (A E : H2L.CoordinateFootprint (P ⊕ U))
    (hd : Disjoint A.carrier E.carrier) {p : P ⊕ U}
    (hp : p ∈ frontier (A.carrier ∪ E.carrier)) :
    ∃ B : H2L.CoordinateFootprint (P ⊕ U), p ∈ frontier B.carrier ∧
      ∀ᶠ q in 𝓝 p, q ∈ A.carrier ∪ E.carrier ↔ q ∈ B.carrier := by
  have hp' : p ∈ A.carrier ∪ E.carrier :=
    (A.compact.isClosed.union E.compact.isClosed).frontier_subset hp
  rcases hp' with ha | he
  · refine ⟨A,⟨subset_closure ha,fun h => hp.2 (interior_mono subset_union_left h)⟩,?_⟩
    have hn : p ∉ E.carrier := fun h => disjoint_left.1 hd ha h
    filter_upwards [E.compact.isClosed.isOpen_compl.mem_nhds hn] with _ h
    exact or_iff_left h
  · refine ⟨E,⟨subset_closure he,fun h => hp.2 (interior_mono subset_union_right h)⟩,?_⟩
    have hn : p ∉ A.carrier := fun h => disjoint_left.1 hd h he
    filter_upwards [A.compact.isClosed.isOpen_compl.mem_nhds hn] with _ h
    exact or_iff_right h

private theorem joint_base_ball_germ (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole)
    (h0 : j = .yAway → i = 0 → (designedFit O i).bottomExtra = none)
    {p : P ⊕ U} (hp : p ∈ frontier (baseFor O i j)) :
    ∃ B : H2L.CoordinateFootprint (P ⊕ U), p ∈ frontier B.carrier ∧
      ∀ᶠ q in 𝓝 p, q ∈ baseFor O i j ↔ q ∈ B.carrier := by
  let D := designedFit O i
  cases j
  · have hB : baseFor O i .yAway = D.bottomResident.carrier ∪
        (D.bottomExtra.elim ∅ H2L.CoordinateFootprint.carrier) := D.bottom_eq
    by_cases hi : i = 0
    · rw [h0 rfl hi] at hB
      simp only [Option.elim,union_empty] at hB
      exact ⟨D.bottomResident,hB ▸ hp,.of_forall fun _ => by rw [hB]⟩
    · obtain ⟨E,he,hd⟩ := joint_positive_away_clearance O i
        (joint_first_pos_of_index_pos O (Nat.pos_of_ne_zero hi))
      rw [he] at hB
      obtain ⟨B,hBf,hbg⟩ := ball_on_union_frontier D.bottomResident E hd (hB ▸ hp)
      exact ⟨B,hBf,hB.symm ▸ hbg⟩
  · have hB : baseFor O i .yToward = D.upperY.carrier := D.yt_eq
    exact ⟨D.upperY,hB ▸ hp,.of_forall fun _ => by rw [hB]⟩
  · have hB : baseFor O i .qAway = D.upperQAway.carrier := D.qa_eq
    exact ⟨D.upperQAway,hB ▸ hp,.of_forall fun _ => by rw [hB]⟩
  · have hB : baseFor O i .qToward = D.upperQToward.carrier := D.qt_eq
    exact ⟨D.upperQToward,hB ▸ hp,.of_forall fun _ => by rw [hB]⟩

/-- The slab wall's local base equation is regular on the fixed fit
where the base ball branch is certified. Only the zero-index away
branch needs an additional choice certificate. -/
theorem joint_slab_base_regular_germ (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole)
    (h0 : j = .yAway → i = 0 → (designedFit O i).bottomExtra = none)
    {p : P ⊕ U} (hp : p ∈ frontier (baseFor O i j)) :
    ∃ f : P ⊕ U → ℝ, f p = 0 ∧ mvfderiv 𝓘(ℝ,Euclidean4) f p ≠ 0 ∧
      (∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ) ∞ f q) ∧
      ∀ᶠ q in 𝓝 p, q ∈ baseFor O i j ↔ 0 ≤ f q := by
  obtain ⟨B,hB,hg⟩ := joint_base_ball_germ O i j h0 hp
  have hs := mark_footprint_source B (B.compact.isClosed.frontier_subset hB)
  let N := (chartAt Euclidean4 B.centre).source
  have hN : IsOpen N := (chartAt Euclidean4 B.centre).open_source
  refine ⟨markFootprintDepth B,markFootprintDepth_zero B hB,markFootprintDepth_regular B hB,?_,?_⟩
  · filter_upwards [hN.mem_nhds hs] with _ hu using
      (markFootprintDepth_smooth B).contMDiffAt (hN.mem_nhds hu)
  · filter_upwards [hN.mem_nhds hs,hg] with _ hu hr using hr.trans (markFootprintDepth_read B hu)

end Poincare4D.H2K
