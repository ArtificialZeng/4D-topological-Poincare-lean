import E1ASelection

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open B2S DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {O : AnchoredOutput seed}

theorem e1a_nested_interior (O : AnchoredOutput seed) {n m : ℕ} (hnm : n < m) :
    O.ends.raw.tail m ⊆ interior (O.ends.raw.tail n) :=
  (tail_antitone (O := O) hnm).trans (O.ends.raw.nested n)

theorem e1a_tail_interior_eq (O : AnchoredOutput seed) {n : ℕ} (hn : 0 < n) :
    interior (O.ends.raw.tail n) = {x | (O.neat n hn).c < (O.neat n hn).ρ x} := by
  let N := O.neat n hn
  have hF : frontier (O.ends.raw.tail n) = {x | N.ρ x = N.c} :=
    H1.neatLevelTarget_holds U _ N
  ext x
  constructor
  · intro h
    have hle : N.c ≤ N.ρ x := by
      have hm := interior_subset h
      rw [N.eq] at hm
      exact hm
    refine lt_of_le_of_ne hle ?_
    intro he
    have hxf : x ∈ frontier (O.ends.raw.tail n) := hF.symm ▸ he.symm
    exact hxf.2 h
  · intro h
    change N.c < N.ρ x at h
    by_contra hi
    have hm : x ∈ O.ends.raw.tail n := by
      rw [N.eq]
      exact le_of_lt h
    have hxf : x ∈ frontier (O.ends.raw.tail n) := ⟨subset_closure hm, hi⟩
    rw [hF] at hxf
    exact (ne_of_lt h) hxf.symm

theorem e1a_shell_nonempty (O : AnchoredOutput seed) {n m : ℕ} (hnm : n < m) :
    (interior (O.ends.raw.tail n \ interior (O.ends.raw.tail m))).Nonempty := by
  have ⟨x, hx, _⟩ := positive_frontier_meets_side O .bottom (Nat.zero_lt_of_lt hnm)
  have hclosed := O.ends.raw.closed m
  have hxT := hclosed.frontier_subset hx
  have hxI := e1a_nested_interior O hnm hxT
  have hxC : x ∈ closure (O.ends.raw.tail m)ᶜ := by
    rw [closure_compl]
    exact hx.2
  obtain ⟨y, hy, hyt⟩ := mem_closure_iff.mp hxC _ isOpen_interior hxI
  refine ⟨y, mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [isOpen_interior.mem_nhds hy, hclosed.isOpen_compl.mem_nhds hyt] with z hzI hzT
  exact ⟨interior_subset hzI, fun hz => hzT (interior_subset hz)⟩

theorem e1a_lower_frontier_pos (O : AnchoredOutput seed) {n : ℕ} {x : W U}
    (hx : x ∈ frontier (O.ends.raw.tail n)) : 0 < n := by
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn, O.ends.raw.zero, frontier_univ] at hx
  exact hx

theorem e1a_shell_lower_germ (O : AnchoredOutput seed) {n m : ℕ} (hnm : n < m)
    {x : W U} (hx : x ∈ frontier (O.ends.raw.tail n)) :
    ∀ᶠ y in 𝓝 x, y ∈ O.ends.raw.tail n \ interior (O.ends.raw.tail m) ↔
      (O.neat n (e1a_lower_frontier_pos O hx)).c ≤ (O.neat n (e1a_lower_frontier_pos O hx)).ρ y := by
  have hn := e1a_lower_frontier_pos O hx
  let N := O.neat n hn
  have hxm : x ∉ O.ends.raw.tail m := fun h => hx.2 (e1a_nested_interior O hnm h)
  filter_upwards [(O.ends.raw.closed m).isOpen_compl.mem_nhds hxm] with y hy
  change y ∈ O.ends.raw.tail n \ interior (O.ends.raw.tail m) ↔ N.c ≤ N.ρ y
  have hyN : y ∈ O.ends.raw.tail n ↔ N.c ≤ N.ρ y := by
    conv_lhs => rw [N.eq]
    rfl
  exact ⟨fun h => hyN.mp h.1, fun h => ⟨hyN.mpr h, fun h' => hy (interior_subset h')⟩⟩

theorem e1a_shell_upper_germ (O : AnchoredOutput seed) {n m : ℕ} (hnm : n < m)
    {x : W U} (hx : x ∈ frontier (O.ends.raw.tail m)) :
    ∀ᶠ y in 𝓝 x, y ∈ O.ends.raw.tail n \ interior (O.ends.raw.tail m) ↔
      (O.neat m (Nat.zero_lt_of_lt hnm)).ρ y ≤ (O.neat m (Nat.zero_lt_of_lt hnm)).c := by
  have hxI := e1a_nested_interior O hnm ((O.ends.raw.closed m).frontier_subset hx)
  filter_upwards [isOpen_interior.mem_nhds hxI] with y hy
  rw [e1a_tail_interior_eq O (Nat.zero_lt_of_lt hnm)]
  exact ⟨fun h => le_of_not_gt h.2, fun h => ⟨interior_subset hy, not_lt_of_ge h⟩⟩

theorem e1a_shell_interior_of_off_frontiers (O : AnchoredOutput seed) {n m : ℕ}
    {x : W U} (hx : x ∈ O.ends.raw.tail n \ interior (O.ends.raw.tail m))
    (hn : x ∉ frontier (O.ends.raw.tail n)) (hm : x ∉ frontier (O.ends.raw.tail m)) :
    x ∈ interior (O.ends.raw.tail n \ interior (O.ends.raw.tail m)) := by
  have hn' : x ∈ interior (O.ends.raw.tail n) := by
    by_contra hy
    exact hn ⟨subset_closure hx.1, hy⟩
  have hm' : x ∉ O.ends.raw.tail m := fun hy => hm ⟨subset_closure hy, hx.2⟩
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [isOpen_interior.mem_nhds hn', (O.ends.raw.closed m).isOpen_compl.mem_nhds hm'] with y hy hz
  exact ⟨interior_subset hy, fun h => hz (interior_subset h)⟩

end Poincare4D.H2F
