import H2FSanityR2
import H2FCompareR2

/-! Suspect #5: Existential witness traps across H2 → H3 → H67.
1. `E1SelectionR2` (without `H6ConsecutiveWindows`) admits on EVERY `O : AnchoredOutput seed`
   a valid `Windows O` whose `w.whole i` family misses points of `W U` (blocking H6 raw cover).
2. `E2IncidenceR2` quantifies only over `i + 1`, leaving `D.slabs 0 s` completely unconstrained:
   emptying all chunk-0 slabs preserves `E2IncidenceR2` while refuting `SlabLevelsR2` whenever
   `T.N 0 7 \ (B 0).carrier` is nonempty.
3. The free parameter `labels : Diagram106Labels` of `poincare_of_all_named_leaves` admits a
   degenerate `Vertex = Unit` instance with empty `inheritedSourceBar`/`inheritedTargetBar`. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H2F.HuntR3

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2R5 H2R5Port H2R5PortBridge H2F H3 H1.Handle.H1F

section E1Gap
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}

/-- On every anchored H1 output, `E1SelectionR2` admits a gapped window sequence whose
raw shells `w.whole i` fail to cover `W U`. -/
theorem exists_e1R2_nonconsecutive_uncovered (O : AnchoredOutput seed) :
    ∃ w : Windows O, E1SelectionR2 w ∧ w.finish 0 < w.first 1 ∧
      ∃ x : W U, ∀ i, x ∉ w.whole i := by
  let k := O.ends.selected.index
  have hbuf : ∀ j, k j + 2 ≤ k (j + 1) := O.ends.selected.buffer
  have hk0 : k 0 = 0 := O.ends.selected.zero
  let sel : ℕ → ℕ := fun i => if i = 0 then 0 else i + 2
  have hsel_strict : StrictMono sel := by
    intro a b hab
    dsimp [sel]
    split_ifs <;> omega
  have hsel_par : ∀ i, sel i % 2 = i % 2 := by
    intro i; dsimp [sel]; split_ifs with h <;> omega
  let w : Windows O :=
    { select := sel
      middle := fun i => k (sel i) + 1
      finish := fun i => k (sel i) + 2
      low := fun i => k (sel i)
      high := fun i => k (sel i) + 2 }
  have he1 : E1SelectionR2 w := by
    refine ⟨⟨hsel_strict, rfl, ?_, ?_, ?_⟩, hsel_par⟩
    · intro i
      change k (sel i) < k (sel i) + 1 ∧ k (sel i) + 1 < k (sel i) + 2 ∧
        Odd ((k (sel i) + 2) - (k (sel i) + 1))
      have h1 : (k (sel i) + 2) - (k (sel i) + 1) = 1 := by omega
      rw [h1]
      exact ⟨by omega, by omega, ⟨0, rfl⟩⟩
    · intro i; exact ⟨le_rfl, le_rfl⟩
    · intro c
      refine ⟨c, fun i hi => ?_⟩
      have hle : i ≤ sel i := by dsimp [sel]; split_ifs <;> omega
      exact hi.trans (hle.trans (O.ends.selected.strict.id_le (sel i)))
  have hk3 : 6 ≤ k 3 := by
    have h1 : k 0 + 2 ≤ k 1 := hbuf 0
    have h2 : k 1 + 2 ≤ k 2 := hbuf 1
    have h3 : k 2 + 2 ≤ k 3 := hbuf 2
    omega
  have hgap : w.finish 0 < w.first 1 := by
    change k 0 + 2 < k 3
    omega
  obtain ⟨x, hxfr, _⟩ := positive_frontier_meets_side O H1.Handle.Side.bottom (by decide : 0 < 3)
  refine ⟨w, he1, hgap, x, ?_⟩
  intro i hxi
  cases i with
  | zero =>
    have hsub : O.ends.raw.tail 3 ⊆ interior (O.ends.raw.tail 2) := O.ends.raw.nested 2
    have hx3 : x ∈ O.ends.raw.tail 3 := (O.ends.raw.closed 3).frontier_subset hxfr
    have hfin : w.finish 0 = 2 := by change k 0 + 2 = 2; omega
    exact hxi.2 (hfin ▸ hsub hx3)
  | succ j =>
    have hj : 4 ≤ w.first (j + 1) := by
      change 4 ≤ k (j + 3)
      have hmono : k 3 ≤ k (j + 3) := O.ends.selected.strict.monotone (by omega)
      omega
    have hsub : O.ends.raw.tail (w.first (j + 1)) ⊆ interior (O.ends.raw.tail 3) :=
      (tail_antitone (O := O) hj).trans (O.ends.raw.nested 3)
    exact hxfr.2 (hsub hxi.1)

end E1Gap

section E2ChunkZero
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

private def emptyRelTriad : RelTriad U where
  carrier := ∅
  lower := ∅
  upper := ∅
  side := ∅
  edge := ∅
  boundary := ∅
  compact := isCompact_empty
  lower_compact := isCompact_empty
  upper_compact := isCompact_empty
  side_compact := isCompact_empty
  lower_in := subset_rfl
  upper_in := subset_rfl
  side_in := subset_rfl
  boundary_eq := by simp
  edge_eq := by simp
  side_chart :=
    { toFun := fun x => x.property.elim
      invFun := fun y => y.1.property.elim
      left_inv := fun x => x.property.elim
      right_inv := fun y => y.1.property.elim
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  side_lower x := x.property.elim
  side_upper x := x.property.elim

private def emptyCarvedSlab (K : BoundaryCollar U) : CarvedSlab K (emptyRelTriad (U := U)) where
  base := ∅
  lo := ⟨0, by norm_num⟩
  hi := ⟨1, by norm_num⟩
  lo_lt := by change (0 : ℝ) < 1; norm_num
  base_compact := isCompact_empty
  carrier_eq := by simp [emptyRelTriad]
  faces_eq := Or.inl ⟨by simp [emptyRelTriad], by simp [emptyRelTriad]⟩
  side_lines _ _ h := h.elim

/-- `E2IncidenceR2` never reads chunk 0: replacing every `D.slabs 0 s` by `emptyRelTriad`
preserves `E2IncidenceR2` verbatim. -/
theorem e2IncidenceR2_chunk0_blind {seed : OriginalRealization U} {O : AnchoredOutput seed}
    {w : Windows O} {L : Layout w} {S : SlabLayout L} {labels : Diagram106Labels}
    (D : LegacySlabsR2 S labels) (h : E2IncidenceR2 D) :
    ∃ D' : LegacySlabsR2 S labels, E2IncidenceR2 D' ∧
      ∀ s, (D'.slabs 0 s).carrier = ∅ := by
  let D' : LegacySlabsR2 S labels :=
    { slabs := fun i s => match i with | 0 => emptyRelTriad | i + 1 => D.slabs (i + 1) s
      carved := fun i s => match i with | 0 => emptyCarvedSlab S.collar | i + 1 => D.carved (i + 1) s
      region := D.region
      seven := D.seven
      awayLow := D.awayLow
      awayHigh := D.awayHigh
      awayBottom := D.awayBottom
      inherited := D.inherited }
  exact ⟨D', h, fun _ => rfl⟩

/-- Downstream collision: empty chunk-0 slabs refute `SlabLevelsR2 T` as soon as `T.N 0 7`
leaves `(Bc.raw.B 0).carrier` (as required for Casson moves in `B_0 ∪ S⁰ ∪ S¹`). -/
theorem slabLevelsR2_empty_of_empty_slabs0 {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} {Bc : BlueprintCore E} (T : RawMiddle Bc)
    (hempty : ∀ s, (Bc.raw.slabs 0 s).carrier = ∅)
    (hleave : (T.N 0 7 \ (Bc.raw.B 0).carrier).Nonempty) :
    IsEmpty (SlabLevelsR2 T) := by
  refine ⟨fun L => ?_⟩
  obtain ⟨x, hxN, hxB⟩ := hleave
  have hmem := L.N_in 0 hxN
  rcases hmem with (hB | h0) | h1
  · exact hxB hB
  · rw [hempty] at h0; exact h0
  · rw [hempty] at h1; exact h1

end E2ChunkZero

section DegenerateLabels

/-- The free `labels : Diagram106Labels` parameter of `poincare_of_all_named_leaves` admits a
trivial `Vertex = Unit` instance with empty inherited bar lists. -/
def degenerateDiagram106Labels : Diagram106Labels where
  Vertex := Unit
  active := fun _ _ => true
  sourceBar := fun _ _ => [()]
  targetBar := fun _ _ => [()]
  footprintBar := fun _ _ => [()]
  away := ⟨fun k => ⟨if k.val < 2 then k.val else k.val + 1, by split_ifs <;> omega⟩, by
    intro a b h
    have hv := congrArg Fin.val h
    dsimp at hv
    split_ifs at hv <;> ext <;> omega⟩
  away_ne_third := by
    intro k h
    fin_cases k <;> simp at h
  awayInterval := fun _ _ => .lower
  inheritedKey := fun _ _ => (0, 0)
  inheritedSourceBar := fun _ _ => []
  inheritedTargetBar := fun _ _ => []

theorem degenerate_labels_inherited_empty (i : ℕ) (s : Fin 6) :
    degenerateDiagram106Labels.inheritedSourceBar i s = [] ∧
      degenerateDiagram106Labels.inheritedTargetBar i s = [] := ⟨rfl, rfl⟩

end DegenerateLabels
end Poincare4D.H2F.HuntR3
