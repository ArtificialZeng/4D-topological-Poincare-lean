import H2FFrameR2
import H2FRefutations
import H2FSanity

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open B2S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed}

theorem first_zero_of_e1R2 {w : Windows O} (h : E1SelectionR2 w) :
    w.first 0 = 0 := by
  rw [Windows.first, h.1.2.1, O.ends.selected.zero]

theorem first_parity_of_e1R2 {w : Windows O} (h : E1SelectionR2 w) (i : ℕ) :
    w.first i % 2 = i % 2 := by
  rw [Windows.first, O.ends.selected.parity, h.2 i]

/-- Q1's numerical constraints have explicit instances in every H1 output.
The buffered gap is at least two, leaving a last unit-width Q window. -/
theorem e1R2_arithmetic_exists (O : AnchoredOutput seed) :
    ∃ w : Windows O, E1SelectionR2 w ∧ H6ConsecutiveWindows w := by
  let k := O.ends.selected.index
  let w : Windows O :=
    ⟨id, fun i => k (i+1) - 1, fun i => k (i+1), k, fun i => k (i+1)⟩
  have hbuffer (i : ℕ) : k i + 2 ≤ k (i+1) := O.ends.selected.buffer i
  refine ⟨w, ⟨⟨strictMono_id, rfl, ?_, ?_, ?_⟩, fun _ => rfl⟩, fun _ => rfl⟩
  · intro i
    change k i < k (i+1) - 1 ∧ k (i+1) - 1 < k (i+1) ∧ Odd (k (i+1) - (k (i+1) - 1))
    have hb := hbuffer i
    have he : k (i+1) - (k (i+1) - 1) = 1 := by omega
    rw [he]
    exact ⟨by omega, by omega, ⟨0,rfl⟩⟩
  · exact fun _ => ⟨le_rfl,le_rfl⟩
  · intro c
    exact ⟨c,fun i hi => hi.trans (O.ends.selected.strict.id_le i)⟩

/-- A literal common cut supplies the H6 raw-shell cover. H6 still needs
an actual cover by the pushed and exchanged chunks and the matching of
their marked continuation faces. -/
theorem raw_cover_of_consecutiveR2 {w : Windows O} (h : E1SelectionR2 w)
    (adj : H6ConsecutiveWindows w) (x : W U) : ∃ i, x ∈ w.whole i := by
  classical
  have strict := e1_first_strict h.1
  obtain ⟨m,hm⟩ := O.ends.raw.cofinal {x} isCompact_singleton
  have hex : ∃ i, x ∉ O.ends.raw.tail (w.first i) := by
    refine ⟨m,fun hx => Set.disjoint_left.mp hm (mem_singleton x) ?_⟩
    exact tail_antitone (O := O) (strict.id_le m) hx
  have hpos : 0 < Nat.find hex := by
    by_contra! hn
    have hz : Nat.find hex = 0 := by omega
    have hnx := Nat.find_spec hex
    rw [hz, first_zero_of_e1R2 h, O.ends.raw.zero] at hnx
    exact hnx (mem_univ x)
  let i := Nat.find hex - 1
  have hi : i+1 = Nat.find hex := by dsimp [i]; omega
  refine ⟨i, ?_, ?_⟩
  · by_contra hx
    exact (Nat.find_min hex (by omega : i < Nat.find hex)) hx
  · intro hx
    have hnx := Nat.find_spec hex
    exact hnx (show x ∈ O.ends.raw.tail (w.first (Nat.find hex)) by
      rw [← hi, ← adj i]
      exact interior_subset hx)

/-- The new B3 collar carries the side strip before the handle is attached. -/
theorem side_strip_in_extended_before_R2 {Z : RelTriad U} {D : BoundaryData Z}
    {S : MorseState D} {p : Crit S} (J : NativeCutR2 S p) (y : W U)
    (hs : y ∈ Z.side) (hl : S.f y ∈ Icc J.below J.above) : y ∈ J.before.carrier := by
  rw [J.before_eq]
  apply Or.inr
  have himg : y ∈ J.productCollar.collar '' {q | q.2.val ∈ Z.side} := by
    rw [J.productCollar.side_eq]
    exact ⟨hs,hl⟩
  exact image_subset_range _ _ himg

theorem pushed_Y_fixed_off_collar_R2 {w : Windows O} {L : Layout w} {S : SlabLayout L}
    {i : ℕ} (E : SlabPushR2 S i) (x : w.Y i) (hx : x.val ∉ range S.collar.map) :
    E.Ymap x = x.val :=
  E.fixed 1 (inc _ _ E.Y_in x) hx

theorem inactive_diagram_rejected_R2 {w : Windows O} {L : Layout w} {S : SlabLayout L}
    (labels : Diagram106Labels) (h : ∀ f i, labels.active f i = false) :
    ¬ E2TargetR2 S labels := by
  rintro ⟨D,hd⟩
  obtain ⟨f,i,hi⟩ := hd.1
  rw [h f i] at hi
  contradiction

theorem r2_frame_keeps_seed_rooms {labels : Diagram106Labels} (F : FrameDataR2 O labels)
    (i : ℕ) :
    (interior (F.layout.Yplus i).carrier \ closure (F.Yrounded i).boundaryData.N).Nonempty ∧
    (interior (F.layout.Qplus i).carrier \ closure (F.Qrounded i).boundaryData.N).Nonempty :=
  ⟨(rounded_open_seed_room (F.Yrounded i)).2,(rounded_open_seed_room (F.Qrounded i)).2⟩

end Poincare4D.H2F
