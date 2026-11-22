import R11FDeltaR3
import R11FClearingLimitR3
import R11FReferencePairingR3

noncomputable section

namespace Poincare4D.R11F.R3.Reference

open Set Topology TopologicalSpace
open scoped ContinuousMap
open Section10Skeleton

private theorem descender_off_tag (r : ℝ) (hr : 3/2 ≤ r) :
    Disjoint descender (range (beltAt r)) := by
  apply disjoint_left.mpr
  rintro _ hp ⟨s,rfl⟩
  exact (not_lt_of_ge hr) hp.2.2.2

theorem model_complex_delta : ComplexDeltaR3 world (b := ()) () := by
  intro i k a
  rcases a with j | (c | c)
  · exact ⟨(fun h => nomatch h),fun _ => descender_off_tag 3 (by norm_num)⟩
  · cases c
    exact ⟨fun _ => ⟨beltAt 1 north,descender_pair_plus,reference_transverse⟩,
      fun h => (h rfl).elim⟩
  · exact ⟨(fun h => nomatch h),fun _ => descender_off_tag 2 (by norm_num)⟩

private def withEndpoint (e : State ≃ₜ State) (clear : Disjoint (e '' obstacles) (range rawPlus)) :
    BeltWorld State Sphere2 :=
  { world with
    endpoint := fun _ _ => e
    clearing := fun _ _ _ => clear }

/-- Clearance, the full final complex delta (including its retained
transverse germ), and a pre-move connector can coexist with no plus exit.
This tests the formula fragment on explicit geometry rather than asserting
a counterexample to the entire upstream H3 package. -/
theorem model_clearance_delta_no_plus_window :
    ∃ G : BeltWorld State Sphere2, ∃ b : G.BAction, ∃ x : G.XAction b,
      ComplexDeltaR3 G x ∧ ∃ c : G.P 0,
        ¬ Nonempty (PlusExitBand G b 0 c) := by
  obtain ⟨e,clear,miss⟩ := endpoint_clearance_without_arrival
  let G := withEndpoint e clear
  refine ⟨G,(),(),model_complex_delta,(),?_⟩
  rintro ⟨L⟩
  let h := plusSource_clear G () 0 ()
  have hcut := L.band.exit_level h north
  exact (miss north ((L.band.exit_transport h).time north)) (by
    change L.band.exit h north ∈ commonLevel at hcut
    rw [(L.band.exit_transport h).arrive north] at hcut
    exact hcut)

private def flipColumn : Unit ⊕ (Unit ⊕ Unit) → Unit ⊕ (Unit ⊕ Unit)
  | .inl j => .inl j
  | .inr (.inl c) => .inr (.inr c)
  | .inr (.inr c) => .inr (.inl c)

private def relabelled : BeltWorld State Sphere2 :=
  { world with
    movedA := fun _ _ a => range (ascender (flipColumn a))
    matching := fun _ _ => Sum.inr (Sum.inr ()) }

private def relabelledWindow (i : ℕ) : PlusExitBand relabelled () i () :=
  ⟨(modelBand i).band,(modelBand i).levelHeight,(modelBand i).direction,
    (modelBand i).score_read⟩

private def relabelledWindows : BeltWindowsR3 relabelled () :=
  ⟨windows.honest,windows.honest_range,windows.honest_level,windows.minus,windows.minus_flow,
    windows.minus_level,fun i _ => relabelledWindow i⟩

private theorem relabelled_delta : ComplexDeltaR3 relabelled (b := ()) () := by
  intro i k a
  rcases a with j | (c | c)
  · exact ⟨(fun h => nomatch h),fun _ => descender_off_tag 3 (by norm_num)⟩
  · exact ⟨(fun h => nomatch h),fun _ => descender_off_tag 2 (by norm_num)⟩
  · cases c
    exact ⟨fun _ => ⟨beltAt 1 north,descender_pair_plus,reference_transverse⟩,
      fun h => (h rfl).elim⟩

private theorem relabelled_belt (i : ℕ) (a : relabelled.Column i) :
    relabelledWindows.belts.belt i a = ascender a := by
  rcases a with j | (c | c)
  · rfl
  · cases c
    exact model_belts_eq i (Sum.inr (Sum.inl ()))
  · rfl

/-- Valid arrival windows and embedded arrived spheres do not identify a
complex's partner with the arrived sphere for that column. -/
theorem model_windows_delta_without_pairing :
    ∃ G : BeltWorld State Sphere2, ∃ b : G.BAction, ∃ x : G.XAction b,
      ∃ L : BeltWindowsR3 G b, ComplexDeltaR3 G x ∧
        (∀ i a, IsEmbedding (L.belts.belt i a)) ∧ ¬ FinalPairingR3 G x L.belts := by
  refine ⟨relabelled,(),(),relabelledWindows,relabelled_delta,?_,?_⟩
  · intro i a
    rw [relabelled_belt]
    rcases a with j | (c | c)
    · exact (beltAt_embedding 3).isEmbedding
    · exact (beltAt_embedding 1).isEmbedding
    · exact (beltAt_embedding 2).isEmbedding
  · intro h
    have he := (h 0 () (Sum.inr (Sum.inl ()))).1
    rw [relabelled_belt] at he
    change descender ∩ range (beltAt 1) = descender ∩ range (beltAt 2) at he
    rw [descender_pair_plus,disjoint_iff_inter_eq_empty.mp (descender_off_tag 2 (by norm_num))] at he
    have hp : beltAt 1 north ∈ ({beltAt 1 north} : Set State) := by simp
    rw [he] at hp
    exact hp

theorem crossingComparisons_reference :
    ArrivedCrossingComparisons world () windows.belts :=
  (finalPairing_iff_crossingComparisons world () model_complex_delta _).mp model_final_pairing

end Poincare4D.R11F.R3.Reference
