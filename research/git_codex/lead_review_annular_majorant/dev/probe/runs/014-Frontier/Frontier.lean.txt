import Cells
import IdealStages
import IdealPlacement
import IdealPathDesign
noncomputable section
set_option autoImplicit false
open Set Topology
open Poincare4D.IdealDesign
open Poincare4D.BingShrinking.Whitehead (Ambient stageT)
namespace Review
-- Missing strict version of the exported weak nesting lemma.
theorem child_interior {P : List Bool → Set (List Step)} (hP : IsPathDesign P)
    (e : List Bool) (d : Bool) {p' : List Step} (hp' : p' ∈ P (e ++ [d])) :
    ∃ p ∈ P e, piece4 (e ++ [d]) p' ⊆ interior (piece4 e p) := by
  obtain ⟨p, hp, hs⟩ := hP.strict_nest e [d] (by simp) hp'
  refine ⟨p, hp, ?_⟩
  let O : Set Ambient := {X | (X.1, X.2.2) ∈ pathMap p '' openT ∧
    X.2.1 ∈ Ioo (DS045CantorGapIntervals.wordMap e 0 - cellPad e.length)
      (DS045CantorGapIntervals.wordMap e 1 + cellPad e.length)}
  have hO : IsOpen O := by
    have hc : Continuous (fun X : Ambient => (X.1, X.2.2)) := by fun_prop
    have ht : Continuous (fun X : Ambient => X.2.1) := by fun_prop
    exact ((pathMap_isOpen_image p isOpen_openT (Subset.refl _)).preimage hc).inter
      (isOpen_Ioo.preimage ht)
  have hsub : O ⊆ piece4 e p := by
    intro X hX
    exact ⟨image_mono openT_subset_stageT hX.1, ⟨hX.2.1.le, hX.2.2.le⟩⟩
  intro X hX
  apply interior_maximal hsub hO
  exact ⟨hs hX.1, cell_child_strict e d hX.2⟩

theorem frontier_misses_next {P : List Bool → Set (List Step)} (hP : IsPathDesign P)
    {e : List Bool} {p : List Step} (hp : p ∈ P e) :
    Disjoint (frontier (piece4 e p)) (stage4 P (e.length + 1)) := by
  rw [Set.disjoint_left]
  intro X hfront hstage
  change X ∈ closure (piece4 e p) ∧ X ∉ interior (piece4 e p) at hfront
  obtain ⟨e', he', p', hp', hX'⟩ := mem_stage4.mp hstage
  obtain ⟨f, d, rfl⟩ : ∃ (f : List Bool) (d : Bool), e' = f ++ [d] := by
    rcases List.eq_nil_or_concat e' with h | ⟨f, d, h⟩
    · simp [h] at he'
    · exact ⟨f, d, by rw [h, List.concat_eq_append]⟩
  have hlen : f.length = e.length := by simpa using he'
  obtain ⟨q, hq, hqsub⟩ := child_interior hP f d hp'
  have hi : X ∈ interior (piece4 f q) := hqsub hX'
  by_cases h : f = e ∧ q = p
  · rcases h with ⟨rfl, rfl⟩
    exact hfront.2 hi
  · have hd := piece4_disjoint hP hlen hq hp (by
      by_contra hn
      apply h
      push Not at hn
      exact hn)
    exact Set.disjoint_left.mp hd (interior_subset hi)
      ((isCompact_piece4 e p).isClosed.closure_subset hfront.1)
#print axioms Review.frontier_misses_next
end Review
