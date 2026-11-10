import IdealStepOneTarget
import PieceQuotient
import IdealStageShrink

/-!
# Ideal design I5c: Freedman §8 Step 1 for a path design (proof)

Proof of the frozen `idealStepOneTarget`: the pieces `piece4 e p`, `p ∈ P e`, form a piece system
(`isPieceSystem_stage`, from I5a), a Step 1 map is a quotient map of that piece system (`isStepOneMap_iff`) and the
stages shrink (I5b). The statement is then `pieceQuotient_holds` for this piece system.

Also proved, not part of the target: `stage4_succ_subset_interior`, every stage lies in the interior of the stage
before it (the padded cells nest in the interior of the height range, the tubes in the open tube).
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric
open Poincare4D.BingShrinking (DefiningSequenceData ShrinksInside)
open Poincare4D.BingShrinking.Whitehead (stageT Ambient)
open Poincare4D.PieceQuotient (pieceStage SamePiece IsPieceSystem IsPieceQuotient pieceQuotient_holds)

/-- The piece of an index. -/
def stagePiece (i : List Bool × List Step) : Set Ambient := piece4 i.1 i.2

section

variable {P : List Bool → Set (List Step)}

theorem isPieceSystem_stage (hP : IsPathDesign P) : IsPieceSystem (stageIdx P) stagePiece where
  finite := finite_stageIdx hP
  compact := fun _ a _ => isCompact_piece4 a.1 a.2
  connected := fun _ a _ => isConnected_piece4 a.1 a.2
  disjoint := by
    intro n a ha b hb hab
    refine piece4_disjoint hP (ha.1.trans hb.1.symm) ha.2 hb.2 ?_
    by_contra hcon
    have h1 : a.1 = b.1 := by
      by_contra h
      exact hcon (Or.inl h)
    have h2 : a.2 = b.2 := by
      by_contra h
      exact hcon (Or.inr h)
    exact hab (Prod.ext h1 h2)
  nest := by
    rintro n ⟨e', p'⟩ ⟨he', hp'⟩
    obtain ⟨e, d, rfl⟩ : ∃ (e : List Bool) (d : Bool), e' = e ++ [d] := by
      rcases List.eq_nil_or_concat e' with h | ⟨e, d, h⟩
      · rw [h] at he'
        simp at he'
      · exact ⟨e, d, by rw [h, List.concat_eq_append]⟩
    obtain ⟨p, hp, hsub⟩ := piece4_concat_subset hP e d hp'
    have hlen : e.length = n := by
      simp only [List.length_append, List.length_cons, List.length_nil] at he'
      omega
    exact ⟨(e, p), ⟨hlen, hp⟩, hsub⟩

theorem pieceStage_eq : pieceStage (stageIdx P) stagePiece = stage4 P :=
  funext fun n => (stage4_eq_biUnion n).symm

theorem samePiece_iff (n : ℕ) (x y : Ambient) :
    SamePiece (stageIdx P) stagePiece n x y ↔ SameStagePiece P n x y := by
  constructor
  · rintro ⟨⟨e, p⟩, ⟨h1, h2⟩, hx, hy⟩
    exact ⟨e, p, h1, h2, hx, hy⟩
  · rintro ⟨e, p, h1, h2, hx, hy⟩
    exact ⟨(e, p), ⟨h1, h2⟩, hx, hy⟩

theorem isStepOneMap_iff {Q : Type} [TopologicalSpace Q] (π : Ambient → Q) :
    IsStepOneMap P π ↔ IsPieceQuotient (stageIdx P) stagePiece π := by
  unfold IsStepOneMap IsPieceQuotient
  simp only [samePiece_iff]

/-- A stage lies in the interior of the stage before it. -/
theorem stage4_succ_subset_interior (hP : IsPathDesign P) (n : ℕ) : stage4 P (n + 1) ⊆ interior (stage4 P n) := by
  intro X hX
  obtain ⟨e', he', p', hp', hX'⟩ := mem_stage4.1 hX
  obtain ⟨e, d, rfl⟩ : ∃ (e : List Bool) (d : Bool), e' = e ++ [d] := by
    rcases List.eq_nil_or_concat e' with h | ⟨e, d, h⟩
    · rw [h] at he'
      simp at he'
    · exact ⟨e, d, by rw [h, List.concat_eq_append]⟩
  obtain ⟨p, hp, r, hr, rfl⟩ := hP.ext e d p' hp'
  have hlen : e.length = n := by
    simp only [List.length_append, List.length_cons, List.length_nil] at he'
    omega
  have hproj : Continuous fun Y : Ambient => ((Y.1, Y.2.2) : Real.Angle × ℂ) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hU : IsOpen {Y : Ambient | (Y.1, Y.2.2) ∈ pathMap p '' openT ∧ Y.2.1 ∈ Ioo (loN e) (hiN e)} :=
    ((pathMap_isOpen_image p isOpen_openT subset_rfl).preimage hproj).inter
      (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd))
  have hsub : {Y : Ambient | (Y.1, Y.2.2) ∈ pathMap p '' openT ∧ Y.2.1 ∈ Ioo (loN e) (hiN e)} ⊆ stage4 P n := by
    rintro Y ⟨hY1, hY2⟩
    exact mem_stage4.2 ⟨e, hlen, p, hp, image_mono openT_subset_stageT hY1, Ioo_subset_Icc_self hY2⟩
  refine interior_maximal hsub hU ⟨?_, ?_⟩
  · obtain ⟨y, hy, hXy⟩ := hX'.1
    refine ⟨pathMap r y, ⟨mem_univ _, mem_ball_zero_iff.2 (pathMap_norm_lt hr hy)⟩, ?_⟩
    rw [← hXy, pathMap_append, Function.comp_apply]
  · have h1 := win_arith e d
    have h2 := loN_lt_hiN (e ++ [d])
    have h3 : loN (e ++ [d]) ≤ X.2.1 ∧ X.2.1 ≤ hiN (e ++ [d]) := hX'.2
    unfold winLo winHi at h1
    constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

end

/-- **Step 1 for a path design.** -/
theorem idealStepOne_holds : idealStepOneTarget := by
  intro P hP
  obtain ⟨hex, hall⟩ := pieceQuotient_holds (stageIdx P) stagePiece (isPieceSystem_stage hP)
  refine ⟨?_, ?_⟩
  · obtain ⟨Q, inst, π, hq⟩ := hex
    exact ⟨Q, inst, π, (isStepOneMap_iff π).2 hq⟩
  · intro Q _ π hπ
    obtain ⟨h1, h2, h3, -, h4⟩ := hall π ((isStepOneMap_iff π).1 hπ)
    rw [pieceStage_eq] at h1 h2 h3 h4
    refine ⟨h1, h2, h3, fun m ε hε => ?_⟩
    obtain ⟨g, hg1, hg2, -⟩ := h4 ∅ (idealStageShrink_holds P hP) m ε hε
    exact ⟨g, hg1, hg2⟩

end Poincare4D.IdealDesign
