import TypeIIRefinedAllDepthGeometry
import TypeIIRelevelStep

/-!
# CL-ACTUAL-TYPE-II-REFINED-ALL-DEPTH-CONTINUATION: one refined scalar step at any stage

`StageOK n Θ b η` is exactly the frozen per-stage invariant. `step_exists` produces ONE complete next tuple
`(Θ', b', η', r)` satisfying the frozen transition `StepRel`:
- **Rooms.** `U q = interior (pieceAt n (parentAt n q))`. They are open, and they contain every `pieceAt (n + 1) q` by
  strict nesting. `Θ` is constant on them because it is constant on the whole closed parent piece.
- **Exits.** `exists_exitLevels_near` at each parent value (radius `η`, forbidden set `∅`), coded by
  `Fintype.equivFin`.
- **The perturbation.** `exists_relevel_finset` on the nonempty next pieces, with `M = η`.
- **Scales.** `exists_sep` and `common_margin` at depth `e.length + (n + 1) + 4`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRefinedAllDepth

open Set Metric Topology
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre)

/-- The frozen per-stage invariant. -/
def StageOK (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (e : List Bool) (n : ℕ) (Θ : ℝ × ℝ → ℝ)
    (b : RefinedAt T D w n → ℝ) (η : ℝ) : Prop :=
  Continuous Θ ∧ Function.Injective b ∧
  (∀ q : RefinedAt T D w n, b q ∈ cantorExitLevels) ∧
  (∀ q : RefinedAt T D w n, ∀ x ∈ pieceAt T D w (gapCentre e) n q, Θ x = b q) ∧
  0 < η ∧
  (∀ q q' : RefinedAt T D w n, q ≠ q' → 8 * η ≤ |b q - b q'|) ∧
  (∀ (q : RefinedAt T D w n) (y : ℝ), |y - b q| < 4 * η →
    ∀ v : List Bool, v.length < e.length + n + 4 → y ∉ closedGap v)

/-- The frozen transition from stage `n` to stage `n + 1`, with the step's radius. -/
def StepRel (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (e : List Bool) (n : ℕ) (Θ : ℝ × ℝ → ℝ)
    (b : RefinedAt T D w n → ℝ) (η : ℝ) (Θ' : ℝ × ℝ → ℝ) (b' : RefinedAt T D w (n + 1) → ℝ) (η' r : ℝ) : Prop :=
  StageOK T D w e (n + 1) Θ' b' η' ∧ 0 < r ∧ η' ≤ η / 2 ∧
  (∀ q : RefinedAt T D w (n + 1), |b' q - b (parentAt T D w n q)| < η) ∧
  (∀ q : RefinedAt T D w (n + 1), (pieceAt T D w (gapCentre e) (n + 1) q).Nonempty →
    thickening r (pieceAt T D w (gapCentre e) (n + 1) q) ⊆
      interior (pieceAt T D w (gapCentre e) n (parentAt T D w n q))) ∧
  (∀ x, (∀ q : RefinedAt T D w n, x ∉ interior (pieceAt T D w (gapCentre e) n q)) → Θ' x = Θ x) ∧
  (∀ x, (∀ q : RefinedAt T D w (n + 1), (pieceAt T D w (gapCentre e) (n + 1) q).Nonempty →
    x ∉ thickening r (pieceAt T D w (gapCentre e) (n + 1) q)) → Θ' x = Θ x) ∧
  (∀ x, |Θ' x - Θ x| ≤ η)

theorem finite_refinedAt (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (n : ℕ) : Finite (RefinedAt T D w n) := by
  unfold RefinedAt
  infer_instance

/-- **One refined scalar step at any stage.** -/
theorem step_exists (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (e : List Bool) (n : ℕ) (Θ : ℝ × ℝ → ℝ)
    (b : RefinedAt T D w n → ℝ) (η : ℝ) (hS : StageOK T D w e n Θ b η) :
    ∃ p : (ℝ × ℝ → ℝ) × (RefinedAt T D w (n + 1) → ℝ) × ℝ × ℝ,
      StepRel T D w e n Θ b η p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  classical
  obtain ⟨hΘc, -, hbex, hΘb, hη, hsep, -⟩ := hS
  obtain ⟨hKc, hKd, -, hnest⟩ := allDepth_geometry T D w (gapCentre e)
  have : Finite (RefinedAt T D w (n + 1)) := finite_refinedAt T D w (n + 1)
  have : Fintype (RefinedAt T D w (n + 1)) := Fintype.ofFinite _
  choose y hyinj hy using fun p : RefinedAt T D w n =>
    Poincare4D.BingShrinking.Whitehead.CantorExit.exists_exitLevels_near (hbex p).1.1 hη (∅ : Finset ℝ)
  let P := parentAt T D w n
  let code : RefinedAt T D w (n + 1) → ℕ := fun q => ((Fintype.equivFin (RefinedAt T D w (n + 1)) q : Fin _) : ℕ)
  let b' : RefinedAt T D w (n + 1) → ℝ := fun q => y (P q) (code q)
  have hb'near : ∀ q, |b' q - b (P q)| < η := fun q => (hy _ _).2.1
  have hb'ex : ∀ q, b' q ∈ cantorExitLevels := fun q => (hy _ _).1
  have hb'inj : Function.Injective b' := by
    intro q q' heq
    by_cases hp : P q = P q'
    · have e1 : y (P q) (code q) = y (P q) (code q') := by
        have : b' q' = y (P q) (code q') := by simp only [b', hp]
        rw [← this]; exact heq
      have hc := hyinj (P q) e1
      exact (Fintype.equivFin (RefinedAt T D w (n + 1))).injective (Fin.ext hc)
    · exfalso
      have s := hsep _ _ hp
      have n1 := abs_lt.1 (hb'near q)
      have n2 := abs_lt.1 (hb'near q')
      have : b' q = b' q' := heq
      rcases abs_cases (b (P q) - b (P q')) with ⟨hab, -⟩ | ⟨hab, -⟩ <;> rw [hab] at s <;> linarith
  let s : Finset (RefinedAt T D w (n + 1)) :=
    Finset.univ.filter (fun q => (pieceAt T D w (gapCentre e) (n + 1) q).Nonempty)
  have hc : ∀ q ∈ s, ∀ x ∈ interior (pieceAt T D w (gapCentre e) n (P q)), Θ x = b (P q) :=
    fun q _ x hx => hΘb (P q) x (interior_subset hx)
  obtain ⟨r, hr, hrU, Θ', hΘ'c, hΘ'K, hΘ'out, hΘ'M⟩ :=
    Poincare4D.BingShrinking.Whitehead.exists_relevel_finset (θ := Θ) hΘc s
      (K := pieceAt T D w (gapCentre e) (n + 1))
      (U := fun q => interior (pieceAt T D w (gapCentre e) n (P q))) (c := fun q => b (P q)) (v := b')
      (fun q _ => hKc (n + 1) q) (fun q hq => (Finset.mem_filter.1 hq).2) (fun _ _ => isOpen_interior)
      (fun q _ => hnest n q) hc (fun q _ q' _ hqq => hKd (n + 1) q q' hqq) hη.le (fun q _ => (hb'near q).le)
  obtain ⟨σ, hσ, hσsep⟩ := Poincare4D.ActualTypeIIRelevelStep.exists_sep hb'inj
  obtain ⟨ρ, hρ, hρgap⟩ := Poincare4D.ActualTypeIIFirstHeight.common_margin hb'ex (e.length + (n + 1) + 4)
  let η' := min (η / 2) (min (σ / 8) (ρ / 4))
  have hη'pos : 0 < η' := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hη'1 : η' ≤ η / 2 := min_le_left _ _
  have hη'2 : η' ≤ σ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hη'3 : η' ≤ ρ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨(Θ', b', η', r), ⟨hΘ'c, hb'inj, hb'ex, ?_, hη'pos, ?_, ?_⟩, hr, hη'1, hb'near, ?_, ?_, ?_, hΘ'M⟩
  · intro q x hx
    exact hΘ'K q (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨x, hx⟩⟩) x hx
  · intro q q' hqq
    have := hσsep q q' hqq
    linarith
  · intro q y' hy' v hv
    exact hρgap q y' (by linarith) v hv
  · intro q hq
    exact hrU q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩)
  · intro x hx
    refine hΘ'out x fun q hq hxq => ?_
    exact hx (P q) (hrU q hq hxq)
  · intro x hx
    exact hΘ'out x fun q hq => hx q (Finset.mem_filter.1 hq).2

end Poincare4D.ActualTypeIIRefinedAllDepth
