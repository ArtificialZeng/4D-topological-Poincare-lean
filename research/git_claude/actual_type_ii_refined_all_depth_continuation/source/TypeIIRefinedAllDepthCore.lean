import TypeIIRefinedAllDepthStep
import TypeIIRefinedDepthOneRelevelCore

/-!
# CL-ACTUAL-TYPE-II-REFINED-ALL-DEPTH-CONTINUATION: the recursive continuation from the SAME θ₂

`refinedAllDepth_holds : originalRefinedAllDepthContinuationTarget`.

- **The predecessor.** `refinedRelevel_holds` is invoked ONCE and its whole tuple is kept.
- **The initial stage** is the SAME `(θ₂, b₂, ε₂)`. Stage 0 is literally the accepted `Refined` / `refinedK`.
- **The steps.** Each step is the ONE chosen `stepQ` of `step_exists`, giving the next height, values, scale and its
  radius together. The stages are built by dependent `Nat.rec`.
- **The budgets.** Dyadic decay and telescoping follow by induction. Outside-fixedness follows from composed strict
  nesting. The final bound uses `2 ε₂ ≤ ε₀` and `|θ₂ − θ₁| ≤ ε₀`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRefinedAllDepth

open Set Metric Topology
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece eqDesc0)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth)

/-- A stage: a height, values and scale with the frozen invariant. -/
structure State (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (e : List Bool) (n : ℕ) where
  Θ : ℝ × ℝ → ℝ
  b : RefinedAt T D w n → ℝ
  η : ℝ
  inv : StageOK T D w e n Θ b η

variable {T : LevelTree} {D : ℕ} {w : Vertex T (D + 1)} {e : List Bool}

/-- The ONE chosen step from a stage. -/
def stepQ {n : ℕ} (s : State T D w e n) : (ℝ × ℝ → ℝ) × (RefinedAt T D w (n + 1) → ℝ) × ℝ × ℝ :=
  Classical.choose (step_exists T D w e n s.Θ s.b s.η s.inv)

theorem stepQ_spec {n : ℕ} (s : State T D w e n) :
    StepRel T D w e n s.Θ s.b s.η (stepQ s).1 (stepQ s).2.1 (stepQ s).2.2.1 (stepQ s).2.2.2 :=
  Classical.choose_spec (step_exists T D w e n s.Θ s.b s.η s.inv)

/-- The next stage, from the SAME chosen step. -/
def next {n : ℕ} (s : State T D w e n) : State T D w e (n + 1) :=
  ⟨(stepQ s).1, (stepQ s).2.1, (stepQ s).2.2.1, (stepQ_spec s).1⟩

/-- The stages, by dependent recursion. -/
def seqState (s0 : State T D w e 0) (n : ℕ) : State T D w e n :=
  Nat.rec (motive := fun n => State T D w e n) s0 (fun _ s => next s) n

/-- The radius of step `n`, from the SAME chosen step. -/
def seqR (s0 : State T D w e 0) (n : ℕ) : ℝ := (stepQ (seqState s0 n)).2.2.2

theorem seq_step (s0 : State T D w e 0) (n : ℕ) :
    StepRel T D w e n (seqState s0 n).Θ (seqState s0 n).b (seqState s0 n).η (seqState s0 (n + 1)).Θ
      (seqState s0 (n + 1)).b (seqState s0 (n + 1)).η (seqR s0 n) :=
  stepQ_spec (seqState s0 n)

theorem seq_decay (s0 : State T D w e 0) (n : ℕ) :
    ∀ m : ℕ, (seqState s0 (n + m)).η ≤ (seqState s0 n).η * (1 / 2 : ℝ) ^ m
  | 0 => by simp
  | m + 1 => by
    have h1 := (seq_step s0 (n + m)).2.2.1
    have h2 := seq_decay s0 n m
    rw [pow_succ]
    show (seqState s0 (n + m + 1)).η ≤ _
    nlinarith

theorem seq_tele (s0 : State T D w e 0) (n : ℕ) :
    ∀ (m : ℕ) (x : ℝ × ℝ), |(seqState s0 (n + m)).Θ x - (seqState s0 n).Θ x| ≤
      2 * (seqState s0 n).η - 2 * (seqState s0 (n + m)).η
  | 0, x => by simp
  | m + 1, x => by
    have hst := seq_step s0 (n + m)
    have h1 := hst.2.2.1
    have hM := hst.2.2.2.2.2.2.2 x
    have ih := seq_tele s0 n m x
    show |(seqState s0 (n + m + 1)).Θ x - (seqState s0 n).Θ x| ≤ 2 * (seqState s0 n).η - 2 * (seqState s0 (n + m + 1)).η
    calc |(seqState s0 (n + m + 1)).Θ x - (seqState s0 n).Θ x|
        ≤ |(seqState s0 (n + m + 1)).Θ x - (seqState s0 (n + m)).Θ x| +
          |(seqState s0 (n + m)).Θ x - (seqState s0 n).Θ x| := abs_sub_le _ _ _
      _ ≤ (seqState s0 (n + m)).η + (2 * (seqState s0 n).η - 2 * (seqState s0 (n + m)).η) := add_le_add hM ih
      _ ≤ 2 * (seqState s0 n).η - 2 * (seqState s0 (n + m + 1)).η := by linarith

/-- Every later refined interior lies in an initial refined interior. -/
theorem interior_root (L : ℝ) : ∀ (n : ℕ) (q : RefinedAt T D w n),
    ∃ q₀ : RefinedAt T D w 0, interior (pieceAt T D w L n q) ⊆ interior (pieceAt T D w L 0 q₀)
  | 0, q => ⟨q, subset_rfl⟩
  | n + 1, q => by
    obtain ⟨q₀, hq₀⟩ := interior_root L n (parentAt T D w n q)
    exact ⟨q₀, interior_subset.trans (((allDepth_geometry T D w L).2.2.2 n q).trans hq₀)⟩

theorem seq_outside (s0 : State T D w e 0) :
    ∀ (n : ℕ) (x : ℝ × ℝ), (∀ q : RefinedAt T D w 0, x ∉ interior (pieceAt T D w (gapCentre e) 0 q)) →
      (seqState s0 n).Θ x = s0.Θ x
  | 0, _, _ => rfl
  | n + 1, x, hx => by
    rw [(seq_step s0 n).2.2.2.2.2.1 x (fun q hq => by
      obtain ⟨q₀, hq₀⟩ := interior_root (gapCentre e) n q
      exact hx q₀ (hq₀ hq))]
    exact seq_outside s0 n x hx

/-- **The SAME refined depth-one tuple with the all-depth geometry and the recursive continuation** (frozen
`originalRefinedAllDepthContinuationTarget`). -/
theorem refinedAllDepth_holds : originalRefinedAllDepthContinuationTarget := by
  intro T D w e ε hε
  obtain ⟨h1, h2, h3, W, κ, θ₁, a, δ, c1, c2, c3, c4, c5, c6, c7, c8, c9, hδ, hm, c10, c11, c12, c13, c14, c15,
    c16, c17, c18, J, Fdisk, E, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, hid, ε₀, hinv, h4, h5,
    hKc, hKd, hUo, hKU, hUsub, hcov, θ₂, b₂, ε₂, r, hθ₂c, hb₂inj, hb₂ex, hb₂near, hθ₂K, hε₂pos, hε₂1, hr,
    hsep₂, hgap₂, hthick, hout, hout0, hM⟩ :=
    Poincare4D.ActualTypeIIRefinedRelevel.refinedRelevel_holds T D w e ε hε
  obtain ⟨hgeoK, hgeoD, hgeoC, hgeoN⟩ := allDepth_geometry T D w (gapCentre e)
  let s0 : State T D w e 0 := ⟨θ₂, b₂, ε₂, ⟨hθ₂c, hb₂inj, hb₂ex, hθ₂K, hε₂pos, hsep₂, hgap₂⟩⟩
  refine ⟨h1, h2, h3, W, κ, θ₁, a, δ, c1, c2, c3, c4, c5, c6, c7, c8, c9, hδ, hm, c10, c11, c12, c13, c14, c15,
    c16, c17, c18, J, Fdisk, E, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, hid, ε₀, hinv, h4, h5,
    hKc, hKd, hUo, hKU, hUsub, hcov, θ₂, b₂, ε₂, r, hθ₂c, hb₂inj, hb₂ex, hb₂near, hθ₂K, hε₂pos, hε₂1, hr,
    hsep₂, hgap₂, hthick, hout, hout0, hM, routing T D w, hgeoK, hgeoD, hgeoC, hgeoN,
    fun n => (seqState s0 n).Θ, fun n => (seqState s0 n).b, fun n => (seqState s0 n).η, seqR s0,
    rfl, rfl, rfl, fun n => (seqState s0 n).inv, fun n => ?_, fun n m => seq_decay s0 n m,
    fun n m x => seq_tele s0 n m x, fun n x hx => seq_outside s0 n x hx, fun n x => ?_⟩
  · obtain ⟨-, hr', hη', hnear, hthick', hout', hout'', hM'⟩ := seq_step s0 n
    exact ⟨hr', hη', hnear, hthick', hout', hout'', hM'⟩
  · have ht := seq_tele s0 0 n x
    rw [Nat.zero_add] at ht
    have hpos := (seqState s0 n).inv.2.2.2.2.1
    have h0 : (seqState s0 0).η = ε₂ := rfl
    have hΘ0 : (seqState s0 0).Θ x = θ₂ x := rfl
    rw [h0, hΘ0] at ht
    have hθ := hM x
    calc |(seqState s0 n).Θ x - θ₁ x| ≤ |(seqState s0 n).Θ x - θ₂ x| + |θ₂ x - θ₁ x| := abs_sub_le _ _ _
      _ ≤ (2 * ε₂ - 2 * (seqState s0 n).η) + ε₀ := add_le_add ht hθ
      _ ≤ 2 * ε₀ := by linarith

end Poincare4D.ActualTypeIIRefinedAllDepth
