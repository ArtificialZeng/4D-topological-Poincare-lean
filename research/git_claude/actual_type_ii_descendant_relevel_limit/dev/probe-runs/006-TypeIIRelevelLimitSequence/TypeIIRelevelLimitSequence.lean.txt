import TypeIIRelevelLimitTarget
import TypeIIRelevelStep

/-!
# CL-ACTUAL-TYPE-II-DESCENDANT-RELEVEL-LIMIT: the SAME sequence (module Sequence)

* `StepRel` is the full transition relation of the frozen `relevelStepTarget`.
* `State j` is a stage together with its invariant.
* `stepQ` is the ONE choice from `relevelStep_holds`. `next` and the radius `seqR` both come from that SAME choice.
* `seqState` builds the stages by dependent `Nat.rec`.
* `seq_step` gives every transition clause for consecutive stages and the SAME radius.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRelevelStep

open Set Metric Filter Topology
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece eqDesc0)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth)

/-! ### Sequence -/

/-- The full transition relation of the frozen relevel step, for consecutive states and a radius. -/
def StepRel (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (e : List Bool) (j : ℕ) (θ : ℝ × ℝ → ℝ)
    (b : Bool × Desc T D w j → ℝ) (ε : ℝ) (θ' : ℝ × ℝ → ℝ) (b' : Bool × Desc T D w (j + 1) → ℝ) (ε' r : ℝ) :
    Prop :=
  StageInv T D w e (j + 1) θ' b' ε' ∧ 0 < r ∧ ε' ≤ ε / 2 ∧
  (∀ i : Bool × Desc T D w (j + 1), |b' i - b (i.1, par T D w j i.2)| < ε) ∧
  (∀ i : Bool × Desc T D w (j + 1), (descPiece T D w (gapCentre e) (j + 1) i).Nonempty →
    thickening r (descPiece T D w (gapCentre e) (j + 1) i) ⊆
      interior (descPiece T D w (gapCentre e) j (i.1, par T D w j i.2))) ∧
  (∀ p, (∀ i : Bool × Desc T D w j, p ∉ interior (descPiece T D w (gapCentre e) j i)) → θ' p = θ p) ∧
  (∀ p, (∀ i : Bool × Desc T D w (j + 1), (descPiece T D w (gapCentre e) (j + 1) i).Nonempty →
    p ∉ thickening r (descPiece T D w (gapCentre e) (j + 1) i)) → θ' p = θ p) ∧
  (∀ p, |θ' p - θ p| ≤ ε)

/-- A stage: a height, values and scale with the invariant. -/
structure State (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (e : List Bool) (j : ℕ) where
  θ : ℝ × ℝ → ℝ
  b : Bool × Desc T D w j → ℝ
  ε : ℝ
  inv : StageInv T D w e j θ b ε

variable {T : LevelTree} {D : ℕ} {w : Vertex T (D + 1)} {e : List Bool}

theorem step_exists {j : ℕ} (s : State T D w e j) :
    ∃ q : (ℝ × ℝ → ℝ) × (Bool × Desc T D w (j + 1) → ℝ) × ℝ × ℝ,
      StepRel T D w e j s.θ s.b s.ε q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  obtain ⟨θ', b', ε', r, h⟩ := relevelStep_holds T D w e j s.θ s.b s.ε s.inv
  exact ⟨(θ', b', ε', r), h⟩

/-- The ONE chosen step from a stage. -/
def stepQ {j : ℕ} (s : State T D w e j) : (ℝ × ℝ → ℝ) × (Bool × Desc T D w (j + 1) → ℝ) × ℝ × ℝ :=
  Classical.choose (step_exists s)

theorem stepQ_spec {j : ℕ} (s : State T D w e j) :
    StepRel T D w e j s.θ s.b s.ε (stepQ s).1 (stepQ s).2.1 (stepQ s).2.2.1 (stepQ s).2.2.2 :=
  Classical.choose_spec (step_exists s)

/-- The next stage, from the SAME chosen step. -/
def next {j : ℕ} (s : State T D w e j) : State T D w e (j + 1) :=
  ⟨(stepQ s).1, (stepQ s).2.1, (stepQ s).2.2.1, (stepQ_spec s).1⟩

/-- The stages, by dependent recursion. -/
def seqState (s0 : State T D w e 0) (j : ℕ) : State T D w e j :=
  Nat.rec (motive := fun j => State T D w e j) s0 (fun _ s => next s) j

/-- The radius of step `j`, from the SAME chosen step. -/
def seqR (s0 : State T D w e 0) (j : ℕ) : ℝ := (stepQ (seqState s0 j)).2.2.2

theorem seq_step (s0 : State T D w e 0) (j : ℕ) :
    StepRel T D w e j (seqState s0 j).θ (seqState s0 j).b (seqState s0 j).ε (seqState s0 (j + 1)).θ
      (seqState s0 (j + 1)).b (seqState s0 (j + 1)).ε (seqR s0 j) :=
  stepQ_spec (seqState s0 j)

end Poincare4D.ActualTypeIIRelevelStep
