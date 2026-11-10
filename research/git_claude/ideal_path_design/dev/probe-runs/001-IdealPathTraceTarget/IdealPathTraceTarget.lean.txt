import IdealCleanTraceTarget

/-!
# Ideal design P1: the clean meridian trace for paths (frozen target)

Specification `research/git_claude/ideal_path_design/SPEC.md` §2–§3. The ideal one-step chart `idealStep sign k`
uses only the valence `n`, the port `k` and the single bit `sign k`. So a step is `(n, k, s)`, a path is a list of
steps with the outermost step first, and the tube of a path is `pathMap l '' stageT`. Nothing ties the paths to one
tree: this is the form needed when different Cantor branches carry different trees (Freedman 1982, pp. 398–402).

* `anglesFrom e α`: the angles reached from `α` by `e` of the two maps `branch b`, the first step applied first.
* `pathScale l`: the product of the child scales `childC · wtr` of the steps.

**`idealPathTraceTarget`.**
1. For every path `l` and `α ∈ goodAngles`: the angles are finite and good; the tube of `l` meets the meridian disk
   at `α + idealShift` in exactly the meridian disks at `β + idealShift`, `β ∈ anglesFrom l.length α`; each is a
   round disk by a similarity `ζ ↦ c + pathScale l • U ζ`; different angles give disjoint disks;
   `0 < pathScale l ≤ (7/8192)^l.length`; `pathMap l` is injective on the frame, maps it into itself, and strictly
   inside when `l ≠ []`.
2. Siblings: after a common head, two steps with the same valence and different ports give disjoint tubes, whatever
   follows them.
3. A longer path lies in the tube of each of its heads, and its meridian disks lie in the OPEN meridian disks of the
   head.
4. `anglesFrom (e + e') α = ⋃ β ∈ anglesFrom e α, anglesFrom e' β`.

Not claimed: path designs, heights, disks, decompositions, shrinking, standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking.Whitehead (stageT wtr)
open Poincare4D.ActualDesignOpenCharts (childC)

/-- A step of an ideal path: a valence, a port and the sign bit of that port. -/
structure Step where
  n : ℕ
  k : Fin n
  s : Bool

/-- The chart of a step: the ideal one-step chart of port `k` with sign bit `s`. -/
def stepMap (st : Step) : OpenPartialHomeomorph (Real.Angle × ℂ) (Real.Angle × ℂ) :=
  idealStep (fun _ => st.s) st.k

/-- The composite chart of a path, outermost step first: `pathMap [] = id` and
`pathMap (st :: l) = stepMap st ∘ pathMap l`. -/
def pathMap (l : List Step) : Real.Angle × ℂ → Real.Angle × ℂ :=
  l.foldr (fun st f => stepMap st ∘ f) id

/-- The scale of a step. -/
def stepScale (st : Step) : ℝ := childC (n := st.n) * wtr

/-- The scale of a path. -/
def pathScale (l : List Step) : ℝ := l.foldr (fun st r => stepScale st * r) 1

/-- The angles reached from `α` in `e` steps, the first step applied first: `anglesFrom 0 α = {α}` and
`anglesFrom (e + 1) α = ⋃ b, anglesFrom e (branch b α)`. -/
def anglesFrom (e : ℕ) : ℝ → Set ℝ :=
  Nat.rec (motive := fun _ => ℝ → Set ℝ) (fun α => {α}) (fun _ F α => ⋃ b : Bool, F (branch b α)) e

/-- **The clean meridian trace for paths.** -/
def idealPathTraceTarget : Prop :=
  -- (1) the trace of one path
  (∀ (l : List Step) (α : ℝ), α ∈ goodAngles →
    (anglesFrom l.length α).Finite ∧ anglesFrom l.length α ⊆ goodAngles ∧
    pathMap l '' stageT ∩ {x | x.1 = ((α + idealShift : ℝ) : Real.Angle)} =
      ⋃ β ∈ anglesFrom l.length α, pathMap l '' meridian β ∧
    (∀ β ∈ anglesFrom l.length α, ∃ (c : ℂ) (U : ℂ ≃ₗᵢ[ℝ] ℂ), ∀ ζ : ℂ,
      pathMap l (((β + idealShift : ℝ) : Real.Angle), ζ) =
        (((α + idealShift : ℝ) : Real.Angle), c + pathScale l • U ζ)) ∧
    (∀ β ∈ anglesFrom l.length α, ∀ β' ∈ anglesFrom l.length α, β ≠ β' →
      Disjoint (pathMap l '' meridian β) (pathMap l '' meridian β')) ∧
    0 < pathScale l ∧ pathScale l ≤ (7 / 8192) ^ l.length ∧
    InjOn (pathMap l) stageT ∧ MapsTo (pathMap l) stageT stageT ∧
    (l ≠ [] → ∀ x ∈ stageT, ‖(pathMap l x).2‖ < 2)) ∧
  -- (2) siblings
  (∀ (q : List Step) (st st' : Step) (r r' : List Step), st.n = st'.n → (st.k : ℕ) ≠ (st'.k : ℕ) →
    Disjoint (pathMap (q ++ st :: r) '' stageT) (pathMap (q ++ st' :: r') '' stageT)) ∧
  -- (3) a longer path lies inside its heads
  (∀ q r : List Step, pathMap (q ++ r) '' stageT ⊆ pathMap q '' stageT) ∧
  (∀ (q r : List Step) (α : ℝ), α ∈ goodAngles → r ≠ [] →
    ∀ β ∈ anglesFrom q.length α, ∀ γ ∈ anglesFrom r.length β,
      pathMap (q ++ r) '' meridian γ ⊆ pathMap q '' openMeridian β) ∧
  -- (4) the angles compose
  (∀ (e e' : ℕ) (α : ℝ), anglesFrom (e + e') α = ⋃ β ∈ anglesFrom e α, anglesFrom e' β)

end Poincare4D.IdealDesign
