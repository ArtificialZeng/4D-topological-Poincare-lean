import IdealDiskHolesTarget

/-!
# Ideal design P5b-3b: the limit elements meet the disks in at most one point (frozen target)

Specification `research/git_claude/ideal_path_design/SPEC.md` §7; Freedman 1982, §6 properties (3) and (4): no disk
meets a component of the limit set in more than one point, and no component meets two disks.

A height `t` is ON a word `e` when it lies on the side of every digit of `e` (`OnWord [] e t`). The words a height
is on form a chain under the prefix order. A limit element at the height `t` is given by a nested choice of tubes
along that chain:

* `limitSet t sel`: the points of `Ambient` at the height `t` whose space point lies in the tube `sel e` for every word
  `e` that `t` is on.

**`idealDiskLimitTarget`.** Under the hypotheses of `idealDiskDisjointTarget`: let `t` be on words of every
length, `sel e ∈ P e` for every word `e` that `t` is on, and `sel e` a prefix of `sel (e ++ [d])` along the chain. Then
`limitSet t sel` meets the union of all placed disks in at most one point.

(Heights that are on words of bounded length only are the points of closed gaps and their end points; the sets
over them belong to the closed holes, which `idealDiskHolesTarget` treats.)

Not claimed: that every component of the limit set of the design is contained in such a set (a statement about
the design, not about the disks), the decomposition, shrinking, standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking.Whitehead (stageT Ambient)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

/-- The limit set at the height `t` along a choice of tubes `sel`. -/
def limitSet (t : ℝ) (sel : List Bool → List Step) : Set Ambient :=
  {X | X.2.1 = t ∧ ∀ e : List Bool, OnWord [] e t → (X.1, X.2.2) ∈ pathMap (sel e) '' stageT}

/-- **The limit elements meet the disks in at most one point.** -/
def idealDiskLimitTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → (∀ e, ([] : List Step) ∉ P e) →
  ∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    (∀ e, ρ e < rightEndpoint e - leftEndpoint e) → IsDiskFamily P ρ ε κ W θ →
    ∀ (t : ℝ) (sel : List Bool → List Step),
      (∀ n : ℕ, ∃ e : List Bool, e.length = n ∧ OnWord [] e t) →
      (∀ e : List Bool, OnWord [] e t → sel e ∈ P e) →
      (∀ (e : List Bool) (d : Bool), OnWord [] (e ++ [d]) t → sel e <+: sel (e ++ [d])) →
      (limitSet t sel ∩ ⋃ e : List Bool, ⋃ p ∈ P e, placedDisk p (θ e p)).Subsingleton

end Poincare4D.IdealDesign
