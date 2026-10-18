import Mathlib.Topology.EMetricSpace.Paracompact
import DS003CorridorsReview
import CountableRadialSelection
import BoundedFinitePointMove
import LocallyFinitePasting

/-!
# DS-012: ambient radialization of the original centers

`E4 = ℝ^4`, `P0 = {0}ᶜ`, `q : ι → P0` an injective locally finite family of centers inside the bound
`5/16`.  This file builds, step by step, an actual `H : P0 ≃ₜ P0` fixing the complement of the bound,
keeping the centers inside the bound and putting them on pairwise disjoint whole positive rays, with
finitely many centers outside any `ε`-ball.

Step 1 (this file's first part): the separated locally finite open neighborhoods around the centers,
inside the bound, via the accepted `DisjointCorridors.exists_locallyFinite_disjoint_open_thickenings`.
-/

noncomputable section

set_option autoImplicit false

open Set Metric
open scoped Topology

namespace DSTubeModel

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The punctured space, the ambient space of the centers. -/
abbrev P0 := ({0}ᶜ : Set E4)

/-- The whole positive ray through a nonzero point. -/
def posRay (x : E4) : Set E4 := {y : E4 | ∃ t : ℝ, 0 < t ∧ y = t • x}

variable {ι : Type*} [Countable ι]

/-- The bound used by the task. -/
def bound : ℝ := 5 / 16

theorem bound_pos : 0 < bound := by norm_num [bound]

/-- The ball of radius `bound` (inside `E4`), as a subset of `P0`. -/
def boundSet : Set P0 := {x : P0 | ‖(x : E4)‖ < bound}

theorem mem_boundSet_iff {x : P0} : x ∈ boundSet ↔ ‖(x : E4)‖ < bound := Iff.rfl

/-- **Step 1**: separated locally finite open neighborhoods of the original centers, inside the
bound, with disjoint closures. -/
theorem exists_neighborhoods (q : ι → P0) (hinj : Function.Injective q)
    (hLF : LocallyFinite (fun i => ({q i} : Set P0)))
    (hbound : ∀ i, (q i) ∈ boundSet) :
    ∃ U : ι → Set P0, (∀ i, IsOpen (U i)) ∧ (∀ i, q i ∈ U i) ∧
      (∀ i, closure (U i) ⊆ boundSet) ∧
      (∀ i j, i ≠ j → Disjoint (closure (U i)) (closure (U j))) ∧
      LocallyFinite U := by
  classical
  have hS : ∀ i : ι, IsClosed ({q i} : Set P0) := fun i => isClosed_singleton
  have hdisj : ∀ i j : ι, i ≠ j → Disjoint ({q i} : Set P0) ({q j} : Set P0) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    simp only [Set.mem_singleton_iff] at hx hy
    exact hij (hinj (hx.symm.trans hy))
  have hW : ∀ _ : ι, IsOpen (boundSet : Set P0) :=
    fun _ => isOpen_lt (Continuous.norm continuous_subtype_val) continuous_const
  have hSW : ∀ i : ι, ({q i} : Set P0) ⊆ boundSet := by
    intro i x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact hbound i
  obtain ⟨U, hU, hSU, hcl, hdisjU, hLFU⟩ :=
    DisjointCorridors.exists_locallyFinite_disjoint_open_thickenings
      (fun i => ({q i} : Set P0)) (fun _ => boundSet) hS hLF hdisj hW hSW
  exact ⟨U, hU, fun i => hSU i (Set.mem_singleton _), hcl, hdisjU, hLFU⟩

end DSTubeModel
