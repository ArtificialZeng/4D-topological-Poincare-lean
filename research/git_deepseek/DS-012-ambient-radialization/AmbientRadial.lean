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


/-- **Step 2**: around each center there is a small closed ball (in `E4`) that avoids the origin,
lies inside the chosen neighborhood (as points of `P0`) and stays inside the bound. -/
theorem exists_ball (q : P0) (U : Set P0) (hU : IsOpen U) (hq : q ∈ U)
    (hcl : closure U ⊆ boundSet) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ z : E4, z ∈ Metric.closedBall (q : E4) ε → z ≠ 0) ∧
      (∀ z : E4, ∀ hz : z ≠ 0, z ∈ Metric.closedBall (q : E4) ε →
        (⟨z, by simpa using hz⟩ : P0) ∈ U) ∧
      (∀ z : E4, z ∈ Metric.closedBall (q : E4) ε → ‖z‖ < bound) := by
  classical
  have hqne : (q : E4) ≠ 0 := q.2
  have hqbound : ‖(q : E4)‖ < bound := hcl (subset_closure hq)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp hU q hq
  have hnq : 0 < ‖(q : E4)‖ := norm_pos_iff.mpr hqne
  have hbq : 0 < bound - ‖(q : E4)‖ := sub_pos.mpr hqbound
  set ε : ℝ := min (ρ / 2) (min (‖(q : E4)‖ / 2) ((bound - ‖(q : E4)‖) / 2)) with hεdef
  have hε : 0 < ε := by
    rw [hεdef]
    positivity
  have hερ : ε ≤ ρ / 2 := by rw [hεdef]; exact min_le_left _ _
  have hεq : ε ≤ ‖(q : E4)‖ / 2 := by
    rw [hεdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hεb : ε ≤ (bound - ‖(q : E4)‖) / 2 := by
    rw [hεdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨ε, hε, ?_, ?_, ?_⟩
  · intro z hz h0
    have h1 : dist z (q : E4) ≤ ε := Metric.mem_closedBall.mp hz
    have h2 : ‖z‖ = 0 := by rw [h0]; exact norm_zero
    have h4 : ‖(q : E4)‖ ≤ ‖z‖ + dist z (q : E4) := by
      have h := norm_sub_le z (z - (q : E4))
      rw [show z - (z - (q : E4)) = (q : E4) by abel] at h
      rwa [dist_eq_norm]
    linarith
  · intro z hz hzmem
    have h1 : dist z (q : E4) ≤ ε := Metric.mem_closedBall.mp hzmem
    have h3 : dist (⟨z, by simpa using hz⟩ : P0) q ≤ ρ / 2 := by
      show dist z (q : E4) ≤ ρ / 2
      exact h1.trans hερ
    apply hρU
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt h3 (by linarith)
  · intro z hz
    have h1 : dist z (q : E4) ≤ ε := Metric.mem_closedBall.mp hz
    have h3 : dist z (q : E4) ≤ (bound - ‖(q : E4)‖) / 2 := h1.trans hεb
    have h4 : ‖z‖ ≤ ‖(q : E4)‖ + dist z (q : E4) := by
      have h := norm_sub_le (q : E4) (z - (q : E4))
      rw [show (q : E4) - (z - (q : E4)) = (q : E4) + ((q : E4) - z) by abel] at h
      have h' : ‖z‖ = ‖(q : E4) + (z - (q : E4))‖ := by abel_nf
      rw [h'] 
      calc ‖(q : E4) + (z - (q : E4))‖ ≤ ‖(q : E4)‖ + ‖z - (q : E4)‖ := norm_add_le _ _
        _ = ‖(q : E4)‖ + dist z (q : E4) := by rw [dist_eq_norm]
    linarith

end DSTubeModel
