import OriginalChartedNeatTubeFamily
open Set Function Topology Filter
open Poincare4D.ManifoldArcRealization
variable {α : Type} [TopologicalSpace α] {l : Filter α} {s : Set α} {p : α → Prop}
example (h : s ∈ l) : ∀ᶠ x in l, s x := by exact h
example (h : s ∈ l) : ∀ᶠ x in l, x ∈ s := by exact h
#check Filter.eventually_iff
#check Filter.eventually_mem_set
#check Filter.Eventually
#check Set.mem_union
#check Set.mem_union.mp
example (a b : Set α) (x : α) (h : x ∈ a ∪ b) : x ∈ a ∨ x ∈ b := by
  rw [Set.mem_union] at h
  exact h
example (A : α → α) (φ : ℝ → α) : ContinuousAt (fun u : ℝ => A (φ u)) 0 := by
  have h : ContinuousAt (A ∘ φ) 0 := sorry
  simpa [Function.comp_def] using h
#check Tendsto
#check Filter.Tendsto
