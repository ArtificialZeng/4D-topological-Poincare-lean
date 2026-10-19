import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Constructions

/-! Exact ambient frontier and interior consequences of an actual
half-space chart. The half-space membership must be proved for the full
set on the complete open chart source. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.HalfSpaceChartBoundary
open Set Topology

abbrev Spatial := (ℝ × ℝ) × ℝ

def halfSpace : Set Spatial := {p | 0 ≤ p.1.2}

theorem frontier_halfSpace : frontier halfSpace = {p : Spatial | p.1.2 = 0} := by
  have h := (isOpenMap_snd.comp isOpenMap_fst).preimage_frontier_eq_frontier_preimage
    (continuous_snd.comp continuous_fst : Continuous (fun p : Spatial => p.1.2)) (Ici (0:ℝ))
  rw [frontier_Ici] at h
  exact h.symm

theorem interior_halfSpace : interior halfSpace = {p : Spatial | 0 < p.1.2} := by
  have h := (isOpenMap_snd.comp isOpenMap_fst).preimage_interior_eq_interior_preimage
    (continuous_snd.comp continuous_fst : Continuous (fun p : Spatial => p.1.2)) (Ici (0:ℝ))
  rw [interior_Ici] at h
  exact h.symm

theorem mem_frontier_iff {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X Spatial) (A : Set X)
    (hA : ∀ x ∈ e.source, x ∈ A ↔ 0 ≤ (e x).1.2)
    {x : X} (hx : x ∈ e.source) : x ∈ frontier A ↔ (e x).1.2 = 0 := by
  have h : e.IsImage A halfSpace := fun {x} hx => (hA x hx).symm
  have hf := h.frontier hx
  rw [frontier_halfSpace] at hf
  exact hf.symm

theorem mem_interior_iff {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X Spatial) (A : Set X)
    (hA : ∀ x ∈ e.source, x ∈ A ↔ 0 ≤ (e x).1.2)
    {x : X} (hx : x ∈ e.source) : x ∈ interior A ↔ 0 < (e x).1.2 := by
  have h : e.IsImage A halfSpace := fun {x} hx => (hA x hx).symm
  have hi := h.interior hx
  rw [interior_halfSpace] at hi
  exact hi.symm

theorem image_frontier {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X Spatial) (A : Set X)
    (hA : ∀ x ∈ e.source, x ∈ A ↔ 0 ≤ (e x).1.2) :
    e '' (e.source ∩ frontier A) = e.target ∩ {p : Spatial | p.1.2 = 0} := by
  have h : e.IsImage A halfSpace := fun {x} hx => (hA x hx).symm
  simpa only [frontier_halfSpace] using h.frontier.image_eq

end Poincare4D.HalfSpaceChartBoundary
