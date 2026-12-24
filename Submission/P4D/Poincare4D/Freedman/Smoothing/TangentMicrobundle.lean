import Submission.P4D.Port436
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Algebra.Group.Basic

noncomputable section

/-!+# Microbundles as neighbourhood data, and the actual tangent microbundle

Only neighbourhoods of the section are trivialized. A chart target is an open
neighbourhood of the zero section over its base open set, not necessarily the
whole product. This is the local-germ formulation of microbundle charts.
No assertion of global triviality is part of `Microbundle`.
-/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing
open Set Topology
open scoped ContinuousMap

universe u v w

/-- A representative of a microbundle germ. The topology on the total space is
fixed in advance. The local charts impose no conditions away from the section.
For an n-dimensional real microbundle take `E = EuclideanSpace ℝ (Fin n)`.
The open target need only contain the zero section over `base`.
-/
structure Microbundle (E : Type v) (B : Type u) (T : Type w)
    [TopologicalSpace E] [Zero E] [TopologicalSpace B] [TopologicalSpace T] where
  sectionMap : C(B, T)
  projection : C(T, B)
  projection_section : ∀ b, projection (sectionMap b) = b
  localChart : ∀ b : B, ∃ (base : TopologicalSpace.Opens B)
    (chart : OpenPartialHomeomorph T (B × E)),
    b ∈ base ∧
    (∀ x ∈ base, sectionMap x ∈ chart.source) ∧
    (∀ z ∈ chart.source, projection z ∈ base) ∧
    (∀ z ∈ chart.source, (chart z).1 = projection z) ∧
    (∀ x ∈ base, chart (sectionMap x) = (x, 0)) ∧
    (∀ z ∈ chart.target, z.1 ∈ base)

section TangentChart
variable {E : Type v} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
variable {M : Type u} [TopologicalSpace M]

/-- The chart `(x,y) ↦ (x, e y - e x)` for the tangent microbundle.
Its source is exactly `e.source × e.source`; its target is precisely the
open set where `x ∈ e.source` and `v + e x ∈ e.target`.
-/
def tangentChart (e : OpenPartialHomeomorph M E) :
    OpenPartialHomeomorph (M × M) (M × E) where
  toFun z := (z.1, e z.2 - e z.1)
  invFun z := (z.1, e.symm (z.2 + e z.1))
  source := e.source ×ˢ e.source
  target := {z | z.1 ∈ e.source ∧ z.2 + e z.1 ∈ e.target}
  map_source' := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨hx, by simpa only [sub_add_cancel] using e.map_source hy⟩
  map_target' := by
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    exact ⟨hx, e.map_target hv⟩
  left_inv' := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change (x, e.symm (e y - e x + e x)) = (x, y)
    rw [sub_add_cancel, e.left_inv hy]
  right_inv' := by
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    change (x, e (e.symm (v + e x)) - e x) = (x, v)
    rw [e.right_inv hv, add_sub_cancel_right]
  open_source := e.open_source.prod e.open_source
  open_target := by
    have hc : ContinuousOn (fun z : M × E => z.2 + e z.1)
        (Prod.fst ⁻¹' e.source) :=
      continuous_snd.continuousOn.add
        (e.continuousOn.comp continuous_fst.continuousOn (fun _ h => h))
    exact hc.isOpen_inter_preimage (e.open_source.preimage continuous_fst) e.open_target
  continuousOn_toFun := by
    exact continuous_fst.continuousOn.prodMk
      ((e.continuousOn.comp continuous_snd.continuousOn (fun _ h => (by exact h.2))).sub
        (e.continuousOn.comp continuous_fst.continuousOn (fun _ h => h.1)))
  continuousOn_invFun := by
    exact continuous_fst.continuousOn.prodMk
      (e.continuousOn_symm.comp
        (continuous_snd.continuousOn.add
          (e.continuousOn.comp continuous_fst.continuousOn (fun _ h => h.1)))
        (fun _ h => h.2))

@[simp] theorem tangentChart_apply (e : OpenPartialHomeomorph M E) (z : M × M) :
    tangentChart e z = (z.1, e z.2 - e z.1) := rfl

@[simp] theorem tangentChart_symm_apply (e : OpenPartialHomeomorph M E) (z : M × E) :
    (tangentChart e).symm z = (z.1, e.symm (z.2 + e z.1)) := rfl

@[simp] theorem tangentChart_source (e : OpenPartialHomeomorph M E) :
    (tangentChart e).source = e.source ×ˢ e.source := rfl

@[simp] theorem tangentChart_target (e : OpenPartialHomeomorph M E) :
    (tangentChart e).target = {z | z.1 ∈ e.source ∧ z.2 + e z.1 ∈ e.target} := rfl

/-- Every point of the whole local diagonal goes to zero, not just the chart centre. -/
@[simp] theorem tangentChart_diagonal (e : OpenPartialHomeomorph M E) (x : M) :
    tangentChart e (x, x) = (x, 0) := by simp

/-- Projection is preserved even by the total extension of the chart function. -/
@[simp] theorem tangentChart_fst (e : OpenPartialHomeomorph M E) (z : M × M) :
    (tangentChart e z).1 = z.1 := rfl

/-- The actual tangent microbundle: total space `M × M`, diagonal section,
first projection, and local difference coordinates from the existing atlas.
It uses no smoothness, separation, countability, or global triviality assumption. -/
def tangentMicrobundle [ChartedSpace E M] : Microbundle E M (M × M) where
  sectionMap := ⟨fun x => (x, x), continuous_id.prodMk continuous_id⟩
  projection := ⟨Prod.fst, continuous_fst⟩
  projection_section _ := rfl
  localChart b := by
    let e := chartAt E b
    refine ⟨⟨e.source, e.open_source⟩, tangentChart e, mem_chart_source E b,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact ⟨hx, hx⟩
    · intro z hz
      exact hz.1
    · intro z _
      rfl
    · intro x _
      exact tangentChart_diagonal e x
    · intro z hz
      exact hz.1

@[simp] theorem tangentMicrobundle_section [ChartedSpace E M] (x : M) :
    (tangentMicrobundle (E := E) (M := M)).sectionMap x = (x, x) := rfl

@[simp] theorem tangentMicrobundle_projection [ChartedSpace E M] (z : M × M) :
    (tangentMicrobundle (E := E) (M := M)).projection z = z.1 := rfl

/-- Changing the atlas on the SAME topology does not change the tangent
microbundle representative. Only the proof of its local chart property uses
the atlas; the section and projection are identical. -/
theorem tangentMicrobundle_independent_atlas (c d : ChartedSpace E M) :
    (letI : ChartedSpace E M := c; tangentMicrobundle (E := E) (M := M)) =
      (letI : ChartedSpace E M := d; tangentMicrobundle (E := E) (M := M)) := rfl

end TangentChart
end PunctureSmoothing
