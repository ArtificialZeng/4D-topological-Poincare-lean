import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# DS-011 (proposed): ray charts, the manifold-layer interface

A `RayChart γ I` is a chart of `M` (from an open set `U` to the model `ℝ × E3`) that straightens the
ray `γ` to the axis on the parameter set `I`.  The slide/trumpet assembly builds larger and larger such
charts along a ray, using the model slide (`exists_slide`), its transplant through the chart, and the
trumpet chart for the tube's cone.
-/

open Set Metric

noncomputable section

namespace DSTubeModel

abbrev E3 := EuclideanSpace ℝ (Fin 3)

abbrev Model := ℝ × E3

variable {M : Type*} [TopologicalSpace M]

/-- A chart of `M` straightening the ray `γ` on the parameter set `I`. -/
structure RayChart (γ : ℝ → M) (I : Set ℝ) where
  /-- the chart's domain -/
  U : Set M
  /-- the domain is open -/
  isOpen : IsOpen U
  /-- the chart, to the model -/
  φ : U ≃ₜ Model
  /-- the ray meets the domain on `I` -/
  mem : ∀ s ∈ I, γ s ∈ U
  /-- the chart straightens the ray to the axis -/
  straight : ∀ s, ∀ h : s ∈ I, φ ⟨γ s, mem s h⟩ = (s, 0)

namespace RayChart

variable {γ : ℝ → M} {I : Set ℝ} (Ψ : RayChart γ I)

/-- The preimage of a model set under the chart. -/
def pre (A : Set Model) : Set M := Subtype.val '' (Ψ.φ ⁻¹' A)

/-- The straight point's coordinates: `γ s` maps to `(s, 0)`. -/
theorem apply_ray {s : ℝ} (h : s ∈ I) : Ψ.φ ⟨γ s, Ψ.mem s h⟩ = (s, 0) :=
  Ψ.straight s h

/-- The ray point as the inverse image of the axis. -/
theorem ray_eq {s : ℝ} (h : s ∈ I) :
    (⟨γ s, Ψ.mem s h⟩ : Ψ.U) = Ψ.φ.symm (s, 0) := by
  rw [← Ψ.apply_ray h]
  exact (Ψ.φ.symm_apply_apply _).symm

/-- Membership in the preimage at a ray parameter. -/
theorem mem_pre_ray {s : ℝ} (h : s ∈ I) {A : Set Model} :
    γ s ∈ Ψ.pre A ↔ (s, 0) ∈ A := by
  constructor
  · rintro ⟨y, hy, hγ⟩
    simp only [Set.mem_preimage] at hy
    have hsub : y = ⟨γ s, Ψ.mem s h⟩ := Subtype.ext hγ
    rw [hsub] at hy
    rw [show Ψ.φ ⟨γ s, Ψ.mem s h⟩ = (s, 0) from Ψ.straight s h] at hy
    exact hy
  · intro hA
    refine ⟨⟨γ s, Ψ.mem s h⟩, ?_, rfl⟩
    simp only [Set.mem_preimage]
    rw [show Ψ.φ ⟨γ s, Ψ.mem s h⟩ = (s, 0) from Ψ.straight s h]
    exact hA

/-- The chart's inverse of an axis point lies in the domain (a `Ψ.U`-typed point). -/
def symm_axis_point (t : ℝ) : Ψ.U := Ψ.φ.symm (t, 0)

theorem symm_axis_apply (t : ℝ) : Ψ.φ (Ψ.symm_axis_point t) = (t, 0) :=
  Ψ.φ.apply_symm_apply (t, 0)

end RayChart

end DSTubeModel
