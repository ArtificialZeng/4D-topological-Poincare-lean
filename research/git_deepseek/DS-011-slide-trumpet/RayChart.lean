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

/-- The preimage of a model set under the chart (as the image of its inverse). -/
def pre (A : Set Model) : Set M := Subtype.val '' (Ψ.φ.symm '' A)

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
  · rintro ⟨y, ⟨z, hz, hzy⟩, hval⟩
    have hy : y = ⟨γ s, Ψ.mem s h⟩ := Subtype.ext hval
    have hz' : z = (s, 0) := by
      calc z = Ψ.φ (Ψ.φ.symm z) := (Ψ.φ.apply_symm_apply z).symm
        _ = Ψ.φ y := by rw [hzy]
        _ = Ψ.φ ⟨γ s, Ψ.mem s h⟩ := by rw [hy]
        _ = (s, 0) := Ψ.apply_ray h
    rwa [hz'] at hz
  · intro hA
    refine ⟨Ψ.φ.symm (s, 0), ⟨(s, 0), hA, rfl⟩, ?_⟩
    have h1 : Ψ.φ.symm (s, 0) = ⟨γ s, Ψ.mem s h⟩ := by
      rw [← Ψ.apply_ray h]
      exact Ψ.φ.symm_apply_apply ⟨γ s, Ψ.mem s h⟩
    rw [h1]

/-- The chart's inverse of an axis point lies in the domain (a `Ψ.U`-typed point). -/
def symm_axis_point (t : ℝ) : Ψ.U := Ψ.φ.symm (t, 0)

theorem symm_axis_apply (t : ℝ) : Ψ.φ (Ψ.symm_axis_point t) = (t, 0) :=
  Ψ.φ.apply_symm_apply (t, 0)


/-- The preimage of a compact model set is compact in `M` (continuous image of a compact set).  This
is the support compactness used by `exists_transplant`. -/
theorem isCompact_pre {K : Set Model} (hK : IsCompact K) : IsCompact (Ψ.pre K) :=
  (hK.image Ψ.φ.symm.continuous).image continuous_subtype_val

theorem pre_mono {A B : Set Model} (hAB : A ⊆ B) : Ψ.pre A ⊆ Ψ.pre B := by
  rintro y ⟨u, ⟨z, hz, hzy⟩, hval⟩
  exact ⟨u, ⟨z, hAB hz, hzy⟩, hval⟩


/-- A chart transformed by an ambient homeomorphism that fixes the ray points on `I` is again a chart
on `I`.  This is how the transplant rebuilds the chart after sliding the model. -/
def of_comp (Ψ : RayChart γ I) (H : M ≃ₜ M) (hH : ∀ s ∈ I, H (γ s) = γ s) :
    RayChart γ I where
  U := H '' Ψ.U
  isOpen := (Homeomorph.isOpenMap H) Ψ.U Ψ.isOpen
  φ := (H.image Ψ.U).symm.trans Ψ.φ
  mem s h := ⟨γ s, Ψ.mem s h, hH s h⟩
  straight s h := by
    show Ψ.φ ((H.image Ψ.U).symm ⟨γ s, ⟨γ s, Ψ.mem s h, hH s h⟩⟩) = (s, 0)
    have h1 : (⟨γ s, ⟨γ s, Ψ.mem s h, hH s h⟩⟩ : ↥(H '' Ψ.U)) =
        (H.image Ψ.U) ⟨γ s, Ψ.mem s h⟩ := by
      apply Subtype.ext
      exact (hH s h).symm
    rw [h1, Homeomorph.symm_apply_apply]
    exact Ψ.straight s h


/-- Restrict a chart to a smaller parameter set. -/
def restrict {I J : Set ℝ} (h : J ⊆ I) (Ψ : RayChart γ I) : RayChart γ J where
  U := Ψ.U
  isOpen := Ψ.isOpen
  φ := Ψ.φ
  mem s hs := Ψ.mem s (h hs)
  straight s hs := Ψ.straight s (h hs)


/-- The inclusion of an open subtype is an open embedding. -/
theorem subtype_val_isOpenEmbedding {U : Set M} (hU : IsOpen U) :
    Topology.IsOpenEmbedding (Subtype.val : U → M) :=
  Topology.IsOpenEmbedding.mk Topology.IsEmbedding.subtypeVal (by rwa [Subtype.range_val])

/-- The chart's inverse composed with the inclusion is an open embedding `Model → M`; this is the
form required by `exists_transplant`. -/
theorem chart_isOpenEmbedding (Ψ : RayChart γ I) :
    Topology.IsOpenEmbedding (fun p : Model => (Ψ.φ.symm p : M)) :=
  (subtype_val_isOpenEmbedding Ψ.isOpen).comp (Homeomorph.isOpenEmbedding Ψ.φ.symm)

/-- The chart carries the axis to the ray. -/
theorem ray_image_axis {s : ℝ} (h : s ∈ I) :
    (fun p : Model => (Ψ.φ.symm p : M)) (s, 0) = γ s := by
  show (Ψ.φ.symm (s, 0) : M) = γ s
  have h1 := Ψ.ray_eq h
  rw [← h1]


/-- The preimage of the whole model is the chart's domain. -/
theorem pre_univ : Ψ.pre Set.univ = Ψ.U := by
  ext y
  constructor
  · rintro ⟨u, ⟨z, -, hzy⟩, hval⟩
    rw [← hval]
    exact u.2
  · intro hy
    exact ⟨⟨y, hy⟩, ⟨(Ψ.φ ⟨y, hy⟩), trivial, Ψ.φ.symm_apply_apply ⟨y, hy⟩⟩, rfl⟩

end RayChart

end DSTubeModel
