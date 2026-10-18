import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# A conditional endpoint for the four-dimensional topological Poincaré problem

This file does not prove `poincare_4d_topological`.
It proves only the final one-point compactification step, under the additional
assumptions of compactness and a homeomorphism from a punctured space to ℝ⁴.
Constructing those data from the benchmark's hypotheses is not supplied here.

Checked against the benchmark's Lean 4.32.2 and Mathlib commit
905b95818eb32af7874a58b427f50c1711a5e96c.
-/

open Set Metric Topology

namespace Poincare4DPartial

/-- A compact Hausdorff space with a Euclidean puncture is a topological 4-sphere.
The puncture homeomorphism is an explicit additional hypothesis. -/
theorem nonempty_homeomorph_sphere_of_euclidean_puncture
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (p : M) (e : ({p}ᶜ : Set M) ≃ₜ EuclideanSpace ℝ (Fin 4)) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  let f : EuclideanSpace ℝ (Fin 4) → M := fun x => (e.symm x).val
  have hf : IsEmbedding f :=
    (IsEmbedding.subtypeVal : IsEmbedding
      (Subtype.val : ({p}ᶜ : Set M) → M)).comp e.symm.isEmbedding
  have hrange : range f = {p}ᶜ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (e.symm y).property
    · intro hx
      refine ⟨e ⟨x, hx⟩, ?_⟩
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  let c : OnePoint (EuclideanSpace ℝ (Fin 4)) ≃ₜ M :=
    OnePoint.equivOfIsEmbeddingOfRangeEq p f hf hrange
  let s : OnePoint (EuclideanSpace ℝ (Fin 4)) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp)
  exact ⟨c.symm.trans s⟩

/-- Stereographic projection identifies any puncture of the standard 4-sphere
with Euclidean four-space. -/
noncomputable def sphere_puncture_homeomorph
    (q : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    ({q}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) ≃ₜ
      EuclideanSpace ℝ (Fin 4) :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨by simp⟩
  ((Homeomorph.setCongr (stereographic'_source q).symm).trans
    (stereographic' 4 q).toHomeomorphSourceTarget).trans
    ((Homeomorph.setCongr (stereographic'_target q)).trans (Homeomorph.Set.univ _))

/-- For a compact Hausdorff space, finding a Euclidean puncture is exactly
equivalent to constructing the sphere homeomorphism. This is a reduction,
not a construction of the puncture from a homotopy equivalence. -/
theorem nonempty_homeomorph_sphere_iff_euclidean_puncture
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) ↔
      ∃ p : M, Nonempty (({p}ᶜ : Set M) ≃ₜ EuclideanSpace ℝ (Fin 4)) := by
  constructor
  · rintro ⟨e⟩
    let q : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    let p : M := e.symm q
    let d : ({p}ᶜ : Set M) ≃ₜ
        ({q}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) :=
      e.subtype (fun x => by
        change x ≠ p ↔ e x ≠ q
        constructor
        · intro hx heq
          exact hx (e.injective (heq.trans (e.apply_symm_apply q).symm))
        · intro hx heq
          exact hx (by simpa only [heq, p] using e.apply_symm_apply q))
    exact ⟨p, ⟨d.trans (sphere_puncture_homeomorph q)⟩⟩
  · rintro ⟨p, ⟨e⟩⟩
    exact nonempty_homeomorph_sphere_of_euclidean_puncture p e

#print axioms nonempty_homeomorph_sphere_of_euclidean_puncture
#print axioms nonempty_homeomorph_sphere_iff_euclidean_puncture

end Poincare4DPartial
