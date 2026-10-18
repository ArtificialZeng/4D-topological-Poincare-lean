import DS005
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# DS-010: a relatively compact open Euclidean cell through finitely many original points

Terminal target (contract `coord/tasks/DS-010-FINITE-POINT-CELL.md`):

`∃ u : E4 → M, IsOpenEmbedding u ∧ (S ∪ {a}) ⊆ range u ∧ IsCompact (closure (range u))`

Compiled so far: the 0-dimensional simplicial complex at a single vertex together with its exact
space (`{v}`), the object DS-005 needs for the singleton-target induction.
-/

open Set Metric

noncomputable section

namespace DSFinitePointCell

abbrev E4 := EuclideanSpace ℝ (Fin 4)


def singleVertexPre (v : E4) : PreAbstractSimplicialComplex E4 where
  faces := {{v}}
  isRelLowerSet_faces := by
    intro a ha
    have ha' : a = {v} := Set.mem_singleton_iff.mp ha
    subst ha'
    refine ⟨Finset.singleton_nonempty v, ?_⟩
    intro b hb hbn
    rw [Set.mem_singleton_iff]
    rcases Finset.subset_singleton_iff.1 hb with rfl | rfl
    · exact absurd hbn (by simp)
    · rfl

example (v : E4) (a : ↥(⋃ s ∈ (singleVertexPre v).faces, (s : Set E4))) : (a : E4) = v := by
  have h := a.2
  simp only [singleVertexPre, Set.mem_iUnion, Set.mem_singleton_iff] at h
  obtain ⟨s, hs, has⟩ := h
  subst hs
  simpa using has

noncomputable def singleVertexComplex (v : E4) : Geometry.SimplicialComplex ℝ E4 :=
  Geometry.SimplicialComplex.ofAffineIndependent (𝕜 := ℝ) (singleVertexPre v) (by
    haveI : Subsingleton ↥(⋃ s ∈ (singleVertexPre v).faces, (s : Set E4)) :=
      ⟨fun a b => Subtype.ext (by
        have ha : (a : E4) = v := by
          have h := a.2
          simp only [singleVertexPre, Set.mem_iUnion, Set.mem_singleton_iff] at h
          obtain ⟨s, hs, has⟩ := h
          subst hs
          simpa using has
        have hb : (b : E4) = v := by
          have h := b.2
          simp only [singleVertexPre, Set.mem_iUnion, Set.mem_singleton_iff] at h
          obtain ⟨s, hs, has⟩ := h
          subst hs
          simpa using has
        rw [ha, hb])⟩
    exact affineIndependent_of_subsingleton ℝ _)

theorem face_mem (v : E4) : ({v} : Finset E4) ∈ (singleVertexComplex v).faces := by
  change ({v} : Finset E4) ∈ (singleVertexPre v).faces
  simp [singleVertexPre]

theorem singleVertexComplex_space (v : E4) : (singleVertexComplex v).space = {v} := by
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hxs⟩
    have hs' : s = {v} := by
      change s ∈ (singleVertexPre v).faces at hs
      simpa [singleVertexPre] using hs
    subst hs'
    simp only [Finset.coe_singleton, convexHull_singleton] at hxs
    simpa using hxs
  · intro hx
    refine ⟨{v}, face_mem v, ?_⟩
    simp only [Finset.coe_singleton, convexHull_singleton]
    simpa using hx


@[simp] theorem singleVertexPre_faces (v : E4) : (singleVertexPre v).faces = {{v}} := rfl

theorem singleVertexComplex_faces_finite (v : E4) :
    (singleVertexComplex v).faces.Finite := by
  change (singleVertexPre v).faces.Finite
  rw [singleVertexPre_faces]
  exact Set.finite_singleton _

theorem singleVertexComplex_dim (v : E4) :
    ∀ s ∈ (singleVertexComplex v).faces, s.card ≤ 2 := by
  change ∀ s ∈ (singleVertexPre v).faces, s.card ≤ 2
  rw [singleVertexPre_faces]
  intro s hs
  rw [Set.mem_singleton_iff] at hs
  subst hs
  simp

end DSFinitePointCell
