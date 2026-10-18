import DS005
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# DS-010: a relatively compact open Euclidean cell through finitely many original points

The terminal target (contract `coord/tasks/DS-010-FINITE-POINT-CELL.md`):

`∃ u : E4 → M, IsOpenEmbedding u ∧ (S ∪ {a}) ⊆ range u ∧ IsCompact (closure (range u))`

Development so far: the single-vertex (0-dimensional) simplicial complex used by the
singleton-target induction through `DSCellEngulfing.exists_contractible_cell_engulfing_retaining_compact`.
-/

open Set Metric

noncomputable section

namespace DSFinitePointCell

abbrev E4 := EuclideanSpace ℝ (Fin 4)

def stdVertex : PreAbstractSimplicialComplex (Fin 1) where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := fun s hs => ⟨hs, fun t hts ht => ht⟩

noncomputable def vertexMap (v : E4) : PreAbstractSimplicialComplex E4 :=
  stdVertex.map (fun _ => v)

theorem vertexMap_union (v : E4) :
    (⋃ s ∈ (vertexMap v).faces, (s : Set E4)) = {v} := by
  ext x
  constructor
  · intro hx
    simp only [Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨s, ⟨s', -, heq⟩, hxs⟩ := hx
    subst heq
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hxs
    rw [Set.mem_singleton_iff]
    rw [← hk]
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    refine Set.mem_iUnion.mpr ⟨{v}, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · exact ⟨Finset.univ, Finset.univ_nonempty, by ext y; simp⟩
    · exact Finset.mem_coe.mpr (Finset.mem_singleton_self v)

/-- The 0-dimensional complex at a single vertex. -/
noncomputable def singleVertexComplex (v : E4) : Geometry.SimplicialComplex ℝ E4 :=
  Geometry.SimplicialComplex.ofAffineIndependent (𝕜 := ℝ) (vertexMap v) (by
    haveI : Subsingleton ↥(⋃ s ∈ (vertexMap v).faces, (s : Set E4)) := by
      rw [vertexMap_union]
      infer_instance
    exact affineIndependent_of_subsingleton ℝ _)

/-! The `space` lemma for the single-vertex complex is being proved next (the vertex belongs to
the face `{v}` and `convexHull {v} = {v}`); it is not stated in this commit to keep the source
strictly compiled. -/

end DSFinitePointCell
