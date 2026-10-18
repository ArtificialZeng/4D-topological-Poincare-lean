import DifferentialGeometry.Topology.Engulfing.ConnellCover
import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedral.Geometry.EnclosingSimplex
import DifferentialGeometry.Topology.Sphere.TwoOpenCells

/-! Conditional four-dimensional Connell consumer. The geometric input below
has no impossible codimension field. It is not proved in this file. -/
namespace Poincare4D.M0Engulfing
open Set Metric _root_.Geometry _root_.Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Engulfing
open scoped ContinuousMap
variable (M : Type*) [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- Retain an arbitrary compact subset of the old cell while engulfing an
actual finite two-dimensional polyhedron in an actual ambient chart. -/
def CellEngulfing4 : Prop :=
  ∀ {u j : EuclideanSpace ℝ (Fin 4) → M}, IsOpenEmbedding u → IsOpenEmbedding j →
  ∀ {B : Set M}, IsCompact B → B ⊆ range u →
  ∀ K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)), K.faces.Finite →
    (∀ s ∈ K.faces, s.card ≤ 2 + 1) →
    ∃ v : EuclideanSpace ℝ (Fin 4) → M,
      IsOpenEmbedding v ∧ B ⊆ range v ∧ j '' K.space ⊆ range v

variable {M}
omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] in
theorem exists_two_cells_cover_three_cores_four
    (hengulf : CellEngulfing4 M)
    (A B C : Set M) (u v w : EuclideanSpace ℝ (Fin 4) → M)
    (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (hu : IsOpenEmbedding u) (hv : IsOpenEmbedding v) (hw : IsOpenEmbedding w)
    (hAu : A ⊆ range u) (hBv : B ⊆ range v) (hCw : C ⊆ range w) :
    ∃ u' v' : EuclideanSpace ℝ (Fin 4) → M,
      IsOpenEmbedding u' ∧ IsOpenEmbedding v' ∧ A ∪ B ∪ C ⊆ range u' ∪ range v' := by
  classical
  let R := w ⁻¹' C
  have hR : IsCompact R := hw.isEmbedding.isInducing.isCompact_preimage' hC hCw
  obtain ⟨b, hb⟩ := exists_bounded_subset_interior_simplex hR.isBounded
  let K := barycentricComplex b b.ind
  have hK : K.faces.Finite := barycentricComplex_finite_faces b b.ind
  have hKspace : K.space = convexHull ℝ (range b) := barycentricComplex_space_eq b b.ind
  have hKconv : Convex ℝ K.space := hKspace.symm ▸ convex_convexHull ℝ _
  have hRK : R ⊆ interior K.space := by rw [hKspace]; exact hb
  obtain ⟨D, hD, hDspace, _, hinterior, hPA, hPB, hPAu, hPBv⟩ :=
    exists_connell_chart_preparation hw K hK hR hRK hA hB
      hu.isOpen_range hv.isOpen_range hAu hBv
  have hDdim : ∀ s ∈ D.faces, s.card ≤ 4 + 1 := by
    intro s hs
    simpa only [Fintype.card_coe, finrank_euclideanSpace_fin] using
      (D.indep hs).card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have hlowFinite : (skeleton D 2).faces.Finite := hD.subset (fun _ hs => hs.1)
  have hlowDim : ∀ s ∈ (skeleton D 2).faces, s.card ≤ 2 + 1 :=
    fun _ hs => hs.2
  have hhighFinite :
      (vertexRestriction (barycentricSubdivision D) (lowCentroids D 2)ᶜ).faces.Finite :=
    (barycentricSubdivision_finite_faces D hD).subset (fun _ hs => hs.1)
  have hhighDim : ∀ s ∈
      (vertexRestriction (barycentricSubdivision D) (lowCentroids D 2)ᶜ).faces,
      s.card ≤ 2 + 1 := by
    intro s hs
    have hcard := vertexRestriction_dual_face_card_le D 2 hDdim s hs
    omega
  obtain ⟨u₁, hu₁, hAu₁, hlow⟩ := hengulf hu hw hPA hPAu
    (skeleton D 2) hlowFinite hlowDim
  obtain ⟨v₁, hv₁, hBv₁, hhigh⟩ := hengulf hv hw hPB hPBv
    (vertexRestriction (barycentricSubdivision D) (lowCentroids D 2)ᶜ)
    hhighFinite hhighDim
  have hRinside : R ⊆ D.space := by rw [hDspace]; exact hRK.trans interior_subset
  have hDconv : Convex ℝ D.space := hDspace.symm ▸ hKconv
  obtain ⟨u', v', hu', hv', _, _, hcover⟩ := exists_two_open_cells_cover_three_cores_of_skeleta
    hw D hD hDconv 2 hR hRinside hinterior
    ⟨u₁, v₁, hu₁, hv₁, hAu₁, hBv₁, hlow, hhigh⟩
  have heq : w '' R = C := image_preimage_eq_of_subset hCw
  exact ⟨u', v', hu', hv', by simpa only [heq] using hcover⟩

theorem exists_two_open_cells_four [CompactSpace M] [Nonempty M]
    (hengulf : CellEngulfing4 M) :
    ∃ u v : EuclideanSpace ℝ (Fin 4) → M,
      IsOpenEmbedding u ∧ IsOpenEmbedding v ∧ range u ∪ range v = univ :=
  exists_two_open_cells_of_compact_three_core_reduction
    (exists_two_cells_cover_three_cores_four hengulf)

theorem sphere_four_of_cell_engulfing [CompactSpace M] [Nonempty M]
    (hengulf : CellEngulfing4 M) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  obtain ⟨u, v, hu, hv, hcover⟩ := exists_two_open_cells_four hengulf
  exact nonempty_homeomorph_sphere_of_two_open_cells (by decide : 1 ≤ 4) hu hv hcover

end Poincare4D.M0Engulfing
