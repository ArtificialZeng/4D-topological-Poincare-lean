import Submission.P4D.Port436
import Submission.P4D.FiniteCellSelection
import Submission.P4D.DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition
import Submission.P4D.DifferentialGeometry.Topology.PiecewiseLinear.SimplexComplex
import Submission.P4D.DifferentialGeometry.Topology.PiecewiseLinear.SimplexBall
import Submission.P4D.DifferentialGeometry.Topology.PiecewiseLinear.SimplexBoundary
import Submission.P4D.DifferentialGeometry.Topology.PiecewiseLinear.ManifoldInvariance
import Submission.P4D.DifferentialGeometry.Topology.PiecewiseLinear.ManifoldSubdivision
import Submission.P4D.DifferentialGeometry.Topology.PiecewiseLinear.FrontierBoundary

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyCellSelection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- The ambient finite four-ball is constructed from the actual compact set.
The chosen protected cells are inside the original open set; the ambient ball
itself is not required to lie in that open set. -/
theorem exists_ambient_protected_cell_selection [FiniteDimensional ℝ E]
    (h4 : Module.finrank ℝ E = 4)
    {C U D V : Set E} (hC : IsCompact C) (hU : IsOpen U) (hD : IsClosed D)
    (hV : IsOpen V) (hCU : C ⊆ U) (hDV : D ⊆ V) :
    ∃ K R S L : Geometry.SimplicialComplex ℝ E,
      K.faces.Finite ∧ IsPLBall 4 K.space ∧ C ⊆ interior K.space ∧
      IsSubdivision R K ∧ R.faces.Finite ∧ IsPLBall 4 R.space ∧
      IsCombinatorialManifoldWithBoundary 4 R ∧
      S.faces ⊆ R.faces ∧ L.faces ⊆ S.faces ∧
      C ⊆ ⋃ s ∈ S.faces, cell R s ∧
      (∀ s ∈ S.faces, stars R s ⊆ U ∩ interior R.space) ∧
      (∀ s ∈ L.faces, stars R s ⊆ V) ∧
      (∀ s ∈ S.faces, s ∉ L.faces → Disjoint (cell R s) D) ∧
      ∀ s ∈ S.faces,
        convexHull ℝ (s : Set E) ⊆ interior R.space ∧
        cell R s ⊆ U ∩ interior R.space ∧
        s ∉ (boundaryComplex 4 R).faces ∧ 1 ≤ s.card ∧ s.card ≤ 5 := by
  classical
  obtain ⟨Δ, hΔ, hΔcard, hCΔ⟩ :=
    exists_affineIndependent_openSimplex_superset 4 h4 hC.isBounded
  let K := simplexComplex Δ hΔ
  have hKfin : K.faces.Finite := simplexComplex_faces_finite Δ hΔ
  let _ : Finite K.faces := hKfin.to_subtype
  have hΔne : Δ.Nonempty := Finset.card_pos.mp (by omega)
  have hKspace : K.space = convexHull ℝ (Δ : Set E) := simplexComplex_space Δ hΔ hΔne
  have hKball : IsPLBall 4 K.space := by
    rw [hKspace]
    exact isPLBall_convexHull_of_affineIndependent Δ hΔ hΔcard
  have hCK : C ⊆ interior K.space := by
    rw [hKspace, interior_convexHull_eq_openSimplex hΔ (by omega)]
    exact hCΔ
  obtain ⟨R, S, L, hRK, hRfin, hSR, hLS, hCS, hSU, hLV, hSD⟩ :=
    exists_protected_cell_selection K hC hU hD hV (fun x hx => ⟨hCU hx, hCK hx⟩) hDV
  let _ : Finite R.faces := hRfin.to_subtype
  have hRball : IsPLBall 4 R.space := hRK.space_eq.symm ▸ hKball
  have hRman : IsCombinatorialManifoldWithBoundary 4 R :=
    IsPLBall.isCombinatorialManifoldWithBoundary hRball
  have hSU' : ∀ s ∈ S.faces, stars R s ⊆ U ∩ interior R.space := by
    simpa only [hRK.space_eq] using hSU
  refine ⟨K, R, S, L, hKfin, hKball, hCK, hRK, hRfin, hRball, hRman,
    hSR, hLS, hCS, hSU', hLV, hSD, ?_⟩
  intro s hs
  have hsR := hSR hs
  have hconv : convexHull ℝ (s : Set E) ⊆ interior R.space :=
    (convexHull_subset_stars R hsR).trans (fun _ hx => (hSU' s hs hx).2)
  have hnot : s ∉ (boundaryComplex 4 R).faces := by
    intro hsB
    obtain ⟨v, hv⟩ := R.nonempty_of_mem_faces hsR
    have hvB : {v} ∈ (boundaryComplex 4 R).faces :=
      (boundaryComplex 4 R).down_closed hsB (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)
    have hvfr : v ∈ frontier R.space := by
      rw [frontier_space_eq_boundaryComplex_space_of_finrank (show Module.finrank ℝ E = 3 + 1 by omega) R hRman]
      exact (boundaryComplex 4 R).convexHull_subset_space hvB
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self v)))
    exact hvfr.2 (hconv (subset_convexHull ℝ _ hv))
  exact ⟨hconv, (cell_subset_stars R hsR).trans (hSU' s hs), hnot,
    Finset.card_pos.mpr (R.nonempty_of_mem_faces hsR), hRman.card_le R hsR⟩

/-- A nonempty instance: the actual compact singleton is covered by the selected
whole cells, inside a genuine finite four-dimensional combinatorial ball. -/
theorem exists_nonempty_protected_cell_selection [FiniteDimensional ℝ E]
    (h4 : Module.finrank ℝ E = 4) :
    ∃ R S : Geometry.SimplicialComplex ℝ E,
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 4 R ∧
      S.faces ⊆ R.faces ∧ S.faces.Nonempty ∧
      (0 : E) ∈ ⋃ s ∈ S.faces, cell R s := by
  obtain ⟨K, R, S, L, _, _, _, _, hRf, _, hRm, hSR, _, hcover, _⟩ :=
    exists_ambient_protected_cell_selection h4 (C := ({0} : Set E))
      (U := Set.univ) (D := (∅ : Set E)) (V := Set.univ)
      (isCompact_singleton) isOpen_univ isClosed_empty isOpen_univ
      (Set.subset_univ _) (Set.empty_subset _)
  have hz : (0 : E) ∈ ⋃ s ∈ S.faces, cell R s := hcover (Set.mem_singleton 0)
  obtain ⟨s, hs, _⟩ := mem_iUnion₂.mp hz
  exact ⟨R, S, hRf, hRm, hSR, ⟨s, hs⟩, hz⟩

end EdwardsKirbyCellSelection
