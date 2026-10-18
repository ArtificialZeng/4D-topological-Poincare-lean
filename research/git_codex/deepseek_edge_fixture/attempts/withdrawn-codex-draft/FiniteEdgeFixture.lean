import Calibration

/-! Actual finite edge missing from DeepSeek's stopped DS005 calibration.
DeepSeek supplies Calibration.lean verbatim. Codex supplies the literal
nonempty-face complex and its whole-edge/nonidentity instantiation below. -/

noncomputable section
set_option autoImplicit false
open Set Metric
namespace DSFiniteEdgeFixture
open DSCalibration

noncomputable def vertices : Finset E4 := by
  classical
  exact {(2 : ℝ) • e0, (3 : ℝ) • e0}

noncomputable def abstractEdge : PreAbstractSimplicialComplex E4 where
  faces := {s | s.Nonempty ∧ s ⊆ vertices}
  isRelLowerSet_faces := fun {s} hs => by
    change s.Nonempty ∧ s ⊆ vertices at hs
    refine ⟨hs.1, ?_⟩
    intro t hts ht
    exact ⟨ht, hts.trans hs.2⟩

noncomputable def K : Geometry.SimplicialComplex ℝ E4 := by
  classical
  refine Geometry.SimplicialComplex.ofAffineIndependent abstractEdge ?_
  apply (DSCalibration.affineIndependent_pair_of_ne
    DSCalibration.three_e0_ne_two_e0.symm).mono
  intro x hx
  obtain ⟨s, hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hs, hx⟩ := Set.mem_iUnion.mp hx
  change s.Nonempty ∧ s ⊆ vertices at hs
  have h := hs.2 hx
  simpa [vertices] using h

theorem mem_faces_iff {s : Finset E4} :
    s ∈ K.faces ↔ s.Nonempty ∧ s ⊆ vertices := Iff.rfl

theorem vertices_card : vertices.card = 2 := by
  classical
  simp [vertices, DSCalibration.three_e0_ne_two_e0.symm]

theorem vertices_face : vertices ∈ K.faces := by
  rw [mem_faces_iff]
  refine ⟨?_, Finset.Subset.refl _⟩
  classical
  simp [vertices]

theorem finite_faces : K.faces.Finite := by
  classical
  apply (vertices.powerset.finite_toSet).subset
  intro s hs
  exact Finset.mem_powerset.mpr (mem_faces_iff.mp hs).2

theorem face_card_le_two {s : Finset E4} (hs : s ∈ K.faces) : s.card ≤ 2 := by
  calc
    s.card ≤ vertices.card := Finset.card_le_card (mem_faces_iff.mp hs).2
    _ = 2 := vertices_card

theorem space_eq_convexHull : K.space = convexHull ℝ (vertices : Set E4) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    apply convexHull_mono (s := (s : Set E4)) (t := (vertices : Set E4)) ?_ hx
    intro y hy
    exact (mem_faces_iff.mp hs).2 hy
  · exact K.convexHull_subset_space vertices_face

theorem two_mem_space : (2 : ℝ) • e0 ∈ K.space := by
  apply K.subset_space vertices_face
  classical
  simp [vertices]

theorem space_not_subset_original_cell : ¬ K.space ⊆ Set.range u := by
  intro h
  exact DSCalibration.two_e0_not_mem_range (h two_mem_space)

theorem actual_edge_nonidentity (H : E4 ≃ₜ E4)
    (hincl : id '' K.space ⊆ H '' Set.range u) : H ≠ Homeomorph.refl E4 :=
  DSCalibration.any_H_ne_id_of_mem two_mem_space H hincl

/-- Closed calibration with an actual two-vertex edge, not a supplied K/hmem. -/
theorem actual_finite_edge_fixture :
    K.faces.Finite ∧ (∀ s ∈ K.faces, s.card ≤ 2) ∧
      vertices ∈ K.faces ∧ vertices.card = 2 ∧
      K.space = convexHull ℝ (vertices : Set E4) ∧
      (2 : ℝ) • e0 ∈ K.space ∧ (2 : ℝ) • e0 ∉ Set.range u ∧
      ∀ H : E4 ≃ₜ E4, id '' K.space ⊆ H '' Set.range u → H ≠ Homeomorph.refl E4 :=
  ⟨finite_faces, fun _ hs => face_card_le_two hs, vertices_face, vertices_card,
    space_eq_convexHull, two_mem_space, DSCalibration.two_e0_not_mem_range,
    actual_edge_nonidentity⟩

end DSFiniteEdgeFixture
