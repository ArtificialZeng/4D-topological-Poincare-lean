import Submission.P4D.Port436
import Submission.P4D.IndexTwoFactors

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyDerivedHandlePair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cone_face_erase {A : Geometry.SimplicialComplex ℝ E} {v : E}
    (hA : IsConeBase v A) {e : Finset E} (he : e ∈ (coneComplex hA).faces) :
    e.erase v = ∅ ∨ e.erase v ∈ A.faces := by
  rcases he with he | rfl | ⟨f, hf, rfl⟩
  · right
    rw [Finset.erase_eq_of_notMem (hA.notMem_face he)]
    exact he
  · left
    simp
  · right
    simpa [Finset.erase_insert (hA.notMem_face hf)] using hf

theorem mem_cone_vertices_iff {A : Geometry.SimplicialComplex ℝ E} {v w : E}
    (hA : IsConeBase v A) : w ∈ (coneComplex hA).vertices ↔ w = v ∨ w ∈ A.vertices := by
  constructor
  · intro hw
    by_cases hwv : w = v
    · exact Or.inl hwv
    · right
      have hvw : v ∉ ({w} : Finset E) := by simpa only [Finset.mem_singleton] using Ne.symm hwv
      rcases cone_face_erase hA hw with hempty | hbase
      · exfalso
        simp [Finset.erase_eq_of_notMem hvw] at hempty
      · rw [Finset.erase_eq_of_notMem hvw] at hbase
        exact hbase
  · rintro (rfl | hw)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hw

theorem vertex_of_face_or_empty {A : Geometry.SimplicialComplex ℝ E} {a : Finset E}
    (ha : a = ∅ ∨ a ∈ A.faces) {w : E} (hw : w ∈ a) : w ∈ A.vertices := by
  rcases ha with rfl | ha
  · exact (Finset.notMem_empty w hw).elim
  · exact A.down_closed ha (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)

theorem filter_join_cone_face
    {A B : Geometry.SimplicialComplex ℝ E} {v : E}
    (hA : IsConeBase v A) (hB : IsConeBase v B)
    (hdisj : ∀ w, w ∈ A.vertices → w ∈ B.vertices → False)
    {a b : Finset E} (ha : a = ∅ ∨ a ∈ A.faces) (hb : b = ∅ ∨ b ∈ B.faces) :
    (insert v (a ∪ b)).filter (· ∈ (coneComplex hA).vertices) = insert v a := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
  constructor
  · rintro ⟨hwv | hwa | hwb, hwA⟩
    · exact Or.inl hwv
    · exact Or.inr hwa
    · rcases (mem_cone_vertices_iff hA).mp hwA with hwv | hwA
      · exact Or.inl hwv
      · exact (hdisj w hwA (vertex_of_face_or_empty hb hwb)).elim
  · rintro (rfl | hwa)
    · exact ⟨Or.inl rfl, (mem_cone_vertices_iff hA).mpr (Or.inl rfl)⟩
    · exact ⟨Or.inr (Or.inl hwa),
        (mem_cone_vertices_iff hA).mpr (Or.inr (vertex_of_face_or_empty ha hwa))⟩

variable (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)

theorem lower_upper_vertices_disjoint :
    ∀ w, w ∈ (barycentricSubdivision (simplexBoundary s (K.indep hs))).vertices →
      w ∈ (upperLink K s).vertices → False := by
  intro w hwL hwU
  obtain ⟨d, hd, hdne, hdeq⟩ := hwL
  obtain ⟨t, ht⟩ := hdne
  have hct : t.centroid ℝ id = w := Finset.mem_singleton.mp
    (hdeq.symm ▸ Finset.mem_image_of_mem (fun f => f.centroid ℝ id) ht)
  obtain ⟨e, he, hene, hgt, heeq⟩ := hwU
  obtain ⟨r, hr⟩ := hene
  have hcr : r.centroid ℝ id = w := Finset.mem_singleton.mp
    (heeq.symm ▸ Finset.mem_image_of_mem (fun f => f.centroid ℝ id) hr)
  have htr := injOn_faces_of_mem_openSimplex K
    (centroid_mem_openSimplex_of_mem_faces K)
    (simplexBoundary_faces_subset_of_mem_faces K hs (hd.mem_faces ht)) (he.mem_faces hr)
    (hct.trans hcr.symm)
  have hlt : t ⊂ s := Finset.ssubset_iff_subset_ne.mpr
    ⟨(hd.mem_faces ht).1, (hd.mem_faces ht).2.2⟩
  have h1 := Finset.card_lt_card hlt
  have h2 := Finset.card_lt_card (hgt r hr)
  rw [htr] at h1
  omega

theorem actual_face_split {e : Finset E} (he : e ∈ (barycentricSubdivision K).faces)
    (hve : s.centroid ℝ id ∈ e) :
    ∃ a b : Finset E,
      (a = ∅ ∨ a ∈ (barycentricSubdivision (simplexBoundary s (K.indep hs))).faces) ∧
      (b = ∅ ∨ b ∈ (upperLink K s).faces) ∧ e = insert (s.centroid ℝ id) (a ∪ b) := by
  rcases (e.erase (s.centroid ℝ id)).eq_empty_or_nonempty with he0 | hene
  · refine ⟨∅, ∅, Or.inl rfl, Or.inl rfl, ?_⟩
    rw [← Finset.insert_erase hve, he0, Finset.union_empty]
  · have hlink : e.erase (s.centroid ℝ id) ∈
        (SimplicialComplex.geometricLink (barycentricSubdivision K) {s.centroid ℝ id}).faces :=
      (SimplicialComplex.mem_geometricLink_singleton _ _ _).mpr
        ⟨hene, Finset.notMem_erase _ _, by rwa [Finset.insert_erase hve]⟩
    rw [centroid_link_eq_actualLowerUpperJoin K hs] at hlink
    obtain ⟨a, b, ha, hb, _, heq⟩ := hlink
    exact ⟨a, b, ha, hb, by rw [← heq, Finset.insert_erase hve]⟩

theorem actual_cone_vertices_inter {w : E}
    (hwL : w ∈ (lowerCone K hs).vertices) (hwU : w ∈ (upperCone K hs).vertices) :
    w = s.centroid ℝ id := by
  rcases (mem_cone_vertices_iff _).mp hwL with hwv | hwL
  · exact hwv
  · rcases (mem_cone_vertices_iff _).mp hwU with hwv | hwU
    · exact hwv
    · exact (lower_upper_vertices_disjoint K hs w hwL hwU).elim

theorem actual_face_filter_lower {e : Finset E}
    (he : e ∈ (barycentricSubdivision K).faces) (hve : s.centroid ℝ id ∈ e) :
    e.filter (· ∈ (lowerCone K hs).vertices) ∈ (lowerCone K hs).faces := by
  obtain ⟨a, b, ha, hb, rfl⟩ := actual_face_split K hs he hve
  unfold lowerCone
  rw [filter_join_cone_face _ (isConeBase_upperLink K hs)
    (lower_upper_vertices_disjoint K hs) ha hb]
  rcases ha with rfl | ha
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨a, ha, rfl⟩)

theorem actual_face_filter_upper {e : Finset E}
    (he : e ∈ (barycentricSubdivision K).faces) (hve : s.centroid ℝ id ∈ e) :
    e.filter (· ∈ (upperCone K hs).vertices) ∈ (upperCone K hs).faces := by
  obtain ⟨a, b, ha, hb, rfl⟩ := actual_face_split K hs he hve
  unfold upperCone
  rw [Finset.union_comm a b, filter_join_cone_face _
    ((isConeBase_geometricLink (barycentricSubdivision K)).of_faces_subset
      (actual_lower_faces_in_link K hs))
    (fun w hwU hwL => lower_upper_vertices_disjoint K hs w hwL hwU) hb ha]
  rcases hb with rfl | hb
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨b, hb, rfl⟩)

theorem actual_face_vertices_cover {e : Finset E}
    (he : e ∈ (barycentricSubdivision K).faces) (hve : s.centroid ℝ id ∈ e)
    {w : E} (hw : w ∈ e) :
    w ∈ (lowerCone K hs).vertices ∨ w ∈ (upperCone K hs).vertices := by
  obtain ⟨a, b, ha, hb, heq⟩ := actual_face_split K hs he hve
  rw [heq] at hw
  rcases Finset.mem_insert.mp hw with hwv | hw
  · exact Or.inl ((mem_cone_vertices_iff _).mpr (Or.inl hwv))
  · rcases Finset.mem_union.mp hw with hwa | hwb
    · exact Or.inl ((mem_cone_vertices_iff _).mpr (Or.inr (vertex_of_face_or_empty ha hwa)))
    · exact Or.inr ((mem_cone_vertices_iff _).mpr (Or.inr (vertex_of_face_or_empty hb hwb)))

theorem actual_cone_union_face {e f : Finset E}
    (he : e ∈ (lowerCone K hs).faces) (hf : f ∈ (upperCone K hs).faces) :
    e ∪ f ∈ (barycentricSubdivision K).faces := by
  let v := s.centroid ℝ id
  let a := e.erase v
  let b := f.erase v
  have ha : a = ∅ ∨ a ∈ (barycentricSubdivision (simplexBoundary s (K.indep hs))).faces :=
    cone_face_erase _ he
  have hb : b = ∅ ∨ b ∈ (upperLink K s).faces := cone_face_erase _ hf
  have hface : insert v (a ∪ b) ∈ (barycentricSubdivision K).faces := by
    rcases (a ∪ b).eq_empty_or_nonempty with h0 | hne
    · rw [h0]
      exact singleton_centroid_mem_barycentricSubdivision K hs
    · have hlink : a ∪ b ∈ (actualLowerUpperJoin K hs).faces :=
        ⟨a, b, ha, hb, Finset.union_nonempty.mp hne, rfl⟩
      rw [← centroid_link_eq_actualLowerUpperJoin K hs] at hlink
      exact (SimplicialComplex.mem_geometricLink_singleton _ _ _).mp hlink |>.2.2
  apply (barycentricSubdivision K).down_closed hface ?_
    (((lowerCone K hs).nonempty_of_mem_faces he).mono Finset.subset_union_left)
  intro w hw
  by_cases hwv : w = v
  · exact hwv ▸ Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    rcases Finset.mem_union.mp hw with hw | hw
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwv, hw⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwv, hw⟩)

end EdwardsKirbyDerivedHandlePair
