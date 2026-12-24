import Submission.P4D.Port436
import Submission.P4D.DerivedHandlePair
import Submission.P4D.DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodLink

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyDerivedHandlePair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)

theorem lower_subdivision_faces_subset :
    (barycentricSubdivision (simplexBoundary s (K.indep hs))).faces ⊆
      (barycentricSubdivision K).faces :=
  barycentricSubdivision_faces_subset (simplexBoundary_faces_subset_of_mem_faces K hs)

/-- The actual lower and upper geometric pieces form faces in the same original subdivision. -/
theorem lower_upper_union_mem :
    ∀ a ∈ (barycentricSubdivision (simplexBoundary s (K.indep hs))).faces,
      ∀ b ∈ (upperLink K s).faces, a ∪ b ∈ (barycentricSubdivision K).faces := by
  rintro a ⟨d, hd, hdne, rfl⟩ b ⟨e, he, hene, hgt, rfl⟩
  have hdK := hd.of_le (simplexBoundary_faces_subset_of_mem_faces K hs)
  refine ⟨d ∪ e, ⟨?_, ?_⟩, hdne.mono Finset.subset_union_left,
    by rw [Finset.image_union]⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact hdK.mem_faces ht
    · exact he.mem_faces ht
  · intro t ht u hu
    rcases Finset.mem_union.mp ht with ht | ht
    · rcases Finset.mem_union.mp hu with hu | hu
      · exact hdK.subset_or_subset ht hu
      · exact Or.inl ((hd.mem_faces ht).1.trans (hgt u hu).subset)
    · rcases Finset.mem_union.mp hu with hu | hu
      · exact Or.inr ((hd.mem_faces hu).1.trans (hgt t ht).subset)
      · exact he.subset_or_subset ht hu

noncomputable def actualLowerUpperJoin : Geometry.SimplicialComplex ℝ E :=
  internalJoin (barycentricSubdivision K)
    (barycentricSubdivision (simplexBoundary s (K.indep hs))) (upperLink K s)
    (lower_subdivision_faces_subset K hs) (upperLink_faces_subset K s)
    (lower_upper_union_mem K hs)

/-- Exact equality of complexes, not just an unmarked sphere homeomorphism. -/
theorem centroid_link_eq_actualLowerUpperJoin :
    SimplicialComplex.geometricLink (barycentricSubdivision K) {s.centroid ℝ id} =
      actualLowerUpperJoin K hs := by
  ext u
  rw [SimplicialComplex.mem_geometricLink_singleton]
  change (_ ∧ _ ∧ _) ↔ ∃ a b : Finset E,
    (a = ∅ ∨ a ∈ (barycentricSubdivision (simplexBoundary s (K.indep hs))).faces) ∧
    (b = ∅ ∨ b ∈ (upperLink K s).faces) ∧ (a.Nonempty ∨ b.Nonempty) ∧ u = a ∪ b
  constructor
  · rintro ⟨hune, hcu, D, hD, hDne, hins⟩
    have hsD : s ∈ D := by
      have hcs : s.centroid ℝ id ∈ D.image (fun t => t.centroid ℝ id) :=
        hins ▸ Finset.mem_insert_self _ _
      obtain ⟨t, ht, htc⟩ := Finset.mem_image.mp hcs
      have hts := injOn_faces_of_mem_openSimplex K
        (centroid_mem_openSimplex_of_mem_faces K) (hD.mem_faces ht) hs htc
      exact hts ▸ ht
    let d := D.filter (· ⊂ s)
    let e := D.filter (s ⊂ ·)
    have hsplit : D.erase s = d ∪ e := by
      ext t
      simp only [d, e, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hts, ht⟩
        rcases hD.subset_or_subset ht hsD with h | h
        · exact Or.inl ⟨ht, Finset.ssubset_iff_subset_ne.mpr ⟨h, hts⟩⟩
        · exact Or.inr ⟨ht, Finset.ssubset_iff_subset_ne.mpr ⟨h, Ne.symm hts⟩⟩
      · rintro (⟨ht, hlt⟩ | ⟨ht, hgt⟩)
        · exact ⟨hlt.ne, ht⟩
        · exact ⟨hgt.ne.symm, ht⟩
    have hu : u = (D.erase s).image (fun t => t.centroid ℝ id) := by
      rw [← Finset.erase_insert hcu, hins]
      ext v
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hvc, t, ht, rfl⟩
        exact ⟨t, ⟨fun h => hvc (h ▸ rfl), ht⟩, rfl⟩
      · rintro ⟨t, ⟨hts, ht⟩, rfl⟩
        refine ⟨?_, t, ht, rfl⟩
        intro h
        exact hts (injOn_faces_of_mem_openSimplex K
          (centroid_mem_openSimplex_of_mem_faces K) (hD.mem_faces ht) hs h)
    rw [hsplit, Finset.image_union] at hu
    refine ⟨d.image (fun t => t.centroid ℝ id), e.image (fun t => t.centroid ℝ id),
      ?_, ?_, ?_, hu⟩
    · rcases d.eq_empty_or_nonempty with hd0 | hdne
      · exact Or.inl (by rw [hd0, Finset.image_empty])
      · refine Or.inr ⟨d, ⟨?_, ?_⟩, hdne, rfl⟩
        · intro t ht
          have hlt := (Finset.mem_filter.mp ht).2
          exact ⟨hlt.subset, K.nonempty_of_mem_faces (hD.mem_faces
            (Finset.mem_of_mem_filter t ht)), hlt.ne⟩
        · exact fun _ ht _ hu => hD.subset_or_subset
            (Finset.mem_of_mem_filter _ ht) (Finset.mem_of_mem_filter _ hu)
    · rcases e.eq_empty_or_nonempty with he0 | hene
      · exact Or.inl (by rw [he0, Finset.image_empty])
      · exact Or.inr ⟨e, hD.mono (Finset.filter_subset _ _), hene,
          fun _ ht => (Finset.mem_filter.mp ht).2, rfl⟩
    · rw [hu] at hune
      exact Finset.union_nonempty.mp hune
  · rintro ⟨a, b, ha, hb, hne, rfl⟩
    obtain ⟨d, hd, hlt, rfl⟩ : ∃ d : Finset (Finset E), IsFlag K d ∧
        (∀ t ∈ d, t ⊂ s) ∧ a = d.image (fun t => t.centroid ℝ id) := by
      rcases ha with rfl | ⟨d, hd, _, rfl⟩
      · exact ⟨∅, ⟨by simp, by simp⟩, by simp, by simp⟩
      · exact ⟨d, hd.of_le (simplexBoundary_faces_subset_of_mem_faces K hs),
          fun t ht => Finset.ssubset_iff_subset_ne.mpr
            ⟨(hd.mem_faces ht).1, (hd.mem_faces ht).2.2⟩, rfl⟩
    obtain ⟨e, he, hgt, rfl⟩ : ∃ e : Finset (Finset E), IsFlag K e ∧
        (∀ t ∈ e, s ⊂ t) ∧ b = e.image (fun t => t.centroid ℝ id) := by
      rcases hb with rfl | ⟨e, he, _, hgt, rfl⟩
      · exact ⟨∅, ⟨by simp, by simp⟩, by simp, by simp⟩
      · exact ⟨e, he, hgt, rfl⟩
    have hde : IsFlag K (d ∪ e) := by
      refine ⟨?_, ?_⟩
      · intro t ht
        exact (Finset.mem_union.mp ht).elim (hd.mem_faces ·) (he.mem_faces ·)
      · intro t ht u hu
        rcases Finset.mem_union.mp ht with ht | ht
        · rcases Finset.mem_union.mp hu with hu | hu
          · exact hd.subset_or_subset ht hu
          · exact Or.inl ((hlt t ht).subset.trans (hgt u hu).subset)
        · rcases Finset.mem_union.mp hu with hu | hu
          · exact Or.inr ((hlt u hu).subset.trans (hgt t ht).subset)
          · exact he.subset_or_subset ht hu
    refine ⟨Finset.union_nonempty.mpr hne, ?_, insert s (d ∪ e), ?_,
      Finset.insert_nonempty _ _, ?_⟩
    · intro hc
      rcases Finset.mem_union.mp hc with hc | hc
      · obtain ⟨t, ht, htc⟩ := Finset.mem_image.mp hc
        exact (hlt t ht).ne (injOn_faces_of_mem_openSimplex K
          (centroid_mem_openSimplex_of_mem_faces K) (hd.mem_faces ht) hs htc)
      · obtain ⟨t, ht, htc⟩ := Finset.mem_image.mp hc
        exact (hgt t ht).ne (injOn_faces_of_mem_openSimplex K
          (centroid_mem_openSimplex_of_mem_faces K) (he.mem_faces ht) hs htc).symm
    · refine ⟨?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact hs
        · exact hde.mem_faces ht
      · intro t ht u hu
        have ht' := Finset.mem_insert.mp ht
        have hu' := Finset.mem_insert.mp hu
        rcases ht' with hts | htde
        · rcases hu' with hus | hude
          · exact Or.inl (by rw [hts, hus])
          · rcases Finset.mem_union.mp hude with hul | huur
            · exact Or.inr (by rw [hts]; exact (hlt u hul).subset)
            · exact Or.inl (by rw [hts]; exact (hgt u huur).subset)
        · rcases hu' with hus | hude
          · rcases Finset.mem_union.mp htde with htl | htur
            · exact Or.inl (by rw [hus]; exact (hlt t htl).subset)
            · exact Or.inr (by rw [hus]; exact (hgt t htur).subset)
          · exact hde.subset_or_subset htde hude
    · rw [Finset.image_insert, Finset.image_union]

end EdwardsKirbyDerivedHandlePair
