import Submission.P4D.Port436
import Submission.P4D.DerivedHandleLink
import Submission.P4D.BarycentricCoordinates

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyDerivedHandlePair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coordinate_pos_of_openSimplex
    {K : Geometry.SimplicialComplex ℝ E} {e : Finset E} (he : e ∈ K.faces)
    {x : E} (hx : x ∈ openSimplex e) {v : E} (hv : v ∈ e) :
    0 < barycentricCoordinate K v x := by
  have hxc := openSimplex_subset_convexHull e hx
  rw [barycentricCoordinate_eq K he hxc, ite_eq_left hv]
  exact (mem_openSimplex_self_iff (K.indep he) hxc).mp hx v hv

theorem coordinate_pos_of_dominates
    {K : Geometry.SimplicialComplex ℝ E} {x : E} (hx : x ∈ K.space) {v : E}
    (hmax : ∀ w, barycentricCoordinate K w x ≤ barycentricCoordinate K v x) :
    0 < barycentricCoordinate K v x := by
  obtain ⟨e, he, hxe⟩ := exists_face_mem_openSimplex K hx
  obtain ⟨w, hw⟩ := K.nonempty_of_mem_faces he
  exact (coordinate_pos_of_openSimplex he hxe hw).trans_le (hmax w)

/-- Global dual-vertex membership is exactly the maximum-coordinate condition. -/
theorem mem_dualVertex_iff_dominates
    (K : Geometry.SimplicialComplex ℝ E) {v : E} (hv : {v} ∈ K.faces) {x : E} :
    x ∈ (dualCell K {v} hv).space ↔
      x ∈ K.space ∧ ∀ w, barycentricCoordinate K w x ≤ barycentricCoordinate K v x := by
  constructor
  · intro hx
    obtain ⟨u, hu, hxu⟩ := (dualCell K {v} hv).mem_space_iff.mp hx
    obtain ⟨d, hd, hne, hcontains, rfl⟩ := (mem_dualCell_faces_iff K hv).mp hu
    obtain ⟨e, he, htop⟩ := hd.exists_top hne
    have hve : v ∈ e := hcontains e he (Finset.mem_singleton_self _)
    have heK := hd.mem_faces he
    have hface : (d.image fun f => f.centroid ℝ id) ∈
        (faceNeighborhood e (K.indep heK) {v}).faces := by
      refine ⟨d, ?_, (fun _ hf _ hg => hd.subset_or_subset hf hg), hne, ?_, rfl⟩
      · exact fun f hf => ⟨K.nonempty_of_mem_faces (hd.mem_faces hf), htop f hf⟩
      · intro f hf
        exact ⟨v, Finset.mem_inter.mpr
          ⟨hcontains f hf (Finset.mem_singleton_self _), Finset.mem_singleton_self _⟩⟩
    have hxnb := (faceNeighborhood e (K.indep heK) {v}).convexHull_subset_space hface hxu
    obtain ⟨hxe, w, hw, hmax⟩ := (mem_faceNeighborhood_space_iff (K.indep heK)
      (Finset.singleton_subset_iff.mpr hve) (Finset.singleton_nonempty _)).mp hxnb
    have hwv : w = v := Finset.mem_singleton.mp hw
    subst w
    refine ⟨K.convexHull_subset_space heK hxe, fun w => ?_⟩
    rw [barycentricCoordinate_eq K heK hxe, barycentricCoordinate_eq K heK hxe,
      ite_eq_left hve]
    by_cases hwe : w ∈ e
    · rw [ite_eq_left hwe]
      exact hmax w hwe
    · rw [ite_eq_right hwe]
      exact weights_nonneg hxe hve
  · rintro ⟨hxK, hmax⟩
    obtain ⟨e, he, hxe⟩ := K.mem_space_iff.mp hxK
    have hvpos := coordinate_pos_of_dominates hxK hmax
    have hve : v ∈ e := by
      by_contra hnot
      rw [barycentricCoordinate_eq K he hxe, ite_eq_right hnot] at hvpos
      exact (lt_irrefl 0 hvpos)
    have hxnb : x ∈ (faceNeighborhood e (K.indep he) {v}).space := by
      apply (mem_faceNeighborhood_space_iff (K.indep he)
        (Finset.singleton_subset_iff.mpr hve) (Finset.singleton_nonempty _)).mpr
      refine ⟨hxe, v, Finset.mem_singleton_self _, fun w hw => ?_⟩
      have h := hmax w
      simpa only [barycentricCoordinate_eq K he hxe, ite_eq_left hw, ite_eq_left hve] using h
    apply space_mono_of_faces_subset (K := dualCell K {v} hv)
      (L := faceNeighborhood e (K.indep he) {v}) ?_ hxnb
    rintro u ⟨d, hd, hchain, hne, hmeet, rfl⟩
    refine (mem_dualCell_faces_iff K hv).mpr ⟨d, ⟨?_, hchain⟩, hne, ?_, rfl⟩
    · exact fun f hf => K.down_closed he (hd f hf).2 (hd f hf).1
    · intro f hf
      obtain ⟨w, hw⟩ := hmeet f hf
      obtain ⟨hwf, hwv⟩ := Finset.mem_inter.mp hw
      exact Finset.singleton_subset_iff.mpr ((Finset.mem_singleton.mp hwv) ▸ hwf)

/-- The actual conical boundary is exactly where another coordinate ties the center. -/
theorem mem_dualVertex_base_iff_tie
    (K : Geometry.SimplicialComplex ℝ E) {v : E} (hv : {v} ∈ K.faces) {x : E} :
    x ∈ (upperLink K {v}).space ↔
      x ∈ (dualCell K {v} hv).space ∧
        ∃ w, w ≠ v ∧ barycentricCoordinate K w x = barycentricCoordinate K v x := by
  constructor
  · intro hx
    obtain ⟨u, hu, hxu⟩ := (upperLink K {v}).mem_space_iff.mp hx
    obtain ⟨d, hd, hne, hgt, rfl⟩ := (mem_upperLink_faces_iff K {v}).mp hu
    have hxd : x ∈ (dualCell K {v} hv).space :=
      (dualCell K {v} hv).convexHull_subset_space
        ((mem_dualCell_faces_iff K hv).mpr
          ⟨d, hd, hne, fun f hf => (hgt f hf).subset, rfl⟩) hxu
    obtain ⟨m, hm, hbot⟩ := hd.exists_bot hne
    obtain ⟨w, hwm, hwnot⟩ := Finset.exists_of_ssubset (hgt m hm)
    have hwv : w ≠ v := fun h => hwnot (h ▸ Finset.mem_singleton_self _)
    have hwK : {w} ∈ K.faces := K.down_closed (hd.mem_faces hm)
      (Finset.singleton_subset_iff.mpr hwm) (Finset.singleton_nonempty _)
    have hxw : x ∈ (dualCell K {w} hwK).space :=
      (dualCell K {w} hwK).convexHull_subset_space
        ((mem_dualCell_faces_iff K hwK).mpr
          ⟨d, hd, hne, fun f hf => Finset.singleton_subset_iff.mpr (hbot f hf hwm), rfl⟩) hxu
    exact ⟨hxd, w, hwv, le_antisymm
      (((mem_dualVertex_iff_dominates K hv).mp hxd).2 w)
      (((mem_dualVertex_iff_dominates K hwK).mp hxw).2 v)⟩
  · rintro ⟨hxd, w, hwv, hwtie⟩
    obtain ⟨hxK, hmax⟩ := (mem_dualVertex_iff_dominates K hv).mp hxd
    obtain ⟨e, he, hxe⟩ := K.mem_space_iff.mp hxK
    have hwpos : 0 < barycentricCoordinate K w x :=
      hwtie ▸ coordinate_pos_of_dominates hxK hmax
    have hwe : w ∈ e := by
      by_contra hnot
      rw [barycentricCoordinate_eq K he hxe, ite_eq_right hnot] at hwpos
      exact lt_irrefl 0 hwpos
    have hwK := K.down_closed he (Finset.singleton_subset_iff.mpr hwe)
      (Finset.singleton_nonempty w)
    have hxw : x ∈ (dualCell K {w} hwK).space :=
      (mem_dualVertex_iff_dominates K hwK).mpr ⟨hxK, fun z => by rw [hwtie]; exact hmax z⟩
    have hxsd : x ∈ (barycentricSubdivision K).space :=
      space_mono_of_faces_subset (dualCell_faces_subset K hv) hxd
    obtain ⟨u, hu, hxuo⟩ := exists_face_mem_openSimplex (barycentricSubdivision K) hxsd
    have huv := mem_faces_of_mem_openSimplex_of_mem_space (dualCell_faces_subset K hv)
      hu hxuo hxd
    have huw := mem_faces_of_mem_openSimplex_of_mem_space (dualCell_faces_subset K hwK)
      hu hxuo hxw
    obtain ⟨d, hd, hne, hsubv, rfl⟩ := (mem_dualCell_faces_iff K hv).mp huv
    have hsubw := (mem_dualCell_faces_iff_of_flag hwK hd hne).mp huw
    apply (upperLink K {v}).convexHull_subset_space
      ((mem_upperLink_faces_iff K {v}).mpr ⟨d, hd, hne, ?_, rfl⟩)
      (openSimplex_subset_convexHull _ hxuo)
    intro f hf
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsubv f hf, ?_⟩
    intro heq
    have hwm := hsubw f hf (Finset.mem_singleton_self _)
    rw [← heq, Finset.mem_singleton] at hwm
    exact hwv hwm

/-- Exact original-face attaching trace, expressed by lower-coordinate ties. -/
theorem mem_lowerTrace_iff_lower_tie
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces) {x : E} :
    x ∈ lowerTrace K s ↔ x ∈ (derivedNeighborhoodCell K s).space ∧
      ∃ t : Finset E, t.Nonempty ∧ t ⊂ s ∧
        barycentricCoordinate (barycentricSubdivision K) (t.centroid ℝ id) x =
          barycentricCoordinate (barycentricSubdivision K) (s.centroid ℝ id) x := by
  have hv := singleton_centroid_mem_barycentricSubdivision K hs
  constructor
  · rintro ⟨hxs, hx⟩
    obtain ⟨t, ⟨htne, hts⟩, hxt⟩ := mem_iUnion₂.mp hx
    have ht := K.down_closed hs hts.subset htne
    have hw := singleton_centroid_mem_barycentricSubdivision K ht
    have hsv : x ∈ (dualCell (barycentricSubdivision K) {s.centroid ℝ id} hv).space :=
      (derivedNeighborhoodCell_eq_dualCell K hs) ▸ hxs
    have htw : x ∈ (dualCell (barycentricSubdivision K) {t.centroid ℝ id} hw).space :=
      (derivedNeighborhoodCell_eq_dualCell K ht) ▸ hxt
    exact ⟨hxs, t, htne, hts, le_antisymm
      (((mem_dualVertex_iff_dominates _ hv).mp hsv).2 _)
      (((mem_dualVertex_iff_dominates _ hw).mp htw).2 _)⟩
  · rintro ⟨hxs, t, htne, hts, htie⟩
    have ht := K.down_closed hs hts.subset htne
    have hw := singleton_centroid_mem_barycentricSubdivision K ht
    have hsv : x ∈ (dualCell (barycentricSubdivision K) {s.centroid ℝ id} hv).space :=
      (derivedNeighborhoodCell_eq_dualCell K hs) ▸ hxs
    obtain ⟨hxK, hmax⟩ := (mem_dualVertex_iff_dominates _ hv).mp hsv
    have htw : x ∈ (dualCell (barycentricSubdivision K) {t.centroid ℝ id} hw).space :=
      (mem_dualVertex_iff_dominates _ hw).mpr ⟨hxK, fun w => by rw [htie]; exact hmax w⟩
    have hxt : x ∈ (derivedNeighborhoodCell K t).space := by
      rw [derivedNeighborhoodCell_eq_dualCell K ht]
      exact htw
    exact ⟨hxs, mem_iUnion₂.mpr ⟨t, ⟨htne, hts⟩, hxt⟩⟩

end EdwardsKirbyDerivedHandlePair
