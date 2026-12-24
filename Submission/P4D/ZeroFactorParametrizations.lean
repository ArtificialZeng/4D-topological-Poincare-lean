import Submission.P4D.Port436
import Submission.P4D.FactorRoundParametrizations

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Metric Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyExpandedDerivedChart
open EdwardsKirbyDerivedHandlePair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cone_space_eq_singleton_of_empty {A : Geometry.SimplicialComplex ℝ E} {v : E}
    (hA : IsConeBase v A) (hempty : A.faces = ∅) : (coneComplex hA).space = {v} := by
  ext x
  constructor
  · intro hx
    obtain ⟨e, he, hxe⟩ := (coneComplex hA).mem_space_iff.mp hx
    have heq : e = {v} := by
      rcases he with he | he | ⟨f, hf, _⟩
      · exact (hempty ▸ he : e ∈ (∅ : Set (Finset E))).elim
      · exact he
      · exact (hempty ▸ hf : f ∈ (∅ : Set (Finset E))).elim
    simpa only [heq, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using hxe
  · intro hx
    have hxv : x = v := mem_singleton_iff.mp hx
    subst x
    exact (coneComplex hA).subset_space (Or.inr (Or.inl rfl)) (Finset.mem_singleton_self v)

theorem exists_zero_dual_param (L : Geometry.SimplicialComplex ℝ E) {v : E} (hv : {v} ∈ L.faces)
    (hspace : L.space = {v}) :
    ∃ f : RoundDisk 0 ≃ₜ (dualCell L {v} hv).space,
      ∀ p, (f p : E) ∈ (upperLink L {v}).space ↔ ‖p.val‖ = 1 := by
  have hvc : v ∈ (dualCell L {v} hv).space := by
    apply (mem_dualVertex_iff_dominates L hv).mpr
    refine ⟨hspace ▸ mem_singleton v, fun w => ?_⟩
    rw [coordinate_vertex hv (Finset.mem_singleton_self v) w,
      coordinate_vertex hv (Finset.mem_singleton_self v) v]
    by_cases hw : w = v <;> simp [hw]
  have huniq : ∀ x : (dualCell L {v} hv).space, x.val = v := fun x =>
    mem_singleton_iff.mp (hspace ▸ ((mem_dualVertex_iff_dominates L hv).mp x.property).1)
  let _ : Unique (dualCell L {v} hv).space :=
    ⟨⟨⟨v, hvc⟩⟩, fun x => Subtype.ext (huniq x)⟩
  let f : RoundDisk 0 ≃ₜ (dualCell L {v} hv).space := Homeomorph.homeomorphOfUnique _ _
  refine ⟨f, fun p => ?_⟩
  have hnot : (f p : E) ∉ (upperLink L {v}).space := by
    intro hp
    obtain ⟨_, w, hwv, htie⟩ := (mem_dualVertex_base_iff_tie L hv).mp hp
    rw [huniq (f p), coordinate_vertex hv (Finset.mem_singleton_self v) w,
      coordinate_vertex hv (Finset.mem_singleton_self v) v, ite_eq_right hwv] at htie
    simp at htie
  have hp0 : p.val = 0 := Subsingleton.elim _ _
  simp only [hp0, norm_zero, zero_ne_one, iff_false]
  exact hnot

variable (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)

theorem lowerCone_zero_space (hcard : s.card = 1) : (lowerCone K hs).space = {s.centroid ℝ id} := by
  apply cone_space_eq_singleton_of_empty
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro a ⟨d, hd, hne, _⟩
  obtain ⟨t, ht⟩ := hne
  have htB := hd.mem_faces ht
  have hts : t ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨htB.1, htB.2.2⟩
  have := Finset.card_pos.mpr htB.2.1
  have := Finset.card_lt_card hts
  omega

theorem exists_lower_zero_round_param (hcard : s.card = 1) :
    ∃ f : RoundDisk 0 ≃ₜ (lowerFactor K hs).space,
      ∀ p, (f p : E) ∈ (upperLink (lowerCone K hs) {s.centroid ℝ id}).space ↔ ‖p.val‖ = 1 :=
  exists_zero_dual_param (lowerCone K hs) (center_mem_lowerCone K hs) (lowerCone_zero_space K hs hcard)

theorem upperCone_maximal_space (hmax : ∀ t ∈ K.faces, s ⊆ t → s = t) :
    (upperCone K hs).space = {s.centroid ℝ id} := by
  apply cone_space_eq_singleton_of_empty
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro a ⟨d, hd, hne, hgt, _⟩
  obtain ⟨t, ht⟩ := hne
  have hst := hgt t ht
  exact hst.ne (hmax t (hd.mem_faces ht) hst.subset)

theorem exists_upper_zero_round_param (hmax : ∀ t ∈ K.faces, s ⊆ t → s = t) :
    ∃ f : RoundDisk 0 ≃ₜ (upperFactor K hs).space,
      ∀ p, (f p : E) ∈ (upperLink (upperCone K hs) {s.centroid ℝ id}).space ↔ ‖p.val‖ = 1 :=
  exists_zero_dual_param (upperCone K hs) (center_mem_upperCone K hs) (upperCone_maximal_space K hs hmax)

end EdwardsKirbyExpandedDerivedChart
