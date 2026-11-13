import OneChunkTarget

/-!
LEAD-CL-H6-CHUNK. PROVED point-set part only. Original theorem INCOMPLETE.

`chunkTrajectoryBridgeTarget_holds`: from certified chunk products and a marked
itinerary (both INPUTS) to compact block charts. No chunk, product or itinerary is
constructed here; their existence for Freedman's chunks remains open.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.Section10H6
open Section10Skeleton Section10SkeletonR3 OriginalCountableMorseDecomposition ProperCobordism
open Section10RequestBridge CompactBlockStage

section Bridge
variable {P : Type} [TopologicalSpace P] {U : Opens P}

theorem affineTime_zero (a b : unitInterval) : affineTime a b 0 = a := by
  apply Subtype.ext; simp [affineTime]

theorem affineTime_one (a b : unitInterval) : affineTime a b 1 = b := by
  apply Subtype.ext; simp [affineTime]

theorem continuous_affineTime {X : Type} [TopologicalSpace X] {a b t : X → unitInterval}
    (ha : Continuous a) (hb : Continuous b) (ht : Continuous t) :
    Continuous fun x => affineTime (a x) (b x) (t x) := by
  have ha' : Continuous fun x => ((a x : unitInterval) : ℝ) := continuous_subtype_val.comp ha
  have hb' : Continuous fun x => ((b x : unitInterval) : ℝ) := continuous_subtype_val.comp hb
  have ht' : Continuous fun x => ((t x : unitInterval) : ℝ) := continuous_subtype_val.comp ht
  unfold affineTime
  exact Continuous.subtype_mk (((continuous_const.sub ht').mul ha').add (ht'.mul hb')) _

variable {S : ChunkSystem U} (L : Itinerary S)

theorem Itinerary.continuous_mark (i : ℕ) : Continuous (L.mark i) := by
  have he := (S.product i).e.continuous
  have h1 : Continuous fun x : (S.Z i).carrier => ((S.product i).e x).1 := continuous_fst.comp he
  have h2 : Continuous fun x : (S.Z i).carrier => ((S.product i).e x).2 := continuous_snd.comp he
  exact ((L.base i).continuous.comp h1).prodMk
    (continuous_affineTime ((L.start i).continuous.comp h1) ((L.stop i).continuous.comp h1) h2)

theorem Itinerary.mark_lower (i : ℕ) (x : W U) (h : x ∈ (S.Z i).lower) :
    L.mark i ⟨x,(S.Z i).lower_in h⟩ = (L.base i ⟨x,h⟩, L.start i ⟨x,h⟩) := by
  have he : (S.product i).e ⟨x,(S.Z i).lower_in h⟩ = (⟨x,h⟩,0) := (S.product i).lower ⟨x,h⟩
  simp only [Itinerary.mark, ChunkSystem.mark, he, affineTime_zero]

theorem Itinerary.mark_upper (i : ℕ) (x : W U) (h : x ∈ (S.Z i).upper) :
    L.mark i ⟨x,(S.Z i).upper_in h⟩ =
      (L.base i ((S.product i).e ⟨x,(S.Z i).upper_in h⟩).1,
        L.stop i ((S.product i).e ⟨x,(S.Z i).upper_in h⟩).1) := by
  have h2 : ((S.product i).e ⟨x,(S.Z i).upper_in h⟩).2 = 1 :=
    ((S.product i).upper ⟨x,(S.Z i).upper_in h⟩).mp h
  simp only [Itinerary.mark, ChunkSystem.mark, h2, affineTime_one]

/-- Shared-face identification: the mark of a point does not depend on the chunk. -/
theorem Itinerary.mark_overlap (i j : ℕ) (x : W U) (hi : x ∈ (S.Z i).carrier)
    (hj : x ∈ (S.Z j).carrier) : L.mark i ⟨x,hi⟩ = L.mark j ⟨x,hj⟩ := by
  by_cases hij : i = j
  · subst hij; rfl
  · rcases L.faces i j hij ⟨hi,hj⟩ with (⟨hu,hl⟩ | ⟨hl,hu⟩) | ⟨hs,hs'⟩
    · obtain ⟨hb,ht⟩ := L.continuation i j x hu hl
      exact (L.mark_upper i x hu).trans ((Prod.ext hb ht).symm.trans (L.mark_lower j x hl).symm)
    · obtain ⟨hb,ht⟩ := L.continuation j i x hu hl
      exact (L.mark_lower i x hl).trans ((Prod.ext hb ht).trans (L.mark_upper j x hu).symm)
    · exact L.side_agree i j x hs hs'

/-- Unique bottom marks: the physical bottom point of `p` has mark `(p,0)`. -/
theorem Itinerary.mark_bottom (i : ℕ) (p : P) (hi : bottom (U : Set P) p ∈ (S.Z i).carrier) :
    L.mark i ⟨bottom (U : Set P) p,hi⟩ = (p,0) := by
  obtain ⟨j,hj⟩ := L.bottom_cover p
  obtain ⟨hb,hs⟩ := L.rooted j ⟨_,hj⟩ p rfl
  rw [L.mark_overlap i j _ hi ((S.Z j).lower_in hj), L.mark_lower j _ hj, hb, hs]

/-- Complete trajectories: every bottom mark and time is attained, in at most two chunks. -/
theorem Itinerary.complete (p : P) (s : unitInterval) :
    ∃ i, ∃ x : (S.Z i).carrier, L.mark i x = (p,s) := by
  obtain ⟨i,hi⟩ := L.bottom_cover p
  obtain ⟨hb,hs⟩ := L.rooted i ⟨_,hi⟩ p rfl
  have hw := L.window i ⟨_,hi⟩
  rw [hs] at hw
  have hbpos : (0:ℝ) < (L.stop i ⟨_,hi⟩ : unitInterval) := hw
  by_cases hsb : (s : ℝ) ≤ (L.stop i ⟨_,hi⟩ : unitInterval)
  · let t : unitInterval := ⟨(s:ℝ) / (L.stop i ⟨_,hi⟩ : unitInterval),
      div_nonneg s.property.1 hbpos.le, (div_le_one hbpos).mpr hsb⟩
    refine ⟨i, (S.product i).e.symm (⟨_,hi⟩,t), ?_⟩
    simp only [Itinerary.mark, ChunkSystem.mark, Homeomorph.apply_symm_apply, hb, hs]
    refine Prod.ext rfl (Subtype.ext ?_)
    simp only [affineTime, t, Set.Icc.coe_zero, mul_zero, zero_add]
    field_simp
  · have hlt : (L.stop i ⟨_,hi⟩ : unitInterval) < s := lt_of_not_ge hsb
    have hb1 : L.stop i ⟨_,hi⟩ < 1 := lt_of_lt_of_le hlt s.property.2
    obtain ⟨j,hj⟩ := L.forward i ⟨_,hi⟩ hb1
    have hu : ((S.product i).e.symm (⟨_,hi⟩,1)).val ∈ (S.Z i).upper := by
      apply ((S.product i).upper _).mpr
      rw [Homeomorph.apply_symm_apply]
    obtain ⟨hbase,hstart⟩ := L.continuation i j _ hu hj
    have hee : (S.product i).e ⟨((S.product i).e.symm (⟨_,hi⟩,1)).val,(S.Z i).upper_in hu⟩ =
        (⟨_,hi⟩,1) := (S.product i).e.apply_symm_apply _
    rw [hee] at hbase hstart
    have hstop : L.stop j ⟨_,hj⟩ = 1 := by
      rcases L.two_legs j ⟨_,hj⟩ with h0 | h1
      · exfalso
        rw [hstart] at h0
        rw [h0] at hbpos
        exact lt_irrefl _ hbpos
      · exact h1
    have hb1' : (L.stop i ⟨_,hi⟩ : ℝ) < 1 := hb1
    have hden : (0:ℝ) < 1 - (L.stop i ⟨_,hi⟩ : unitInterval) := by linarith
    let t : unitInterval := ⟨((s:ℝ) - (L.stop i ⟨_,hi⟩ : unitInterval)) /
        (1 - (L.stop i ⟨_,hi⟩ : unitInterval)),
      div_nonneg (by linarith [show ((L.stop i ⟨_,hi⟩ : unitInterval) : ℝ) < s from hlt]) hden.le,
      (div_le_one hden).mpr (by linarith [s.property.2])⟩
    refine ⟨j, (S.product j).e.symm (⟨_,hj⟩,t), ?_⟩
    simp only [Itinerary.mark, ChunkSystem.mark, Homeomorph.apply_symm_apply, hbase, hstart,
      hstop, hb]
    refine Prod.ext rfl (Subtype.ext ?_)
    simp only [affineTime, t, Set.Icc.coe_one, mul_one]
    field_simp
    ring

/-- Properness on the target side: over a compact set of bottom marks only
finitely many chunks occur. Uses `two_legs`, `backward`, `start_zero`, `continuation`. -/
theorem Itinerary.finite_over_compact (K : Set P) (hK : IsCompact K) :
    {j | ∃ x : (S.Z j).carrier, (L.mark j x).1 ∈ K}.Finite := by
  have hbK : IsCompact (bottom (U : Set P) '' K) := hK.image (bottom (U : Set P)).continuous
  have h1 := S.locallyFinite.finite_nonempty_inter_compact hbK
  have hc : IsCompact (⋃ i ∈ {i | ((S.Z i).carrier ∩ bottom (U : Set P) '' K).Nonempty},
      (S.Z i).carrier) := h1.isCompact_biUnion (fun i _ => (S.Z i).compact)
  have h2 := S.locallyFinite.finite_nonempty_inter_compact hc
  refine (h1.union h2).subset ?_
  rintro j ⟨x,hx⟩
  set y := ((S.product j).e x).1 with hy
  have hyK : L.base j y ∈ K := hx
  rcases (L.start j y).property.1.eq_or_lt with h0 | hpos
  · left
    have h0' : L.start j y = 0 := Subtype.ext h0.symm
    exact ⟨y.val, (S.Z j).lower_in y.property, _, hyK, (L.start_zero j y h0').symm⟩
  · have hpos' : 0 < L.start j y := hpos
    obtain ⟨i,hi⟩ := L.backward j y hpos'
    obtain ⟨hbase,hstart⟩ := L.continuation i j y.val hi y.property
    set y' := ((S.product i).e ⟨y.val,(S.Z i).upper_in hi⟩).1 with hy'
    have hi1 : ((S.Z i).carrier ∩ bottom (U : Set P) '' K).Nonempty := by
      rcases L.two_legs i y' with h0 | h1'
      · refine ⟨y'.val, (S.Z i).lower_in y'.property, L.base i y', ?_, (L.start_zero i y' h0).symm⟩
        rw [← hbase]; exact hyK
      · exfalso
        have hw := L.window j y
        rw [show L.start j y = L.stop i y' from hstart, h1'] at hw
        exact not_lt_of_ge (L.stop j y).property.2 hw
    right
    exact ⟨y.val, (S.Z j).lower_in y.property,
      mem_biUnion (show i ∈ {i | ((S.Z i).carrier ∩ bottom (U : Set P) '' K).Nonempty} from hi1)
        ((S.Z i).upper_in hi)⟩

variable [T2Space P] [LocallyCompactSpace P]

/-- The compact block charts of an itinerary: blocks are the chunk carriers and
charts are the normalized marks. -/
def Itinerary.blockCharts : CompactBlockCharts (W U) (P × unitInterval) :=
  haveI : ∀ i, CompactSpace (S.Z i).carrier :=
    fun i => isCompact_iff_compactSpace.mp (S.Z i).compact
  have hinj : ∀ i, Injective (L.mark i) := fun i x x' h => Subtype.ext (L.unique i i x x' h)
  { B := fun i => (S.Z i).carrier
    C := fun i => range (L.mark i)
    compactB := fun i => (S.Z i).compact
    compactC := fun i => isCompact_range (L.continuous_mark i)
    chart := fun i => ((L.continuous_mark i).isClosedEmbedding (hinj i)).isEmbedding.toHomeomorph
    overlap := fun i j x hi hj => L.mark_overlap i j x hi hj
    incidence := by
      intro i j x
      constructor
      · rintro ⟨x',hx'⟩
        have := L.unique j i x' x hx'
        rw [← this]; exact x'.property
      · intro hj
        exact ⟨⟨x.val,hj⟩, (L.mark_overlap i j x.val x.property hj).symm⟩
    coverB := by
      intro w
      obtain ⟨V,hV,hfin⟩ := S.locallyFinite w
      obtain ⟨n,hn⟩ := hfin.bddAbove
      refine ⟨n, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hV ?_)⟩
      intro v hv
      obtain ⟨i,hi⟩ := S.cover v
      exact ⟨i, hn ⟨v,hi,hv⟩, hi⟩
    coverC := by
      rintro ⟨p,s⟩
      obtain ⟨K,hK,hpK⟩ := exists_compact_mem_nhds p
      obtain ⟨n,hn⟩ := (L.finite_over_compact K hK).bddAbove
      refine ⟨n, mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (prod_mem_nhds hpK Filter.univ_mem) ?_)⟩
      rintro ⟨p',s'⟩ ⟨hp',-⟩
      obtain ⟨i,x,hx⟩ := L.complete p' s'
      exact ⟨i, hn ⟨x, by rw [hx]; exact hp'⟩, x, hx⟩ }

/-- PROVED: the frozen H6→H7 interface. -/
theorem chunkTrajectoryBridgeTarget_holds : chunkTrajectoryBridgeTarget := by
  intro P _ _ _ U S L
  exact ⟨L.blockCharts, fun _ => rfl, fun _ _ _ _ => rfl,
    fun i p hB => L.mark_bottom i p hB⟩

end Bridge
end Poincare4D.Section10H6
