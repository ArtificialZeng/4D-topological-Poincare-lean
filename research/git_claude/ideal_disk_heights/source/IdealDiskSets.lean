import IdealDiskSetsTarget
import IdealPlacement

/-!
# Ideal design P5b-2a: the spatial facts of the placed capsules (proof)

`idealDiskSpatial_holds : idealDiskSpatialTarget`.

* `onSide_of_near_gap`: `wordMap e` is affine with slope `3⁻¹ ^ |e|`. A height closer to the closed gap of `e` than
  the gap width is `wordMap e s` with `0 < s < 1`; for a prefix `u ++ [d]` of `e` it is `wordMap u` of a point of
  the open third `d`, so it lies strictly on the side `d` of the gap of `u`.
* `placeOf_concat`: `placeOf (q ++ [st]) = placeMap q st`; every nonempty path is `q ++ [st]`.
* `placeOf_capsule_subset`: the capsule lies in `pathMap q '' subTorus st`, and for a longer path this lies in the
  tube of `a ++ [t]`, hence in `pathMap a '' subTorus t`.
* `hatch_of_mem_openTube`, `coreTube_of_mem_tube`: `pathMap q` is injective on the frame and `outer st` is
  injective, so a coincidence in the parent frame is a coincidence in the capsule frame; then the accepted trace
  `truncDisk_inter_preimage` of the capsule on its tube.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking.Whitehead (stageT spanMap spanDomain truncDisk hatchHomeo tubeChart
  truncDisk_inter_preimage spanMap_truncEdge_not_mem_openTube spanClosedTube truncDisk_subset_spanDomain)
open DS045CantorGapIntervals (closedGap leftEndpoint rightEndpoint wordMap wordMap_eq wordMap_append
  wordMap_strictMono wordMap_nonneg wordMap_le_one wordShift)
open Poincare4D.DigitPieceHeights (OnSide)
open Poincare4D.ActualDesignOpenCharts (gaugeH twistH)

/-! ### Heights near a closed gap -/

theorem affine_near (S N t y : ℝ) (hN : 0 < N) (hy1 : (S + 1 / 3) / N ≤ y) (hy2 : y ≤ (S + 2 / 3) / N)
    (ht : |t - y| < (S + 2 / 3) / N - (S + 1 / 3) / N) : 0 < t * N - S ∧ t * N - S < 1 := by
  obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
  have e1 : (S + 2 / 3) / N - (S + 1 / 3) / N = 1 / 3 / N := by ring
  rw [e1] at ht1 ht2
  have h1 : (S + 1 / 3) / N - 1 / 3 / N = S / N := by ring
  have h2 : (S + 2 / 3) / N + 1 / 3 / N = (S + 1) / N := by ring
  have ha : S / N < t := by linarith
  have hb : t < (S + 1) / N := by linarith
  rw [div_lt_iff₀ hN] at ha
  rw [lt_div_iff₀ hN] at hb
  constructor <;> linarith

/-- **Heights near a closed gap are on the word.** -/
theorem onSide_of_near_gap (e : List Bool) {t y : ℝ} (hy : y ∈ closedGap e)
    (ht : |t - y| < rightEndpoint e - leftEndpoint e) :
    ∀ (u : List Bool) (d : Bool), u ++ [d] <+: e → OnSide u d t := by
  rintro u d ⟨v, rfl⟩
  have hN : (0 : ℝ) < 3 ^ (u ++ [d] ++ v).length := by positivity
  have hl : leftEndpoint (u ++ [d] ++ v) =
      (wordShift (u ++ [d] ++ v) + 1 / 3) / 3 ^ (u ++ [d] ++ v).length := wordMap_eq _ _
  have hr : rightEndpoint (u ++ [d] ++ v) =
      (wordShift (u ++ [d] ++ v) + 2 / 3) / 3 ^ (u ++ [d] ++ v).length := wordMap_eq _ _
  have hy1 := hy.1
  have hy2 := hy.2
  rw [hl] at hy1
  rw [hr] at hy2
  rw [hl, hr] at ht
  have hs := affine_near _ _ t y hN hy1 hy2 ht
  have hts : wordMap (u ++ [d] ++ v)
      (t * 3 ^ (u ++ [d] ++ v).length - wordShift (u ++ [d] ++ v)) = t := by
    rw [wordMap_eq, show wordShift (u ++ [d] ++ v) + (t * 3 ^ (u ++ [d] ++ v).length -
      wordShift (u ++ [d] ++ v)) = t * 3 ^ (u ++ [d] ++ v).length by ring]
    exact mul_div_cancel_right₀ t hN.ne'
  obtain ⟨s, hs0, hs1, rfl⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ wordMap (u ++ [d] ++ v) s = t :=
    ⟨_, hs.1, hs.2, hts⟩
  have hm0 : 0 < wordMap v s := lt_of_le_of_lt (wordMap_nonneg le_rfl v) (wordMap_strictMono v hs0)
  have hm1 : wordMap v s < 1 := lt_of_lt_of_le (wordMap_strictMono v hs1) (wordMap_le_one le_rfl v)
  rw [wordMap_append, wordMap_append]
  cases d
  · show wordMap u (wordMap [false] (wordMap v s)) < leftEndpoint u
    refine wordMap_strictMono u ?_
    show ((if false = true then (2 : ℝ) else 0) + wordMap v s) / 3 < 1 / 3
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith
  · show rightEndpoint u < wordMap u (wordMap [true] (wordMap v s))
    refine wordMap_strictMono u ?_
    show (2 : ℝ) / 3 < ((if true = true then (2 : ℝ) else 0) + wordMap v s) / 3
    simp only [↓reduceIte]
    linarith

/-! ### The last step -/

theorem lastStep_concat (q : List Step) (st : Step) : lastStep (q ++ [st]) = st := by
  simp [lastStep]

theorem lastSign_concat (q : List Step) (st : Step) : lastSign (q ++ [st]) = st.s := by
  simp [lastSign]

theorem placeOf_concat (q : List Step) (st : Step) : placeOf (q ++ [st]) = placeMap q st := by
  unfold placeOf
  rw [lastStep_concat, List.dropLast_concat]

theorem exists_concat {p : List Step} (hp : p ≠ []) : ∃ (q : List Step) (st : Step), p = q ++ [st] := by
  rcases List.eq_nil_or_concat p with h | ⟨q, st, h⟩
  · exact absurd h hp
  · exact ⟨q, st, by rw [h, List.concat_eq_append]⟩

/-! ### Capsules in sub-solid-tori -/

theorem capsule_subset (q : List Step) (st : Step) :
    placeMap q st '' (spanMap '' spanDomain) ⊆ pathMap q '' subTorus st := by
  show (pathMap q ∘ outer st) '' _ ⊆ _
  rw [image_comp]
  exact image_mono (outer_capsule_subset st)

theorem stepMap_image_subset_subTorus (t : Step) : stepMap t '' stageT ⊆ subTorus t := by
  rintro _ ⟨y, hy, rfl⟩
  rw [stepMap_eq]
  refine outer_core_subset t ⟨_, ?_, rfl⟩
  exact ⟨mem_univ _, mem_closedBall_zero_iff.2
    (norm_core_le (fun _ : Fin 1 => t.s) 0 (mem_closedBall_zero_iff.1 hy.2))⟩

theorem pathMap_cons_image_subset (t : Step) (v : List Step) : pathMap (t :: v) '' stageT ⊆ subTorus t := by
  rw [pathMap_cons, image_comp]
  exact (image_mono (pathMap_mapsTo v).image_subset).trans (stepMap_image_subset_subTorus t)

/-- The capsule of `a ++ t :: u` lies in the sub-solid-torus of `t` in the frame of `a`. -/
theorem placeOf_capsule_subset (a : List Step) (t : Step) (u : List Step) :
    placeOf (a ++ t :: u) '' (spanMap '' spanDomain) ⊆ pathMap a '' subTorus t := by
  by_cases hu : u = []
  · subst hu
    rw [placeOf_concat]
    exact capsule_subset a t
  · obtain ⟨u₀, st, rfl⟩ := exists_concat hu
    have e : a ++ t :: (u₀ ++ [st]) = (a ++ t :: u₀) ++ [st] := by simp
    rw [e, placeOf_concat]
    refine (capsule_subset _ st).trans ?_
    refine (image_mono ((subTorus_subset_openT st).trans openT_subset_stageT)).trans ?_
    rw [pathMap_append, image_comp]
    exact image_mono (pathMap_cons_image_subset t u₀)

theorem disjoint_pathMap_image (a : List Step) {A B : Set (Real.Angle × ℂ)} (hA : A ⊆ stageT)
    (hB : B ⊆ stageT) (h : Disjoint A B) : Disjoint (pathMap a '' A) (pathMap a '' B) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have hxy : y = x := pathMap_injOn a (hB hy) (hA hx) he
  exact Set.disjoint_left.1 h hx (hxy ▸ hy)

theorem disjoint_capsules (a : List Step) (t t' : Step) (u u' : List Step) (hn : t.n = t'.n)
    (hk : (t.k : ℕ) ≠ (t'.k : ℕ)) :
    Disjoint (placeOf (a ++ t :: u) '' (spanMap '' spanDomain))
      (placeOf (a ++ t' :: u') '' (spanMap '' spanDomain)) :=
  (disjoint_pathMap_image a ((subTorus_subset_openT t).trans openT_subset_stageT)
    ((subTorus_subset_openT t').trans openT_subset_stageT) (disjoint_subTorus hn hk)).mono
    (placeOf_capsule_subset a t u) (placeOf_capsule_subset a t' u')

/-! ### Hatch points -/

/-- A point of the capsule of `q ++ [st]` in the open tube of `q ++ [st]` is a hatch point. -/
theorem hatch_of_mem_openTube (q : List Step) (st : Step) {x : ℝ × ℝ} (hx : x ∈ truncDisk 2)
    (h : placeMap q st (spanMap x) ∈ pathMap (q ++ [st]) '' openT) :
    ∃ (hh : Bool) (z : ℂ), ‖z‖ ≤ 2 ∧ x = hatchHomeo hh z := by
  obtain ⟨y, hy, hye⟩ := h
  have e1 : pathMap (q ++ [st]) y = pathMap q (stepMap st y) := by
    rw [pathMap_append]
    rfl
  rw [e1] at hye
  have hcap : outer st (spanMap x) ∈ subTorus st :=
    outer_capsule_subset st ⟨_, ⟨x, truncDisk_subset_spanDomain 2 hx, rfl⟩, rfl⟩
  have h1 : stepMap st y = outer st (spanMap x) :=
    pathMap_injOn q (openT_subset_stageT (stepMap_mapsTo_openT st hy))
      (openT_subset_stageT (subTorus_subset_openT st hcap)) hye
  rw [stepMap_eq] at h1
  have h2 : tubeChart (twistH (gaugeH st.s y)) = spanMap x := (outerH st).injective h1
  have hopen : spanMap x ∈ tubeChart '' ((univ : Set Real.Angle) ×ˢ ball (0 : ℂ) 2) := by
    refine ⟨twistH (gaugeH st.s y), ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩, h2⟩
    rw [norm_twist_gauge]
    exact mem_ball_zero_iff.1 hy.2
  have hclosed : spanMap x ∈ spanClosedTube 2 := by
    obtain ⟨w, ⟨-, hw⟩, hwe⟩ := hopen
    exact ⟨w, ⟨mem_univ _, ball_subset_closedBall hw⟩, hwe⟩
  have hmem : x ∈ truncDisk 2 ∩ spanMap ⁻¹' spanClosedTube 2 := ⟨hx, hclosed⟩
  rw [truncDisk_inter_preimage (by norm_num) le_rfl] at hmem
  rcases hmem with (hE | hA) | hB
  · exact absurd hopen (spanMap_truncEdge_not_mem_openTube hE)
  · obtain ⟨z, hz, rfl⟩ := hA
    exact ⟨false, z, mem_closedBall_zero_iff.1 hz, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := hB
    exact ⟨true, z, mem_closedBall_zero_iff.1 hz, rfl⟩

/-- A point of the capsule of `q ++ [st]` in the tube of `q ++ [st] ++ r` lies in the core tube of `r`. -/
theorem coreTube_of_mem_tube (q : List Step) (st : Step) (r : List Step) {x : ℝ × ℝ} (hx : x ∈ spanDomain)
    (h : placeMap q st (spanMap x) ∈ pathMap (q ++ [st] ++ r) '' stageT) : spanMap x ∈ coreTube st.s r := by
  have e : q ++ [st] ++ r = q ++ st :: r := by simp
  rw [e, ← placeMap_coreTube] at h
  obtain ⟨c, hc, hce⟩ := h
  have hcap : outer st (spanMap x) ∈ subTorus st := outer_capsule_subset st ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hc' : outer st c ∈ subTorus st := outer_core_subset st ⟨c, coreTube_subset_core st.s r hc, rfl⟩
  have h1 : outer st c = outer st (spanMap x) :=
    pathMap_injOn q (openT_subset_stageT (subTorus_subset_openT st hc'))
      (openT_subset_stageT (subTorus_subset_openT st hcap)) hce
  have h2 : c = spanMap x := (outerH st).injective h1
  rw [← h2]
  exact hc

/-- The capsule of a longer path lies in the open tube of every proper head. -/
theorem later_capsule (p r : List Step) (hr : r ≠ []) :
    placeOf (p ++ r) '' (spanMap '' spanDomain) ⊆ pathMap p '' openT ∧
    placeOf (p ++ r) '' (spanMap '' spanDomain) ⊆ pathMap (p ++ r.dropLast) '' stageT := by
  obtain ⟨r₀, st, rfl⟩ := exists_concat hr
  have e : p ++ (r₀ ++ [st]) = (p ++ r₀) ++ [st] := (List.append_assoc _ _ _).symm
  have hsub : placeOf (p ++ (r₀ ++ [st])) '' (spanMap '' spanDomain) ⊆ pathMap (p ++ r₀) '' openT := by
    rw [e, placeOf_concat]
    exact (capsule_subset _ st).trans (image_mono (subTorus_subset_openT st))
  constructor
  · refine hsub.trans ?_
    rw [pathMap_append, image_comp]
    exact image_mono (pathMap_mapsTo_openT r₀).image_subset
  · rw [List.dropLast_concat]
    exact hsub.trans (image_mono openT_subset_stageT)

/-- **The spatial facts of the placed capsules** (frozen `idealDiskSpatialTarget`). -/
theorem idealDiskSpatial_holds : idealDiskSpatialTarget := by
  refine ⟨fun e t y hy ht => onSide_of_near_gap e hy ht, ?_, placeOf_capsule_subset,
    fun a t t' u u' hn hk => disjoint_capsules a t t' u u' hn hk, ?_, ?_, later_capsule⟩
  · intro p hp
    obtain ⟨q, st, rfl⟩ := exists_concat hp
    exact ⟨by rw [List.dropLast_concat, lastStep_concat], by rw [lastSign_concat, lastStep_concat]⟩
  · intro p hp x hx h
    obtain ⟨q, st, rfl⟩ := exists_concat hp
    rw [placeOf_concat] at h
    exact hatch_of_mem_openTube q st hx h
  · intro p hp r x hx h
    obtain ⟨q, st, rfl⟩ := exists_concat hp
    rw [placeOf_concat] at h
    rw [lastSign_concat]
    exact coreTube_of_mem_tube q st r hx h

end Poincare4D.IdealDesign
