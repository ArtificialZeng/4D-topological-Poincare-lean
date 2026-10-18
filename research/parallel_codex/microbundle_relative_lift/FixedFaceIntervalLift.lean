import Poincare4D.Freedman.Smoothing.Microbundle.GlobalIntervalLift

/-! A genuine interval-retraction lift fixing the entire endpoint fibre, on its
actual representative source. No endpoint-fixing lift is an input. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle

open Set Topology TopologicalSpace
open scoped ContinuousMap

variable {E A T ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace A] [TopologicalSpace T]

private theorem compose_raise_one (lam : ι → C(A, unitInterval))
    (l : List ι) (a : A) (t : unitInterval) (i : ι) (hi : i ∈ l)
    (hone : lam i a = 1) :
    composeBase (fun j ↦ intervalRaise (lam j)) l (a, t) = (a, 1) := by
  induction l with
  | nil => simp only [List.not_mem_nil] at hi
  | cons j l ih =>
    have hfst : (composeBase (fun k ↦ intervalRaise (lam k)) l (a,t)).1 = a :=
      composeBase_preserves _ Prod.fst (fun _ _ ↦ rfl) l (a,t)
    rcases List.mem_cons.mp hi with rfl | hi
    · apply Prod.ext
      · exact hfst
      · change max (composeBase (fun k ↦ intervalRaise (lam k)) l (a,t)).2
          (lam i (composeBase (fun k ↦ intervalRaise (lam k)) l (a,t)).1) = 1
        rw [hfst, hone]
        exact max_eq_right (unitInterval.le_one _)
    · change intervalRaise (lam j) (composeBase (fun k ↦ intervalRaise (lam k)) l (a,t)) = _
      rw [ih hi]
      exact Prod.ext rfl (max_eq_left (unitInterval.le_one _))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem compose_fixed_face (ξ : Microbundle E (A × unitInterval) T)
    (lam : ι → C(A, unitInterval))
    (R : ∀ i, BundleMapRepresentative ξ ξ (intervalRaise (lam i)))
    (hR : ∀ i z, z ∈ (R i).source →
      lam i (ξ.projection z).1 ≤ (ξ.projection z).2 → (R i).toFun z = z)
    (l : List ι) (z : T)
    (hz : z ∈ (composeRepresentatives ξ (fun i ↦ intervalRaise (lam i)) R l).source)
    (hface : (ξ.projection z).2 = 1) :
    (composeRepresentatives ξ (fun i ↦ intervalRaise (lam i)) R l).toFun z = z := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change z ∈ (composeRepresentatives ξ (fun j ↦ intervalRaise (lam j)) R l).source ∩
      (composeRepresentatives ξ (fun j ↦ intervalRaise (lam j)) R l).toFun ⁻¹'
        (R i).source at hz
    have he := ih hz.1
    have hzi : z ∈ (R i).source := he ▸ hz.2
    change (R i).toFun
      ((composeRepresentatives ξ (fun j ↦ intervalRaise (lam j)) R l).toFun z) = z
    rw [he]
    apply hR i z hzi
    rw [hface]
    exact unitInterval.le_one _

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The supported stage lifts and finite words are actually produced. A second
common neighbourhood ensures every applicable word is defined, so its whole
endpoint-fibre fixed-point property passes through genuine pasting. -/
theorem exists_fixedFace_intervalLift_of_local_trivializations
    [T2Space A] [ParacompactSpace A]
    (ξ : Microbundle E (A × unitInterval) T)
    (V : ι → Opens A) (hcover : ⋃ i, (V i : Set A) = univ)
    (ht : ∀ i, (pullback ξ (intervalNeighbourhoodInclusion (V i))).IsTrivial) :
    ∃ F : BundleMapRepresentative ξ ξ (intervalRetraction A),
      ∀ z ∈ F.source, (ξ.projection z).2 = 1 → F.toFun z = z := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  obtain ⟨lam, _P, _hPc, _hPf, _hPcover, _hPV, _hPone, hKfin, hKV, hnear⟩ :=
    MicrobundleHomotopy.exists_subordinate_max_functions
      (fun i ↦ (V i : Set A)) (fun i ↦ (V i).isOpen) hcover
  let K : ι → Set A := fun i ↦ tsupport (fun a ↦ (lam i a : ℝ))
  have hstage (i : ι) : ∃ R : BundleMapRepresentative ξ ξ (intervalRaise (lam i)),
      ∀ z ∈ R.source, lam i (ξ.projection z).1 ≤ (ξ.projection z).2 → R.toFun z = z :=
    exists_intervalRaise_lift ξ (lam i) (V i) (hKV i) (ht i)
  choose R hR using hstage
  obtain ⟨C, F, hCc, hCf, hCcover, hcontrol⟩ :=
    MicrobundleHomotopy.exists_locallyFinite_control_cover K hKfin
  let active : ι → A → Bool := fun i a ↦ decide (a ∈ K i)
  have hfix : ∀ i z, z ∈ (R i).source → active i (ξ.projection z).1 = false →
      (R i).toFun z = z := by
    intro i z hz hinactive
    have hout : (ξ.projection z).1 ∉ K i := of_decide_eq_false hinactive
    have hzero : lam i (ξ.projection z).1 = 0 :=
      Subtype.ext (image_eq_zero_of_notMem_tsupport (f := fun a ↦ (lam i a : ℝ)) hout)
    apply hR i z hz
    rw [hzero]
    exact unitInterval.nonneg _
  let D : A → Set (A × unitInterval) := fun j ↦ Prod.fst ⁻¹' C j
  have hDc : ∀ j, IsClosed (D j) := fun j ↦ (hCc j).preimage continuous_fst
  have hDf : LocallyFinite D := hCf.preimage_continuous continuous_fst
  have hDcover : ⋃ j, D j = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro p
    exact iUnion_eq_univ_iff.mp hCcover p.1
  have hbase : ∀ j p, p ∈ D j →
      composeBase (fun i ↦ intervalRaise (lam i)) ((F j).sort (· ≤ ·)) p =
        intervalRetraction A p := by
    intro j p hp
    obtain ⟨i, hi⟩ := hnear p.1
    have hone : lam i p.1 = 1 := mem_of_mem_nhds (x := p.1) hi
    have hKi : p.1 ∈ K i := by
      apply subset_closure
      change (lam i p.1 : ℝ) ≠ 0
      rw [hone]
      exact one_ne_zero
    exact compose_raise_one lam ((F j).sort (· ≤ ·)) p.1 p.2 i
      ((Finset.mem_sort (· ≤ ·)).mpr (hcontrol j i ⟨p.1, hKi, hp⟩)) hone
  obtain ⟨G, hG⟩ := exists_pasting_of_filtered_words ξ
    (fun i ↦ intervalRaise (lam i)) R Prod.fst (fun _ _ ↦ rfl) active hfix
    D hDc hDf hDcover (fun j ↦ (F j).sort (· ≤ ·)) (intervalRetraction A) hbase
    (fun j k p hj hk ↦ MicrobundleHomotopy.control_cover_active_words_eq
      K C F hcontrol hj hk)
  let W := fun j ↦ composeRepresentatives ξ (fun i ↦ intervalRaise (lam i)) R
    ((F j).sort (· ≤ ·))
  obtain ⟨U, hU, hsU, hUW, _⟩ :=
    MicrobundleHomotopy.exists_common_section_neighborhood
      ξ.projection ξ.sectionMap ξ.projection.continuous ξ.projection_section
      D hDc hDf (fun j ↦ (W j).source) (fun j ↦ (W j).open_source)
      (fun j b _ ↦ (W j).section_mem_source b)
      (fun _ _ ↦ univ) (fun _ _ ↦ isOpen_univ) (fun _ _ _ _ _ ↦ mem_univ _)
  refine ⟨G.restrict (G.source ∩ U) (G.open_source.inter hU) inter_subset_left
    (fun b ↦ ⟨G.section_mem_source b, hsU b⟩), ?_⟩
  intro z hz hface
  obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp hDcover (ξ.projection z)
  exact (hG j z hz.1 hj).trans
    (compose_fixed_face ξ lam R hR ((F j).sort (· ≤ ·)) z (hUW j z hz.2 hj) hface)

/-- A genuine whole-interval retraction lift, fixing every source point over
time `1`, not merely the zero section. All local trivializations are produced. -/
theorem exists_fixedFace_intervalRetractionLift [T2Space A] [ParacompactSpace A]
    (ξ : Microbundle E (A × unitInterval) T) :
    ∃ F : BundleMapRepresentative ξ ξ (intervalRetraction A),
      ∀ z ∈ F.source, (ξ.projection z).2 = 1 → F.toFun z = z := by
  classical
  choose V hb ht using exists_local_interval_trivialization ξ
  exact exists_fixedFace_intervalLift_of_local_trivializations ξ V
    (iUnion_eq_univ_iff.mpr fun a ↦ ⟨a, hb a⟩) ht

end PunctureSmoothing.Microbundle
