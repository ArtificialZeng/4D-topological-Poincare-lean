import Poincare4D.Freedman.Smoothing.Microbundle.RegularPathLocalChart
import Poincare4D.Freedman.Smoothing.Microbundle.FixedFaceIntervalLift

/-! Regular lifting for the literal pullback of an original microbundle.
Closed sets of constant base paths retain the original physical total-space
point through supported stages, finite words, and actual locally finite pasting. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle

open Set Topology TopologicalSpace
open scoped ContinuousMap

variable {E A B T ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace T]

private def regularConstantTrivialization (V : Opens A) :
    GermEquiv (pullback (trivial E V)
      (ContinuousMap.fst : C(V × unitInterval, V)))
      (trivial E (V × unitInterval)) where
  chart := (pullbackTrivialHomeomorph (E := E)
    (ContinuousMap.fst : C(V × unitInterval, V))).toOpenPartialHomeomorph
  section_mem_source _ := mem_univ _
  map_section _ := rfl
  projection_eq _ _ := rfl

private theorem exists_regular_local_family (ζ : Microbundle E B T)
    (H : C(A × unitInterval, B)) (Z : Set A) (hZ : IsClosed Z)
    (hconstant : ∀ a ∈ Z, ∀ t : unitInterval, H (a, t) = H (a, 0)) (a : A) :
    ∃ (V : Opens A), a ∈ V ∧
      ∃ e : GermEquiv (pullback (trivial E V)
        (ContinuousMap.fst : C(V × unitInterval, V)))
        (pullback (pullback ζ H) (intervalNeighbourhoodInclusion V)),
      ∀ (lam : C(V, unitInterval))
        (z : PullbackTotal (pullback ζ H) (intervalNeighbourhoodInclusion V)),
        z ∈ (e.intervalRaiseLift lam).source → (z.val.1.1 : A) ∈ Z →
        ((e.intervalRaiseLift lam).toFun z).val.2.val.2 = z.val.2.val.2 := by
  classical
  by_cases ha : a ∈ Z
  · obtain ⟨V, haV, e, he⟩ := exists_local_regular_constantFamily_raise ζ H a (hconstant a ha)
    refine ⟨V, haV, e, ?_⟩
    intro lam z hz hzZ
    exact he lam z hz ((hconstant _ hzZ _).trans (hconstant _ hzZ _).symm)
  · obtain ⟨V₀, haV₀, ht⟩ := exists_local_interval_trivialization (pullback ζ H) a
    let V : Opens A := ⟨(V₀ : Set A) ∩ Zᶜ, V₀.isOpen.inter hZ.isOpen_compl⟩
    let j : C(V × unitInterval, V₀ × unitInterval) :=
      ⟨fun p ↦ (⟨p.1, p.1.property.1⟩, p.2),
        ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd⟩
    have hincl : (intervalNeighbourhoodInclusion V₀).comp j =
        intervalNeighbourhoodInclusion V := ContinuousMap.ext (fun _ ↦ rfl)
    have hc := pullbackCompositionGermEquiv (pullback ζ H) (intervalNeighbourhoodInclusion V₀) j
    rw [hincl] at hc
    have htV : (pullback (pullback ζ H) (intervalNeighbourhoodInclusion V)).IsTrivial :=
      IsTrivial.of_germEquiv hc.symm (ht.pullback j)
    obtain ⟨g⟩ := htV
    refine ⟨V, ⟨haV₀, ha⟩, (regularConstantTrivialization V).trans g.symm, ?_⟩
    intro lam z _ hzZ
    exact False.elim (z.val.1.1.property.2 hzZ)

private theorem regular_compose_raise_one (lam : ι → C(A, unitInterval))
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
private theorem regular_compose_fixed_face (η : Microbundle E (A × unitInterval) T)
    (lam : ι → C(A, unitInterval))
    (R : ∀ i, BundleMapRepresentative η η (intervalRaise (lam i)))
    (hR : ∀ i z, z ∈ (R i).source →
      lam i (η.projection z).1 ≤ (η.projection z).2 → (R i).toFun z = z)
    (l : List ι) (z : T)
    (hz : z ∈ (composeRepresentatives η (fun i ↦ intervalRaise (lam i)) R l).source)
    (hface : (η.projection z).2 = 1) :
    (composeRepresentatives η (fun i ↦ intervalRaise (lam i)) R l).toFun z = z := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change z ∈ (composeRepresentatives η (fun j ↦ intervalRaise (lam j)) R l).source ∩
      (composeRepresentatives η (fun j ↦ intervalRaise (lam j)) R l).toFun ⁻¹'
        (R i).source at hz
    have he := ih hz.1
    change (R i).toFun
      ((composeRepresentatives η (fun j ↦ intervalRaise (lam j)) R l).toFun z) = z
    rw [he]
    apply hR i z (he ▸ hz.2)
    rw [hface]
    exact unitInterval.le_one _

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem regular_compose_physical (ζ : Microbundle E B T)
    (H : C(A × unitInterval, B)) (Z : Set A)
    (lam : ι → C(A, unitInterval))
    (R : ∀ i, BundleMapRepresentative (pullback ζ H) (pullback ζ H) (intervalRaise (lam i)))
    (hR : ∀ i z, z ∈ (R i).source → z.val.1.1 ∈ Z → ((R i).toFun z).val.2 = z.val.2)
    (l : List ι) (z : PullbackTotal ζ H)
    (hz : z ∈ (composeRepresentatives (pullback ζ H)
      (fun i ↦ intervalRaise (lam i)) R l).source) (hZ : z.val.1.1 ∈ Z) :
    ((composeRepresentatives (pullback ζ H)
      (fun i ↦ intervalRaise (lam i)) R l).toFun z).val.2 = z.val.2 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change z ∈ (composeRepresentatives (pullback ζ H)
      (fun j ↦ intervalRaise (lam j)) R l).source ∩
      (composeRepresentatives (pullback ζ H)
        (fun j ↦ intervalRaise (lam j)) R l).toFun ⁻¹' (R i).source at hz
    let w := (composeRepresentatives (pullback ζ H)
      (fun j ↦ intervalRaise (lam j)) R l).toFun z
    have hwp := (composeRepresentatives (pullback ζ H)
      (fun j ↦ intervalRaise (lam j)) R l).projection_eq z hz.1
    have hwbase : w.val.1.1 = z.val.1.1 :=
      (congrArg Prod.fst hwp).trans
        (composeBase_preserves _ Prod.fst (fun _ _ ↦ rfl) l z.val.1)
    exact (hR i w hz.2 (hwbase.symm ▸ hZ)).trans (ih hz.1)

/-- The literal pullback family has a genuine retraction lift, fixing its
whole endpoint fibre on the true source. On every closed set of constant base
paths, the original `ζ` physical total-space point is also retained. -/
theorem exists_regular_fixedFace_intervalLift [T2Space A] [ParacompactSpace A]
    (ζ : Microbundle E B T) (H : C(A × unitInterval, B))
    (Z : Set A) (hZ : IsClosed Z)
    (hconstant : ∀ a ∈ Z, ∀ t : unitInterval, H (a, t) = H (a, 0)) :
    ∃ R : BundleMapRepresentative (pullback ζ H) (pullback ζ H) (intervalRetraction A),
      (∀ z ∈ R.source, z.val.1.2 = 1 → R.toFun z = z) ∧
      ∀ z ∈ R.source, z.val.1.1 ∈ Z → (R.toFun z).val.2 = z.val.2 := by
  classical
  let η := pullback ζ H
  choose V hb e he using exists_regular_local_family ζ H Z hZ hconstant
  let : LinearOrder A := linearOrderOfSTO WellOrderingRel
  obtain ⟨lam, _P, _hPc, _hPf, _hPcover, _hPV, _hPone, hKfin, hKV, hnear⟩ :=
    MicrobundleHomotopy.exists_subordinate_max_functions
      (fun i ↦ (V i : Set A)) (fun i ↦ (V i).isOpen)
      (iUnion_eq_univ_iff.mpr fun a ↦ ⟨a, hb a⟩)
  let K : A → Set A := fun i ↦ tsupport (fun a ↦ (lam i a : ℝ))
  have hstage (i : A) : ∃ R : BundleMapRepresentative η η (intervalRaise (lam i)),
      (∀ z ∈ R.source, lam i (η.projection z).1 ≤ (η.projection z).2 → R.toFun z = z) ∧
      ∀ z ∈ R.source, z.val.1.1 ∈ Z → (R.toFun z).val.2 = z.val.2 := by
    obtain ⟨R, hfix, hval⟩ := exists_supported_constantFamily_raise η (lam i) (V i)
      (hKV i) (trivial E (V i)) (e i)
    refine ⟨R, hfix, ?_⟩
    intro z hz hzZ
    by_cases hzK : z.val.1.1 ∈ K i
    · obtain ⟨hlocal, heq⟩ := hval z hz hzK
      exact (congrArg (fun y : PullbackTotal ζ H ↦ y.val.2) heq).trans
        (he i _ _ hlocal hzZ)
    · have hzero : lam i z.val.1.1 = 0 :=
        Subtype.ext (image_eq_zero_of_notMem_tsupport
          (f := fun a ↦ (lam i a : ℝ)) hzK)
      have hid := hfix z hz (by
        change lam i z.val.1.1 ≤ z.val.1.2
        rw [hzero]
        exact unitInterval.nonneg _)
      exact congrArg (fun y : PullbackTotal ζ H ↦ y.val.2) hid
  choose R hR using hstage
  obtain ⟨C, F, hCc, hCf, hCcover, hcontrol⟩ :=
    MicrobundleHomotopy.exists_locallyFinite_control_cover K hKfin
  let active : A → A → Bool := fun i a ↦ decide (a ∈ K i)
  have hfix : ∀ i z, z ∈ (R i).source → active i (η.projection z).1 = false →
      (R i).toFun z = z := by
    intro i z hz hinactive
    have hout : (η.projection z).1 ∉ K i := of_decide_eq_false hinactive
    have hzero : lam i (η.projection z).1 = 0 :=
      Subtype.ext (image_eq_zero_of_notMem_tsupport (f := fun a ↦ (lam i a : ℝ)) hout)
    apply (hR i).1 z hz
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
    exact regular_compose_raise_one lam ((F j).sort (· ≤ ·)) p.1 p.2 i
      ((Finset.mem_sort (· ≤ ·)).mpr (hcontrol j i ⟨p.1, hKi, hp⟩)) hone
  obtain ⟨G, hG⟩ := exists_pasting_of_filtered_words η
    (fun i ↦ intervalRaise (lam i)) R Prod.fst (fun _ _ ↦ rfl) active hfix
    D hDc hDf hDcover (fun j ↦ (F j).sort (· ≤ ·)) (intervalRetraction A) hbase
    (fun j k p hj hk ↦ MicrobundleHomotopy.control_cover_active_words_eq
      K C F hcontrol hj hk)
  let words := fun j ↦ composeRepresentatives η (fun i ↦ intervalRaise (lam i)) R
    ((F j).sort (· ≤ ·))
  obtain ⟨O, hO, hsO, hOW, _⟩ :=
    MicrobundleHomotopy.exists_common_section_neighborhood
      η.projection η.sectionMap η.projection.continuous η.projection_section
      D hDc hDf (fun j ↦ (words j).source) (fun j ↦ (words j).open_source)
      (fun j b _ ↦ (words j).section_mem_source b)
      (fun _ _ ↦ univ) (fun _ _ ↦ isOpen_univ) (fun _ _ _ _ _ ↦ mem_univ _)
  let Rfinal := G.restrict (G.source ∩ O) (G.open_source.inter hO) inter_subset_left
    (fun b ↦ ⟨G.section_mem_source b, hsO b⟩)
  refine ⟨Rfinal, ?_, ?_⟩
  · intro z hz ht
    obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp hDcover (η.projection z)
    exact (hG j z hz.1 hj).trans
      (regular_compose_fixed_face η lam R (fun i ↦ (hR i).1)
        ((F j).sort (· ≤ ·)) z (hOW j z hz.2 hj) ht)
  · intro z hz hzZ
    obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp hDcover (η.projection z)
    exact (congrArg (fun y : PullbackTotal ζ H ↦ y.val.2) (hG j z hz.1 hj)).trans
      (regular_compose_physical ζ H Z lam R (fun i ↦ (hR i).2)
        ((F j).sort (· ≤ ·)) z (hOW j z hz.2 hj) hzZ)

end PunctureSmoothing.Microbundle
