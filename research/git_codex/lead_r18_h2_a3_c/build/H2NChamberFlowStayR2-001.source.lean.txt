import H2NChamberFlowHelpersR2

/-! Chamber vertical flow side/end stay lemmas on pushed raw chambers
`yChamber` and `qChamber` for every index `i : ℕ` (including `0`). -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K ProperMorseHandleCharts B2S
open DifferentialGeometry.Topology NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem ray_stay {Kinv Sinv : Set (W U)} (hKc : IsClosed Kinv) (hS_int : Sinv ⊆ interior Kinv)
    (γ : ℝ → W U) (hγ : Continuous γ) (L : ℝ) (hL : 0 ≤ L) (h0 : γ 0 ∈ Sinv)
    (hstep : ∀ T ∈ Icc 0 L, (∀ s ∈ Icc 0 T, γ s ∈ Kinv) → γ T ∈ Sinv) :
    ∀ t ∈ Icc 0 L, γ t ∈ Kinv := by
  classical
  let E := {T : ℝ | T ∈ Icc 0 L ∧ ∀ s ∈ Icc 0 T, γ s ∈ Kinv}
  have h0E : (0 : ℝ) ∈ E := ⟨⟨le_rfl,hL⟩,fun s hs => by
    have : s = 0 := le_antisymm hs.2 hs.1; subst this; exact interior_subset (hS_int h0)⟩
  have hbdd : BddAbove E := ⟨L,fun _ h => h.1.2⟩
  let T0 := sSup E
  have hT0_mem : T0 ∈ Icc 0 L := ⟨le_csSup hbdd h0E,csSup_le ⟨0,h0E⟩ fun _ h => h.1.2⟩
  have hstay_T0 : ∀ s ∈ Icc 0 T0, γ s ∈ Kinv := fun s hs => by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · rcases eq_or_lt_of_le hT0_mem.1 with h0' | hpos
      · rw [← h0']; exact interior_subset (hS_int h0)
      · refine closed_mem_right_of_Ico hKc hγ hpos fun u hu => ?_
        obtain ⟨T',hT'E,huT'⟩ := exists_lt_of_lt_csSup ⟨0,h0E⟩ hu.2; exact hT'E.2 u ⟨hu.1,huT'.le⟩
    · obtain ⟨T',hT'E,hsT'⟩ := exists_lt_of_lt_csSup ⟨0,h0E⟩ hlt; exact hT'E.2 s ⟨hs.1,hsT'.le⟩
  have hT0_eq : T0 = L := by
    refine le_antisymm hT0_mem.2 ?_; by_contra hlt; push Not at hlt
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hγ) T0 (hS_int (hstep T0 hT0_mem hstay_T0))
    let T1 := min L (T0 + r / 2)
    have hT1E : T1 ∈ E := ⟨⟨le_min hL (by linarith [hT0_mem.1,hr]),min_le_left _ _⟩,fun s hs =>
      if hle : s ≤ T0 then hstay_T0 s ⟨hs.1,hle⟩ else interior_subset (hball (by
        change |s - T0| < r; rw [abs_of_nonneg (by linarith)]; linarith [hs.2,min_le_right L (T0 + r / 2)]))⟩
    linarith [le_csSup hbdd hT1E,lt_min hlt (show T0 < T0 + r / 2 by linarith)]
  rw [← hT0_eq]; exact hstay_T0

theorem chamber_side_flow_stays (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) (C : ChamberFlowData O i S hnU)
    (hcrossU : sameMark O i (S.lowerEnd,S.upperCut) = false)
    (hcrossL : ∀ _ : 0 < cutIndex O i S.lowerCut, sameMark O i (!S.lowerEnd,S.lowerCut) = false)
    (hrawU : ∀ y ∈ chosenClearance O i (S.lowerEnd,S.upperCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i S.lowerEnd y ∧ (chosenBox O i (S.lowerEnd,S.upperCut) hnU).depths.cut y ≤ 0)
    (hrawL : ∀ hnL : 0 < cutIndex O i S.lowerCut, ∀ y ∈ chosenClearance O i (!S.lowerEnd,S.lowerCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i (!S.lowerEnd) y ∧ 0 ≤ (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut y) :
    let S1 := (rawMotionAt O i).finish '' S.lowBand.mark.side
    let S2 := (rawMotionAt O i).finish '' S.highBand.mark.side
    (∀ x ∈ S1, ∀ t ∈ Icc (C.germ.height x - 1) (C.germ.height x),
      C.flow.flow (t,x) ∈ S1 ∧ C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t) ∧
    (∀ x ∈ S2, ∀ t ∈ Icc (C.germ.height x - 1) (C.germ.height x),
      C.flow.flow (t,x) ∈ S2 ∧ C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t) := by
  classical
  dsimp only
  let M := markImage (rawMotionAt O i) S.rawMarking
  let S1 := (rawMotionAt O i).finish '' S.lowBand.mark.side
  let S2 := (rawMotionAt O i).finish '' S.highBand.mark.side
  have hdec := chamber_side_in_boxes O i S hnU hcrossU hcrossL
  have hlow_f := chamber_lowBand_faces O i S hnU hcrossU hrawU
  let j1 := (S.lowerEnd,S.upperCut); let B1 := chosenBox O i j1 hnU
  have hS1_eq_box (y : W U) (hy : y ∈ B1.localBox.region) : y ∈ S1 ↔ y ∈ M.side := by
    rw [hdec.2.2.2]; refine (or_iff_left ?_).symm; intro hy2
    by_cases hnL : 0 < cutIndex O i S.lowerCut
    · exact disjoint_left.1 ((chosenClearance_pairwise O i (show j1 ≠ (!S.lowerEnd,S.lowerCut) by
        intro h; exact S.cut_ne (congrArg Prod.snd h).symm)).mono (fun _ h => B1.source_within h)
        (fun _ h => (chosenBox O i _ hnL).source_within h)) hy (hdec.2.1 hnL hy2)
    · rw [hdec.2.2.1 hnL] at hy2; exact hy2
  have hS1_sum_d : ∀ y ∈ C.K_low, mvfderiv nativeModel (fun w => ridgeDepth O i j1.1 w - B1.depths.cut w) y (C.V_nat y) = 0 := fun y hy => by
    rw [C.V_on_Klow y hy]
    have hSp : bevelHeightSum true (B1.depths.cut y,ridgeDepth O i j1.1 y) ≠ 0 := fun h0 => by
      have hr := C.hV_unit y (C.K_low_in_bdry hy)
      rw [C.V_on_Klow y hy,bevelVertField_eq_zero_of_sum_zero B1 true h0,map_zero] at hr; norm_num at hr
    exact (bevelVertField_derivs B1 true (actualRidgeBox_region_sub B1 (C.K_low_in_box hy)) hSp).1
  have hS1_step (x : W U) (hx : x ∈ S1) {a b : ℝ} (h0in : (0 : ℝ) ∈ Icc a b)
      (hsub : Icc a b ⊆ Icc (C.germ.height x - 1) (C.germ.height x))
      (hstay : ∀ s ∈ Icc a b, C.flow.flow (s,x) ∈ C.K_low) :
      ∀ t ∈ Icc a b, C.flow.flow (t,x) ∈ S1 ∧ C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by
    have hsum_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ (fun w => ridgeDepth O i j1.1 w - B1.depths.cut w) :=
      (ridgeDepth_smooth O i j1.1).sub B1.depths.smooth
    have hsum_x := ((hlow_f x (hdec.1 hx)).2.1.1 (hdec.2.2.2 ▸ Or.inl hx)).2
    intro t ht
    have hsum_t := nativeFlow_deriv_const C.flow hsum_sm hS1_sum_d h0in hstay t ht
    have hh_t := nativeFlow_deriv_const C.flow C.germ.smooth (fun y hy => C.hV_unit y (C.K_low_in_bdry hy)) h0in hstay t ht
    have hsum_eq : ridgeDepth O i j1.1 (C.flow.flow (t,x)) - B1.depths.cut (C.flow.flow (t,x)) = B1.radius := by linarith
    have hh_eq' : C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by linarith
    have hbox_t : C.flow.flow (t,x) ∈ B1.localBox.region := C.K_low_in_box (hstay t ht)
    have hh_bv : C.germ.height (C.flow.flow (t,x)) = ridgeDepth O i j1.1 (C.flow.flow (t,x)) / B1.radius := by
      rw [C.h_on_Klow _ (hstay t ht)]; dsimp only [bevelHeight,bevelHeightSum]
      exact congrArg (ridgeDepth O i j1.1 (C.flow.flow (t,x)) / ·) hsum_eq
    have hht_rng : C.germ.height (C.flow.flow (t,x)) ∈ Icc (0:ℝ) 1 := ⟨by linarith [(hsub ht).2],by linarith [(hsub ht).1]⟩
    have hg_nn : 0 ≤ ridgeDepth O i j1.1 (C.flow.flow (t,x)) := by
      have := mul_nonneg hht_rng.1 B1.radius_pos.le; rw [hh_bv,div_mul_cancel₀ _ B1.radius_pos.ne'] at this; exact this
    have hf_np : B1.depths.cut (C.flow.flow (t,x)) ≤ 0 := by
      have := mul_le_mul_of_nonneg_right hht_rng.2 B1.radius_pos.le; rw [hh_bv,div_mul_cancel₀ _ B1.radius_pos.ne',one_mul] at this; linarith
    exact ⟨(hS1_eq_box _ hbox_t).2 ((hlow_f _ hbox_t).2.1.2 ⟨(hlow_f _ hbox_t).1.2 ⟨hg_nn,hf_np,hsum_eq.ge⟩,hsum_eq⟩),hh_eq'⟩
  constructor
  · intro x hx
    obtain ⟨hhr0,hhr1⟩ := C.germ.height_range x (M.side_in (hdec.2.2.2 ▸ Or.inl hx))
    have hcont : Continuous (fun t => C.flow.flow (t,x)) := (nativeFlow_curve_smooth C.flow x).continuous
    have hfwd := ray_stay C.K_low_compact.isClosed C.low_side_in_K (fun t => C.flow.flow (t,x)) hcont (C.germ.height x) hhr0
      (by rwa [C.flow.zero]) fun T hT hst =>
        (hS1_step x hx ⟨le_rfl,hT.1⟩ (fun s hs => ⟨by linarith [hhr1,hs.1],hs.2.trans hT.2⟩) hst T ⟨hT.1,le_rfl⟩).1
    have hbwd := ray_stay C.K_low_compact.isClosed C.low_side_in_K (fun t => C.flow.flow (-t,x)) (hcont.comp continuous_neg)
      (1 - C.germ.height x) (by linarith) (by simpa [C.flow.zero] using hx) fun T hT hst =>
        (hS1_step x hx ⟨by linarith [hT.1],le_rfl⟩ (fun s hs => ⟨by linarith [hs.1,hT.2],hs.2.trans hhr0⟩)
          (fun s hs => by simpa using hst (-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩) (-T) ⟨le_rfl,by linarith [hT.1]⟩).1
    exact hS1_step x hx ⟨by linarith,hhr0⟩ Subset.rfl fun s hs =>
      if h0 : 0 ≤ s then hfwd s ⟨h0,hs.2⟩ else by simpa using hbwd (-s) ⟨by linarith,by linarith [hs.1]⟩
  · intro x hx
    by_cases hnL : 0 < cutIndex O i S.lowerCut
    · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
      have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
      obtain ⟨hS2_int,hK2_box,hK2_h,hK2_V⟩ := C.K_high_pos hnL
      have hS2_eq_box (y : W U) (hy : y ∈ B2.localBox.region) : y ∈ S2 ↔ y ∈ M.side := by
        rw [hdec.2.2.2]; refine (or_iff_right ?_).symm; intro hy1
        exact disjoint_left.1 ((chosenClearance_pairwise O i (show j1 ≠ (!S.lowerEnd,S.lowerCut) by
          intro h; exact S.cut_ne (congrArg Prod.snd h).symm)).mono (fun _ h => B1.source_within h)
          (fun _ h => B2.source_within h)) (hdec.1 hy1) hy
      have hS2_sum_d : ∀ y ∈ C.K_high, mvfderiv nativeModel (fun w => ridgeDepth O i (!S.lowerEnd) w + B2.depths.cut w) y (C.V_nat y) = 0 := fun y hy => by
        rw [hK2_V y hy]
        have hSp : bevelHeightSum false (B2.depths.cut y,ridgeDepth O i (!S.lowerEnd) y) ≠ 0 := fun h0 => by
          have hr := C.hV_unit y (C.K_high_in_bdry hy)
          rw [hK2_V y hy,bevelVertField_eq_zero_of_sum_zero B2 false h0,map_zero] at hr; norm_num at hr
        exact (bevelVertField_derivs B2 false (actualRidgeBox_region_sub B2 (hK2_box hy)) hSp).1
      have hS2_step {a b : ℝ} (h0in : (0 : ℝ) ∈ Icc a b)
          (hsub : Icc a b ⊆ Icc (C.germ.height x - 1) (C.germ.height x))
          (hstay : ∀ s ∈ Icc a b, C.flow.flow (s,x) ∈ C.K_high) :
          ∀ t ∈ Icc a b, C.flow.flow (t,x) ∈ S2 ∧ C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by
        have hsum_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ (fun w => ridgeDepth O i (!S.lowerEnd) w + B2.depths.cut w) :=
          (ridgeDepth_smooth O i (!S.lowerEnd)).add B2.depths.smooth
        have hsum_x := ((hhf x (hdec.2.1 hnL hx)).2.1.1 (hdec.2.2.2 ▸ Or.inr hx)).2
        intro t ht
        have hsum_t := nativeFlow_deriv_const C.flow hsum_sm hS2_sum_d h0in hstay t ht
        have hh_t := nativeFlow_deriv_const C.flow C.germ.smooth (fun y hy => C.hV_unit y (C.K_high_in_bdry hy)) h0in hstay t ht
        have hsum_eq : ridgeDepth O i (!S.lowerEnd) (C.flow.flow (t,x)) + B2.depths.cut (C.flow.flow (t,x)) = B2.radius := by linarith
        have hh_eq' : C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by linarith
        have hbox_t : C.flow.flow (t,x) ∈ B2.localBox.region := hK2_box (hstay t ht)
        have hh_bv : C.germ.height (C.flow.flow (t,x)) = B2.depths.cut (C.flow.flow (t,x)) / B2.radius := by
          rw [hK2_h _ (hstay t ht)]; simp only [bevelHeight,Bool.false_eq_true,ite_false]
          exact congrArg (B2.depths.cut (C.flow.flow (t,x)) / ·) hsum_eq
        have hht_rng : C.germ.height (C.flow.flow (t,x)) ∈ Icc (0:ℝ) 1 := ⟨by linarith [(hsub ht).2],by linarith [(hsub ht).1]⟩
        have hf_nn : 0 ≤ B2.depths.cut (C.flow.flow (t,x)) := by
          have := mul_nonneg hht_rng.1 B2.radius_pos.le; rw [hh_bv,div_mul_cancel₀ _ B2.radius_pos.ne'] at this; exact this
        have hg_nn : 0 ≤ ridgeDepth O i (!S.lowerEnd) (C.flow.flow (t,x)) := by
          have := mul_le_mul_of_nonneg_right hht_rng.2 B2.radius_pos.le; rw [hh_bv,div_mul_cancel₀ _ B2.radius_pos.ne',one_mul] at this; linarith
        exact ⟨(hS2_eq_box _ hbox_t).2 ((hhf _ hbox_t).2.1.2 ⟨(hhf _ hbox_t).1.2 ⟨hg_nn,hf_nn,hsum_eq.ge⟩,hsum_eq⟩),hh_eq'⟩
      obtain ⟨hhr0,hhr1⟩ := C.germ.height_range x (M.side_in (hdec.2.2.2 ▸ Or.inr hx))
      have hcont : Continuous (fun t => C.flow.flow (t,x)) := (nativeFlow_curve_smooth C.flow x).continuous
      have hfwd := ray_stay C.K_high_compact.isClosed hS2_int (fun t => C.flow.flow (t,x)) hcont (C.germ.height x) hhr0
        (by rwa [C.flow.zero]) fun T hT hst =>
          (hS2_step ⟨le_rfl,hT.1⟩ (fun s hs => ⟨by linarith [hhr1,hs.1],hs.2.trans hT.2⟩) hst T ⟨hT.1,le_rfl⟩).1
      have hbwd := ray_stay C.K_high_compact.isClosed hS2_int (fun t => C.flow.flow (-t,x)) (hcont.comp continuous_neg)
        (1 - C.germ.height x) (by linarith) (by simpa [C.flow.zero] using hx) fun T hT hst =>
          (hS2_step ⟨by linarith [hT.1],le_rfl⟩ (fun s hs => ⟨by linarith [hs.1,hT.2],hs.2.trans hhr0⟩)
            (fun s hs => by simpa using hst (-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩) (-T) ⟨le_rfl,by linarith [hT.1]⟩).1
      exact hS2_step ⟨by linarith,hhr0⟩ Subset.rfl fun s hs =>
        if h0 : 0 ≤ s then hfwd s ⟨h0,hs.2⟩ else by simpa using hbwd (-s) ⟨by linarith,by linarith [hs.1]⟩
    · rw [hdec.2.2.1 hnL] at hx; exact hx.elim

theorem chamber_flow_down_stays (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) (C : ChamberFlowData O i S hnU)
    (hfr : frontier (markImage (rawMotionAt O i) S.rawMarking).carrier ⊆
      (markImage (rawMotionAt O i) S.rawMarking).boundary)
    (hside : ∀ y ∈ (markImage (rawMotionAt O i) S.rawMarking).side,
      ∀ t ∈ Icc (C.germ.height y - 1) (C.germ.height y),
        C.flow.flow (t,y) ∈ (markImage (rawMotionAt O i) S.rawMarking).side)
    {x : W U} (hxM : x ∈ (markImage (rawMotionAt O i) S.rawMarking).carrier)
    (hxlt1 : C.germ.height x < 1) {T : ℝ} (hT0 : 0 ≤ T) (hTh : T ≤ C.germ.height x)
    (hstayK : ∀ s ∈ Icc 0 T, C.flow.flow (s,x) ∈ C.K_bdry) :
    ∀ t ∈ Icc 0 T, C.flow.flow (t,x) ∈ (markImage (rawMotionAt O i) S.rawMarking).carrier ∧
      C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by
  let M := markImage (rawMotionAt O i) S.rawMarking
  obtain ⟨hhr0,hhr1⟩ := C.germ.height_range x hxM
  have hht : ∀ s ∈ Icc 0 T, C.germ.height (C.flow.flow (s,x)) = C.germ.height x - s := fun s hs => by
    have := nativeFlow_deriv_const C.flow C.germ.smooth C.hV_unit ⟨le_rfl,hT0⟩ hstayK s hs; linarith
  intro t ht; refine ⟨?_,hht t ht⟩
  by_cases hxL : x ∈ M.lower
  · rw [le_antisymm (ht.2.trans (C.germ.height_low x hxL ▸ hTh)) ht.1,C.flow.zero]; exact hxM
  by_cases hxS : x ∈ M.side
  · exact M.side_in (hside x hxS t ⟨by linarith [hhr1,ht.1],ht.2.trans hTh⟩)
  · have hxInt : x ∈ interior M.carrier := by
      by_contra hni; have hb := hfr ⟨subset_closure hxM,hni⟩; rw [M.boundary_eq] at hb
      exact hb.elim (fun h => h.elim hxL hxS) fun hu => by have := C.germ.height_high x hu; linarith
    refine path_stays_in_closed M.compact.isClosed (nativeFlow_curve_smooth C.flow x).continuous
      ht.1 (by rwa [C.flow.zero]) (fun s hs hfs => ?_) t ⟨ht.1,le_rfl⟩
    have hb := hfr hfs; rw [M.boundary_eq] at hb; have hhs := hht s ⟨hs.1,hs.2.le.trans ht.2⟩
    rcases hb with (hl | hsi) | hu
    · have := C.germ.height_low _ hl; linarith [hs.2,ht.2,hTh,hhs]
    · have hback := hside _ hsi (-s) ⟨by linarith [hhs,hxlt1],by linarith [hhs,hhr0]⟩
      rw [← C.flow.add,neg_add_cancel,C.flow.zero] at hback; exact hxS hback
    · have := C.germ.height_high _ hu; linarith [hhs,hs.1,hxlt1]

theorem chamber_flow_up_stays (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) (C : ChamberFlowData O i S hnU)
    (hfr : frontier (markImage (rawMotionAt O i) S.rawMarking).carrier ⊆
      (markImage (rawMotionAt O i) S.rawMarking).boundary)
    (hside : ∀ y ∈ (markImage (rawMotionAt O i) S.rawMarking).side,
      ∀ t ∈ Icc (C.germ.height y - 1) (C.germ.height y),
        C.flow.flow (t,y) ∈ (markImage (rawMotionAt O i) S.rawMarking).side)
    {x : W U} (hxM : x ∈ (markImage (rawMotionAt O i) S.rawMarking).carrier)
    (hxgt0 : 0 < C.germ.height x) {T : ℝ} (hT0 : T ≤ 0) (hTh : C.germ.height x - 1 ≤ T)
    (hstayK : ∀ s ∈ Icc T 0, C.flow.flow (s,x) ∈ C.K_bdry) :
    ∀ t ∈ Icc T 0, C.flow.flow (t,x) ∈ (markImage (rawMotionAt O i) S.rawMarking).carrier ∧
      C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by
  let M := markImage (rawMotionAt O i) S.rawMarking
  obtain ⟨hhr0,hhr1⟩ := C.germ.height_range x hxM
  have hht : ∀ s ∈ Icc T 0, C.germ.height (C.flow.flow (s,x)) = C.germ.height x - s := fun s hs => by
    have := nativeFlow_deriv_const C.flow C.germ.smooth C.hV_unit ⟨hT0,le_rfl⟩ hstayK s hs; linarith
  intro t ht; refine ⟨?_,hht t ht⟩
  by_cases hxU : x ∈ M.upper
  · have h1 := C.germ.height_high x hxU
    rw [le_antisymm ht.2 (by linarith [ht.1,hTh,h1]),C.flow.zero]; exact hxM
  by_cases hxS : x ∈ M.side
  · exact M.side_in (hside x hxS t ⟨hTh.trans ht.1,by linarith [ht.2,hhr0]⟩)
  · have hxInt : x ∈ interior M.carrier := by
      by_contra hni; have hb := hfr ⟨subset_closure hxM,hni⟩; rw [M.boundary_eq] at hb
      exact hb.elim (fun h => h.elim (fun hl => by have := C.germ.height_low x hl; linarith) hxS) hxU
    have hcont_neg : Continuous (fun s : ℝ => C.flow.flow (-s,x)) :=
      (nativeFlow_curve_smooth C.flow x).continuous.comp continuous_neg
    have hst := path_stays_in_closed (γ := fun s => C.flow.flow (-s,x)) M.compact.isClosed hcont_neg
      (show (0 : ℝ) ≤ -t by linarith [ht.2]) (by simpa [C.flow.zero] using hxInt)
      (fun s hs hfs => ?_) (-t) ⟨by linarith [ht.2],le_rfl⟩
    · simpa only [neg_neg] using hst
    · have hb := hfr hfs; rw [M.boundary_eq] at hb
      have hhs := hht (-s) ⟨by linarith [hs.2,ht.1],by linarith [hs.1]⟩
      rcases hb with (hl | hsi) | hu
      · have := C.germ.height_low _ hl; linarith [hhs,hs.1,hxgt0]
      · have hback := hside _ hsi s ⟨by linarith [hhs,hhr1],by linarith [hhs,hxgt0]⟩
        rw [← C.flow.add,add_neg_cancel,C.flow.zero] at hback; exact hxS hback
      · have := C.germ.height_high _ hu; linarith [hhs,hs.2,ht.1,hTh]

end Poincare4D.H2N
