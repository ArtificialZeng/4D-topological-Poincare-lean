import H2NChamberGermR2

/-! T2 (layer 6): global continuity of complete flows, side-face flow invariance,
and `A3ProtectedBands` on `yChamber O i` and `qChamber O i` from `ChamberFlowData`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K ProperMorseHandleCharts B2S DifferentialGeometry.Topology NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

/-- Complete native flow with compact support is jointly continuous on all of `ℝ × W U`. -/
theorem nativeFlow_continuous {V : NativeField U} (F : NativeFlowFamily V)
    (hK : IsCompact (tsupport V)) : Continuous F.flow := by
  obtain ⟨δ,hδ,G,hG,hKG,hCG,_⟩ := F.uniformConfinement hK isOpen_univ (subset_univ _)
  have hstrip : ContinuousOn F.flow (Ioo (-δ) δ ×ˢ univ) := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    by_cases hx : x ∈ G
    · exact (hCG.continuousAt ((isOpen_Ioo.prod hG).mem_nhds ⟨ht,hx⟩ |>.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl))).continuousWithinAt
    · have hnt : x ∉ tsupport V := fun h => hx (hKG h)
      have hopen : IsOpen ((tsupport V)ᶜ) := isClosed_closure.isOpen_compl
      have h1 : ContinuousAt (fun p : ℝ × W U => p.2) (t,x) := continuous_snd.continuousAt
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [(isOpen_univ.prod hopen).mem_nhds ⟨trivial,hnt⟩] with p hp
      exact (F.fixed p.2 hp.2 p.1).symm
  have hslice_small : ∀ s ∈ Ioo (-δ) δ, Continuous (fun x => F.flow (s,x)) := fun s hs =>
    continuous_iff_continuousAt.2 fun x =>
      (hstrip.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs,trivial⟩)).comp
        (continuous_const.prodMk continuous_id).continuousAt
  have hslice : ∀ t : ℝ, Continuous (fun x => F.flow (t,x)) := fun t => by
    obtain ⟨n,hn⟩ := exists_nat_gt (|t| / δ)
    have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hs : t / (n + 1 : ℕ) ∈ Ioo (-δ) δ := by
      rw [mem_Ioo,← abs_lt,abs_div,abs_of_pos hn1,div_lt_iff₀ hn1]
      have h1 : |t| < n * δ := (div_lt_iff₀ hδ).1 hn
      push_cast; nlinarith [hδ]
    have hpow : ∀ k : ℕ, Continuous (fun x => F.flow ((k : ℝ) * (t / (n + 1 : ℕ)),x)) := by
      intro k; induction k with
      | zero => simpa [F.zero] using continuous_id
      | succ k ih =>
        have hstep : (fun x => F.flow (((k + 1 : ℕ) : ℝ) * (t / (n + 1 : ℕ)),x)) =
            (fun y => F.flow (t / (n + 1 : ℕ),y)) ∘ (fun x => F.flow ((k : ℝ) * (t / (n + 1 : ℕ)),x)) := by
          funext x; change F.flow _ = F.flow (t / (n + 1 : ℕ),F.flow ((k : ℝ) * (t / (n + 1 : ℕ)),x))
          rw [← F.add]; congr 1; push_cast; ring
        rw [hstep]; exact (hslice_small _ hs).comp ih
    simpa [mul_div_cancel₀ t hn1.ne'] using hpow (n + 1)
  rw [continuous_iff_continuousAt]; rintro ⟨t0,x0⟩
  have h0 : ContinuousAt F.flow (0,F.flow (t0,x0)) :=
    hstrip.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith,hδ⟩,trivial⟩)
  have hcomp : ContinuousAt (fun p : ℝ × W U => (p.1 - t0,F.flow (t0,p.2))) (t0,x0) :=
    ((continuous_fst.sub continuous_const).prodMk ((hslice t0).comp continuous_snd)).continuousAt
  have h0' : ContinuousAt F.flow (t0 - t0,F.flow (t0,x0)) := by simpa using h0
  exact (h0'.comp hcomp).congr (.of_forall fun p => by
    change F.flow (p.1 - t0,F.flow (t0,p.2)) = F.flow (p.1,p.2); rw [← F.add,sub_add_cancel])

/-- Connectedness helper: if a continuous path on `Icc a b` starts inside `interior S` at `a`
and never hits `frontier S` on `Ico a b`, then it stays in `S` on all of `Icc a b`. -/
theorem path_stays_in_closed {S : Set (W U)} (hS : IsClosed S) {γ : ℝ → W U} (hγ : Continuous γ)
    {a b : ℝ} (hab : a ≤ b) (hstart : γ a ∈ interior S) (hnofr : ∀ t ∈ Ico a b, γ t ∉ frontier S) :
    ∀ t ∈ Icc a b, γ t ∈ S := by
  have hopen_int : IsOpen (γ ⁻¹' interior S) := isOpen_interior.preimage hγ
  have hopen_ext : IsOpen (γ ⁻¹' Sᶜ) := hS.isOpen_compl.preimage hγ
  have hcov : Ico a b ⊆ γ ⁻¹' interior S ∪ γ ⁻¹' Sᶜ := fun t ht => by
    by_cases hi : γ t ∈ interior S
    · exact Or.inl hi
    · refine Or.inr fun hmem => hnofr t ht ⟨subset_closure hmem,hi⟩
  have hIco : ∀ t ∈ Ico a b, γ t ∈ interior S := fun t ht => by
    rcases isPreconnected_Ico.subset_or_subset hopen_int hopen_ext
      (disjoint_left.2 fun s h1 h2 => h2 (interior_subset h1)) hcov with h1 | h2
    · exact h1 ht
    · exfalso; have ha : a ∈ Ico a b := ⟨le_rfl,lt_of_le_of_lt ht.1 ht.2⟩
      exact h2 ha (interior_subset hstart)
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rcases eq_or_lt_of_le hab with rfl | hab'
    · exact interior_subset hstart
    · refine hS.mem_of_tendsto (hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsLT hab'] with s hs
      exact interior_subset (hIco s ⟨hs.1.le,hs.2⟩)
  · exact interior_subset (hIco t ⟨ht.1,hlt⟩)

/-- Invariance of `M.side` under `C.flow` on `[h x - 1, h x]`. -/
theorem chamber_side_flow_stays (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) (C : ChamberFlowData O i S hnU)
    (hcrossU : sameMark O i (S.lowerEnd,S.upperCut) = false)
    (hcrossL : ∀ _ : 0 < cutIndex O i S.lowerCut, sameMark O i (!S.lowerEnd,S.lowerCut) = false)
    (hrawU : ∀ y ∈ chosenClearance O i (S.lowerEnd,S.upperCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i S.lowerEnd y ∧ (chosenBox O i (S.lowerEnd,S.upperCut) hnU).depths.cut y ≤ 0)
    (hrawL : ∀ hnL : 0 < cutIndex O i S.lowerCut, ∀ y ∈ chosenClearance O i (!S.lowerEnd,S.lowerCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i (!S.lowerEnd) y ∧ 0 ≤ (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut y) :
    let M := markImage (rawMotionAt O i) S.rawMarking
    let S1 := (rawMotionAt O i).finish '' S.lowBand.mark.side
    let S2 := (rawMotionAt O i).finish '' S.highBand.mark.side
    (∀ x ∈ S1, ∀ t ∈ Icc (C.germ.height x - 1) (C.germ.height x), C.flow.flow (t,x) ∈ S1 ∧ C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t) ∧
    (∀ x ∈ S2, ∀ t ∈ Icc (C.germ.height x - 1) (C.germ.height x), C.flow.flow (t,x) ∈ S2 ∧ C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t) := by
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
  -- Generic sSup ray invariance helper
  have ray_stay {Kinv Sinv : Set (W U)} (hKc : IsClosed Kinv) (hS_int : Sinv ⊆ interior Kinv)
      (γ : ℝ → W U) (hγ : Continuous γ) {L : ℝ} (hL : 0 ≤ L) (h0 : γ 0 ∈ Sinv)
      (hstep : ∀ T ∈ Icc 0 L, (∀ s ∈ Icc 0 T, γ s ∈ Kinv) → γ T ∈ Sinv) :
      ∀ t ∈ Icc 0 L, γ t ∈ Kinv := by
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
        · refine hKc.mem_of_tendsto (hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
          filter_upwards [Ioo_mem_nhdsLT hpos] with u hu
          obtain ⟨T',hT'E,huT'⟩ := exists_lt_of_lt_csSup ⟨0,h0E⟩ hu.2
          exact hT'E.2 u ⟨hu.1.le,huT'.le⟩
      · obtain ⟨T',hT'E,hsT'⟩ := exists_lt_of_lt_csSup ⟨0,h0E⟩ hlt
        exact hT'E.2 s ⟨hs.1,hsT'.le⟩
    have hT0_eq : T0 = L := by
      refine le_antisymm hT0_mem.2 ?_
      by_contra hlt; push_neg at hlt
      have hT0_S : γ T0 ∈ interior Kinv := hS_int (hstep T0 hT0_mem hstay_T0)
      obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hγ) T0 hT0_S
      let T1 := min L (T0 + r / 2)
      have hT1E : T1 ∈ E := ⟨⟨by linarith [hT0_mem.1,hr],min_le_left _ _⟩,fun s hs => by
        by_cases hle : s ≤ T0
        · exact hstay_T0 s ⟨hs.1,hle⟩
        · exact interior_subset (hball (by
            change |s - T0| < r; rw [abs_of_nonneg (by linarith)]; linarith [hs.2,min_le_right L (T0 + r / 2)]))⟩
      have hle : T1 ≤ T0 := le_csSup hbdd hT1E
      have hgt : T0 < T1 := lt_min hlt (by linarith)
      linarith
    rw [← hT0_eq]; exact hstay_T0
  have hS1_sum_d : ∀ y ∈ C.K_low, mvfderiv nativeModel (fun w => ridgeDepth O i j1.1 w - B1.depths.cut w) y (C.V_nat y) = 0 := fun y hy => by
    rw [C.V_on_Klow y hy]
    have hbox := C.K_low_in_box hy
    have hSp : bevelHeightSum true (B1.depths.cut y,ridgeDepth O i j1.1 y) ≠ 0 := by
      intro h0
      have hr := C.hV_unit y (C.K_low_in_bdry hy)
      rw [C.V_on_Klow y hy] at hr
      -- Note bevelHeightSum = g - f; actually use C.germ.height = bevelHeight on K_low? Wait: if h0, bevelHeightSum = 0 -> bevelVertField = 0!
      have hvf0 : bevelVertField B1 true y = 0 := by
        simp [bevelVertField,bevelHeightSum] at h0 ⊢; rw [h0]; simp
      rw [hvf0,map_zero] at hr; norm_num at hr
    exact (bevelVertField_derivs B1 true (actualRidgeBox_region_sub B1 hbox) hSp).1
  have hS1_step (x : W U) (hx : x ∈ S1) {a b : ℝ} (h0in : (0 : ℝ) ∈ Icc a b)
      (hsub : Icc a b ⊆ Icc (C.germ.height x - 1) (C.germ.height x))
      (hstay : ∀ s ∈ Icc a b, C.flow.flow (s,x) ∈ C.K_low) :
      ∀ t ∈ Icc a b, C.flow.flow (t,x) ∈ S1 ∧ C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by
    have hsum_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ (fun w => ridgeDepth O i j1.1 w - B1.depths.cut w) :=
      (ridgeDepth_smooth O i j1.1).sub B1.depths.smooth
    have hsum_x : ridgeDepth O i j1.1 x - B1.depths.cut x = B1.radius := ((hlow_f x (hdec.1 hx)).2.1.1 (hdec.2.2.2 ▸ Or.inl hx)).2
    intro t ht
    have hsum_t := nativeFlow_deriv_const C.flow hsum_sm hS1_sum_d h0in hstay t ht
    have hh_t := nativeFlow_deriv_const C.flow C.germ.smooth (fun y hy => C.hV_unit y (C.K_low_in_bdry hy)) h0in hstay t ht
    have hsum_eq : ridgeDepth O i j1.1 (C.flow.flow (t,x)) - B1.depths.cut (C.flow.flow (t,x)) = B1.radius := by linarith
    have hh_eq' : C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by linarith
    have hbox_t : C.flow.flow (t,x) ∈ B1.localBox.region := C.K_low_in_box (hstay t ht)
    have hh_bv : C.germ.height (C.flow.flow (t,x)) = ridgeDepth O i j1.1 (C.flow.flow (t,x)) / B1.radius := by
      rw [C.h_on_Klow _ (hstay t ht)]; simp [bevelHeight,bevelHeightSum]; rw [hsum_eq]
    have hht_rng : C.germ.height (C.flow.flow (t,x)) ∈ Icc (0:ℝ) 1 := ⟨by linarith [(hsub ht).2],by linarith [(hsub ht).1]⟩
    have hg_nn : 0 ≤ ridgeDepth O i j1.1 (C.flow.flow (t,x)) := by
      have := mul_nonneg hht_rng.1 B1.radius_pos.le; rw [hh_bv,div_mul_cancel₀ _ B1.radius_pos.ne'] at this; exact this
    have hf_np : B1.depths.cut (C.flow.flow (t,x)) ≤ 0 := by
      have := mul_le_mul_of_nonneg_right hht_rng.2 B1.radius_pos.le; rw [hh_bv,div_mul_cancel₀ _ B1.radius_pos.ne',one_mul] at this; linarith
    exact ⟨(hS1_eq_box _ hbox_t).2 ((hlow_f _ hbox_t).2.1.2 ⟨(hlow_f _ hbox_t).1.2 ⟨hg_nn,hf_np,hsum_eq.ge⟩,hsum_eq⟩),hh_eq'⟩
  constructor
  · intro x hx
    have hhr := C.germ.height_range x (M.side_in (hdec.2.2.2 ▸ Or.inl hx))
    have hcont : Continuous (fun t => C.flow.flow (t,x)) := (nativeFlow_curve_smooth C.flow x).continuous
    have hfwd := ray_stay C.K_low_compact.isClosed C.low_side_in_K (fun t => C.flow.flow (t,x)) hcont hhr.1 (by rwa [C.flow.zero])
      fun T hT hst => (hS1_step x hx ⟨le_rfl,hT.1⟩ (fun s hs => ⟨by linarith [hhr.2,hs.1],hs.2.trans hT.2⟩) hst T ⟨hT.1,le_rfl⟩).1
    have hbwd := ray_stay C.K_low_compact.isClosed C.low_side_in_K (fun t => C.flow.flow (-t,x)) (hcont.comp continuous_neg)
      (by linarith [hhr.2]) (by simpa [C.flow.zero] using hx) fun T hT hst => by
        have hst' : ∀ s ∈ Icc (-T) 0, C.flow.flow (s,x) ∈ C.K_low := fun s hs => by
          simpa using hst (-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
        exact (hS1_step x hx ⟨by linarith [hT.1],le_rfl⟩ (fun s hs => ⟨by linarith [hs.1,hT.2],hs.2.trans hhr.1⟩) hst' (-T) ⟨le_rfl,by linarith [hT.1]⟩).1
    have hall : ∀ s ∈ Icc (C.germ.height x - 1) (C.germ.height x), C.flow.flow (s,x) ∈ C.K_low := fun s hs => by
      by_cases h0 : 0 ≤ s
      · exact hfwd s ⟨h0,hs.2⟩
      · simpa using hbwd (-s) ⟨by linarith,by linarith [hs.1]⟩
    exact hS1_step x hx ⟨by linarith [hhr.2],hhr.1⟩ Subset.rfl hall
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
        have hSp : bevelHeightSum false (B2.depths.cut y,ridgeDepth O i (!S.lowerEnd) y) ≠ 0 := by
          intro h0
          have hr := C.hV_unit y (C.K_high_in_bdry hy); rw [hK2_V y hy] at hr
          have hvf0 : bevelVertField B2 false y = 0 := by simp [bevelVertField,bevelHeightSum] at h0 ⊢; rw [h0]; simp
          rw [hvf0,map_zero] at hr; norm_num at hr
        exact (bevelVertField_derivs B2 false (actualRidgeBox_region_sub B2 (hK2_box hy)) hSp).1
      have hS2_step {a b : ℝ} (h0in : (0 : ℝ) ∈ Icc a b)
          (hsub : Icc a b ⊆ Icc (C.germ.height x - 1) (C.germ.height x))
          (hstay : ∀ s ∈ Icc a b, C.flow.flow (s,x) ∈ C.K_high) :
          ∀ t ∈ Icc a b, C.flow.flow (t,x) ∈ S2 ∧ C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by
        have hsum_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ (fun w => ridgeDepth O i (!S.lowerEnd) w + B2.depths.cut w) :=
          (ridgeDepth_smooth O i (!S.lowerEnd)).add B2.depths.smooth
        have hsum_x : ridgeDepth O i (!S.lowerEnd) x + B2.depths.cut x = B2.radius := ((hhf x (hdec.2.1 hnL hx)).2.1.1 (hdec.2.2.2 ▸ Or.inr hx)).2
        intro t ht
        have hsum_t := nativeFlow_deriv_const C.flow hsum_sm hS2_sum_d h0in hstay t ht
        have hh_t := nativeFlow_deriv_const C.flow C.germ.smooth (fun y hy => C.hV_unit y (C.K_high_in_bdry hy)) h0in hstay t ht
        have hsum_eq : ridgeDepth O i (!S.lowerEnd) (C.flow.flow (t,x)) + B2.depths.cut (C.flow.flow (t,x)) = B2.radius := by linarith
        have hh_eq' : C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by linarith
        have hbox_t : C.flow.flow (t,x) ∈ B2.localBox.region := hK2_box (hstay t ht)
        have hh_bv : C.germ.height (C.flow.flow (t,x)) = B2.depths.cut (C.flow.flow (t,x)) / B2.radius := by
          rw [hK2_h _ (hstay t ht)]; simp [bevelHeight,bevelHeightSum]; rw [hsum_eq]
        have hht_rng : C.germ.height (C.flow.flow (t,x)) ∈ Icc (0:ℝ) 1 := ⟨by linarith [(hsub ht).2],by linarith [(hsub ht).1]⟩
        have hf_nn : 0 ≤ B2.depths.cut (C.flow.flow (t,x)) := by
          have := mul_nonneg hht_rng.1 B2.radius_pos.le; rw [hh_bv,div_mul_cancel₀ _ B2.radius_pos.ne'] at this; exact this
        have hg_nn : 0 ≤ ridgeDepth O i (!S.lowerEnd) (C.flow.flow (t,x)) := by
          have := mul_le_mul_of_nonneg_right hht_rng.2 B2.radius_pos.le; rw [hh_bv,div_mul_cancel₀ _ B2.radius_pos.ne',one_mul] at this; linarith
        exact ⟨(hS2_eq_box _ hbox_t).2 ((hhf _ hbox_t).2.1.2 ⟨(hhf _ hbox_t).1.2 ⟨hg_nn,hf_nn,hsum_eq.ge⟩,hsum_eq⟩),hh_eq'⟩
      have hhr := C.germ.height_range x (M.side_in (hdec.2.2.2 ▸ Or.inr hx))
      have hcont : Continuous (fun t => C.flow.flow (t,x)) := (nativeFlow_curve_smooth C.flow x).continuous
      have hfwd := ray_stay C.K_high_compact.isClosed hS2_int (fun t => C.flow.flow (t,x)) hcont hhr.1 (by rwa [C.flow.zero])
        fun T hT hst => (hS2_step ⟨le_rfl,hT.1⟩ (fun s hs => ⟨by linarith [hhr.2,hs.1],hs.2.trans hT.2⟩) hst T ⟨hT.1,le_rfl⟩).1
      have hbwd := ray_stay C.K_high_compact.isClosed hS2_int (fun t => C.flow.flow (-t,x)) (hcont.comp continuous_neg)
        (by linarith [hhr.2]) (by simpa [C.flow.zero] using hx) fun T hT hst => by
          have hst' : ∀ s ∈ Icc (-T) 0, C.flow.flow (s,x) ∈ C.K_high := fun s hs => by
            simpa using hst (-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
          exact (hS2_step ⟨by linarith [hT.1],le_rfl⟩ (fun s hs => ⟨by linarith [hs.1,hT.2],hs.2.trans hhr.1⟩) hst' (-T) ⟨le_rfl,by linarith [hT.1]⟩).1
      have hall : ∀ s ∈ Icc (C.germ.height x - 1) (C.germ.height x), C.flow.flow (s,x) ∈ C.K_high := fun s hs => by
        by_cases h0 : 0 ≤ s
        · exact hfwd s ⟨h0,hs.2⟩
        · simpa using hbwd (-s) ⟨by linarith,by linarith [hs.1]⟩
      exact hS2_step ⟨by linarith [hhr.2],hhr.1⟩ Subset.rfl hall
    · rw [hdec.2.2.1 hnL] at hx; exact hx.elim

/-- Construct `A3ProtectedBands C.germ` on any pushed raw chamber `S`. -/
theorem chamber_protectedBands_exists (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) (C : ChamberFlowData O i S hnU)
    (hfr : frontier (markImage (rawMotionAt O i) S.rawMarking).carrier ⊆ (markImage (rawMotionAt O i) S.rawMarking).boundary)
    (hcrossU : sameMark O i (S.lowerEnd,S.upperCut) = false)
    (hcrossL : ∀ _ : 0 < cutIndex O i S.lowerCut, sameMark O i (!S.lowerEnd,S.lowerCut) = false)
    (hrawU : ∀ y ∈ chosenClearance O i (S.lowerEnd,S.upperCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i S.lowerEnd y ∧ (chosenBox O i (S.lowerEnd,S.upperCut) hnU).depths.cut y ≤ 0)
    (hrawL : ∀ hnL : 0 < cutIndex O i S.lowerCut, ∀ y ∈ chosenClearance O i (!S.lowerEnd,S.lowerCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i (!S.lowerEnd) y ∧ 0 ≤ (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut y) :
    Nonempty (A3ProtectedBands C.germ) := by
  classical
  let M := markImage (rawMotionAt O i) S.rawMarking
  let S1 := (rawMotionAt O i).finish '' S.lowBand.mark.side
  let S2 := (rawMotionAt O i).finish '' S.highBand.mark.side
  let j1 := (S.lowerEnd,S.upperCut); let B1 := chosenBox O i j1 hnU
  have hdec := chamber_side_in_boxes O i S hnU hcrossU hcrossL
  have hlow_f := chamber_lowBand_faces O i S hnU hcrossU hrawU
  have hfl_cont : Continuous C.flow.flow := nativeFlow_continuous C.flow C.V_supp_compact
  have hstays := chamber_side_flow_stays O i S hnU C hcrossU hcrossL hrawU hrawL
  -- Helper: open neighborhood W of Sinv ⊆ interior Kinv where flow on [h x - 1, h x] stays in interior Kinv
  have side_tube {Sinv Kinv : Set (W U)} (hS_in : Sinv ⊆ interior Kinv)
      (hS_stay : ∀ x ∈ Sinv, ∀ t ∈ Icc (C.germ.height x - 1) (C.germ.height x), C.flow.flow (t,x) ∈ interior Kinv) :
      ∃ W : Set (W U), IsOpen W ∧ Sinv ⊆ W ∧ W ⊆ interior Kinv ∧
        ∀ x ∈ W, ∀ t ∈ Icc (C.germ.height x - 1) (C.germ.height x), C.flow.flow (t,x) ∈ interior Kinv := by
    have hpt (x : Sinv) : ∃ Gx : Set (W U), IsOpen Gx ∧ x.val ∈ Gx ∧ Gx ⊆ interior Kinv ∧
        ∀ y ∈ Gx, ∀ t ∈ Icc (C.germ.height y - 1) (C.germ.height y), C.flow.flow (t,y) ∈ interior Kinv := by
      have hsub : Icc (C.germ.height x.val - 1) (C.germ.height x.val) ×ˢ ({x.val} : Set (W U)) ⊆ C.flow.flow ⁻¹' interior Kinv := by
        rintro ⟨t,y⟩ ⟨ht,hy⟩; rw [mem_singleton_iff.1 hy]; exact hS_stay x.val x.property t ht
      obtain ⟨T,G,hT,hG,hIT,hxG,hTG⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton (isOpen_interior.preimage hfl_cont) hsub
      obtain ⟨η,hη,hIη⟩ : ∃ η > (0 : ℝ), Icc (C.germ.height x.val - 1 - η) (C.germ.height x.val + η) ⊆ T := by
        obtain ⟨r,hr,hbr⟩ := (isCompact_Icc : IsCompact (Icc (C.germ.height x.val - 1) (C.germ.height x.val))).exists_thickening_subset_open hT hIT
        refine ⟨r / 2,by positivity,fun t ht => hbr ?_⟩
        rw [Metric.mem_thickening_iff]
        let t0 := max (C.germ.height x.val - 1) (min (C.germ.height x.val) t)
        refine ⟨t0,⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩,?_⟩
        rw [Real.dist_eq,abs_lt]
        have h1 : C.germ.height x.val - 1 - r / 2 ≤ t := ht.1
        have h2 : t ≤ C.germ.height x.val + r / 2 := ht.2
        by_cases hlt : t ≤ C.germ.height x.val - 1
        · have ht0 : t0 = C.germ.height x.val - 1 := by
            dsimp only [t0]; rw [min_eq_right (by linarith),max_eq_left hlt]
          rw [ht0]; constructor <;> linarith
        · by_cases hgt : C.germ.height x.val ≤ t
          · have ht0 : t0 = C.germ.height x.val := by
              dsimp only [t0]; rw [min_eq_left hgt,max_eq_right (by linarith)]
            rw [ht0]; constructor <;> linarith
          · have ht0 : t0 = t := by
              dsimp only [t0]; rw [min_eq_right (by linarith),max_eq_right (by linarith)]
            rw [ht0]; constructor <;> linarith
      let Gx := G ∩ interior Kinv ∩ C.germ.height ⁻¹' Ioo (C.germ.height x.val - η) (C.germ.height x.val + η)
      refine ⟨Gx,(hG.inter isOpen_interior).inter (isOpen_Ioo.preimage C.germ.smooth.continuous),
        ⟨⟨hxG rfl,hS_in x.property⟩,⟨by linarith,by linarith⟩⟩,
        fun _ h => h.1.2,fun y hy t ht => hTG ⟨hIη ⟨by linarith [hy.2.1,ht.1],by linarith [hy.2.2,ht.2]⟩,hy.1.1⟩⟩
    choose Gx hGo hGx hGK hGstay using hpt
    refine ⟨⋃ x : Sinv, Gx x,isOpen_iUnion hGo,fun x hx => mem_iUnion.2 ⟨⟨x,hx⟩,hGx ⟨x,hx⟩⟩,
      iUnion_subset hGK,fun y hy t ht => by obtain ⟨x,hx⟩ := mem_iUnion.1 hy; exact hGstay x y hx t ht⟩
  -- Helper: positive margin above a threshold on a compact complement
  have pos_margin {K A : Set (W U)} {f : W U → ℝ} {r : ℝ} (hK : IsCompact K) (hA : IsOpen A)
      (hf : Continuous f) (hgt : ∀ x ∈ K \ A, r < f x) :
      ∃ ε > (0 : ℝ), ∀ x ∈ K, f x ≤ r + ε → x ∈ A := by
    by_cases hne : (K \ A).Nonempty
    · obtain ⟨x0,hx0,hmin⟩ := (hK.diff hA).exists_isMinOn hne hf.continuousOn
      have h0 : r < f x0 := hgt x0 hx0
      refine ⟨(f x0 - r) / 2,by linarith,fun x hx hle => ?_⟩
      by_contra hna; have := hmin ⟨hx,hna⟩; linarith
    · rw [not_nonempty_iff_eq_empty] at hne
      refine ⟨1,one_pos,fun x hx _ => ?_⟩
      by_contra hna; exact (hne.subset ⟨hx,hna⟩ : x ∈ (∅ : Set (W U)))
  -- Helper: x ∈ closure {y ∈ U | f y < c} when f x = c and ∃ v, mvfderiv f x v < 0
  have mem_closure_sublevel {Uo : Set (W U)} {f : W U → ℝ} {x : W U} {c : ℝ}
      (hUo : IsOpen Uo) (hxU : x ∈ Uo) (hnb : x ∉ cylinderBoundary U)
      (hf : ContMDiff nativeModel 𝓘(ℝ) ∞ f) (hfx : f x = c)
      (v : ShellE) (hv : mvfderiv nativeModel f x v < 0) :
      x ∈ closure (Uo ∩ f ⁻¹' Iio c) := by
    let e := extChartAt nativeModel x
    obtain ⟨V,hV,hread⟩ := mark_chart_neighborhood hnb (hUo.mem_nhds hxU)
    have hF : ContDiffOn ℝ ∞ (f ∘ e.symm) V := contMDiffOn_iff_contDiffOn.mp
      ((hf.contMDiffOn (s := univ)).comp ((contMDiffOn_extChartAt_symm x).mono fun z hz => (hread z hz).1) fun _ _ => mem_univ _)
    have hdiff : DifferentiableAt ℝ (f ∘ e.symm) (e x) := (hF.contDiffAt (V.isOpen.mem_nhds hV)).differentiableAt (by simp)
    have hline : HasDerivAt (fun t : ℝ => e x + t • v) v 0 := by
      simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add (e x)
    have hvalv : fderiv ℝ (f ∘ e.symm) (e x) v = mvfderiv nativeModel f x v := by
      rw [mark_chart_derivative x hdiff]; rfl
    have hcomp : HasDerivAt (fun t : ℝ => f (e.symm (e x + t • v))) (mvfderiv nativeModel f x v) 0 :=
      hvalv ▸ hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hcont_c : ContinuousAt (fun t : ℝ => e.symm (e x + t • v)) 0 := by
      have hce : ContinuousAt e.symm (e x) :=
        (continuousOn_extChartAt_symm x).continuousAt (Filter.mem_of_superset (V.isOpen.mem_nhds hV) fun z hz => (hread z hz).1)
      have hcline : ContinuousAt (fun t : ℝ => e x + t • v) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      exact ContinuousAt.comp (g := e.symm) (f := fun t : ℝ => e x + t • v) (x := (0 : ℝ))
        (by simpa using hce) hcline
    have ht0 : e.symm (e x + (0:ℝ) • v) = x := by simp [e.left_inv (mem_extChartAt_source x)]
    have htend : Tendsto (fun t : ℝ => e.symm (e x + t • v)) (𝓝[>] (0:ℝ)) (𝓝 x) := by
      have h0 : Tendsto (fun t : ℝ => e.symm (e x + t • v)) (𝓝 (0:ℝ)) (𝓝 x) := by
        simpa [e.left_inv (mem_extChartAt_source x)] using hcont_c.tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto htend ?_
    have hslope := hcomp.tendsto_slope_zero_right.eventually (gt_mem_nhds hv)
    have hnhU : ∀ᶠ t in 𝓝[>] (0:ℝ), e.symm (e x + t • v) ∈ Uo := htend.eventually (hUo.mem_nhds hxU)
    filter_upwards [self_mem_nhdsWithin,hslope,hnhU] with t (ht : 0 < t) hsl htu
    refine ⟨htu,?_⟩
    change f (e.symm (e x + t • v)) < c
    simp only [zero_add,smul_eq_mul,ht0,hfx] at hsl
    have hneg : f (e.symm (e x + t • v)) - c < 0 := by
      by_contra hge; push Not at hge
      exact hsl.not_ge (mul_nonneg (inv_nonneg.2 ht.le) hge)
    linarith
  -- Construct side1, side2
  obtain ⟨W1,hW1o,hS1_W1,hW1_K1,hW1_stay⟩ := side_tube C.low_side_in_K fun x hx t ht => C.low_side_in_K (hstays.1 x hx t ht).1
  let sum1 : W U → ℝ := fun x => ridgeDepth O i j1.1 x - B1.depths.cut x
  have hsum1_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ sum1 := (ridgeDepth_smooth O i j1.1).sub B1.depths.smooth
  obtain ⟨ε1,hε1,hε1_W1⟩ := pos_margin (M.compact.inter_right C.K_low_compact.isClosed) hW1o hsum1_sm.continuous fun x hx => by
    have hcar := (hlow_f x (C.K_low_in_box hx.1.2)).1.1 hx.1.1
    refine lt_of_le_of_ne hcar.2.2 (Ne.symm fun heq => hx.2 (hS1_W1 ?_))
    have hms := (hlow_f x (C.K_low_in_box hx.1.2)).2.1.2 ⟨hx.1.1,heq⟩
    rcases (hdec.2.2.2 ▸ hms : x ∈ S1 ∪ S2) with h1 | h2
    · exact h1
    · exfalso; by_cases hnL : 0 < cutIndex O i S.lowerCut
      · exact disjoint_left.1 C.K_high_disjoint hx.1.2 (interior_subset ((C.K_high_pos hnL).1 h2))
      · rw [hdec.2.2.1 hnL] at h2; exact h2
  let side1 : Set (W U) := M.carrier ∩ C.K_low ∩ {x | sum1 x ≤ B1.radius + ε1}
  let Uside1 : Set (W U) := interior C.K_low ∩ sum1 ⁻¹' Iio (B1.radius + ε1)
  have hUside1_open : IsOpen Uside1 := isOpen_interior.inter (isOpen_Iio.preimage hsum1_sm.continuous)
  have hside1_W1 : side1 ⊆ W1 := fun x hx => hε1_W1 x hx.1 hx.2
  have hside1_flow : ∀ x ∈ side1, ∀ t ∈ Icc (C.germ.height x - 1) (C.germ.height x),
      C.flow.flow (t,x) ∈ side1 ∧ C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by
    intro x hx t ht
    have hhr := C.germ.height_range x hx.1.1
    have h0in : (0 : ℝ) ∈ Icc (C.germ.height x - 1) (C.germ.height x) := ⟨by linarith [hhr.2],hhr.1⟩
    have hstay : ∀ s ∈ Icc (C.germ.height x - 1) (C.germ.height x), C.flow.flow (s,x) ∈ C.K_low :=
      fun s hs => interior_subset (hW1_stay x (hside1_W1 hx) s hs)
    have hsum1_d : ∀ y ∈ C.K_low, mvfderiv nativeModel sum1 y (C.V_nat y) = 0 := fun y hy => by
      rw [C.V_on_Klow y hy]
      have hSp : bevelHeightSum true (B1.depths.cut y,ridgeDepth O i j1.1 y) ≠ 0 := by
        intro h0; have hr := C.hV_unit y (C.K_low_in_bdry hy); rw [C.V_on_Klow y hy] at hr
        have hvf0 : bevelVertField B1 true y = 0 := by simp [bevelVertField,bevelHeightSum] at h0 ⊢; rw [h0]; simp
        rw [hvf0,map_zero] at hr; norm_num at hr
      exact (bevelVertField_derivs B1 true (actualRidgeBox_region_sub B1 (C.K_low_in_box hy)) hSp).1
    have hst := nativeFlow_deriv_const C.flow hsum1_sm hsum1_d h0in hstay t ht
    have hht := nativeFlow_deriv_const C.flow C.germ.smooth (fun y hy => C.hV_unit y (C.K_low_in_bdry hy)) h0in hstay t ht
    have hsum_eq : sum1 (C.flow.flow (t,x)) = sum1 x := by linarith
    have hh_eq' : C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by linarith
    have hsum_ge : B1.radius ≤ sum1 x := ((hlow_f x (C.K_low_in_box hx.1.2)).1.1 hx.1.1).2.2
    have hsum_pos : 0 < sum1 (C.flow.flow (t,x)) := by linarith [B1.radius_pos]
    have hh_bv : C.germ.height (C.flow.flow (t,x)) = ridgeDepth O i j1.1 (C.flow.flow (t,x)) / sum1 (C.flow.flow (t,x)) := by
      rw [C.h_on_Klow _ (hstay t ht)]; rfl
    have hht_rng : C.germ.height (C.flow.flow (t,x)) ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hg_nn : 0 ≤ ridgeDepth O i j1.1 (C.flow.flow (t,x)) := by
      have := mul_nonneg hht_rng.1 hsum_pos.le; rw [hh_bv,div_mul_cancel₀ _ hsum_pos.ne'] at this; exact this
    have hf_np : B1.depths.cut (C.flow.flow (t,x)) ≤ 0 := by
      have := mul_le_mul_of_nonneg_right hht_rng.2 hsum_pos.le; rw [hh_bv,div_mul_cancel₀ _ hsum_pos.ne',one_mul] at this
      change ridgeDepth O i j1.1 _ ≤ ridgeDepth O i j1.1 _ - B1.depths.cut _ at this; linarith
    refine ⟨⟨⟨(hlow_f _ (C.K_low_in_box (hstay t ht))).1.2 ⟨hg_nn,hf_np,by linarith⟩,hstay t ht⟩,by linarith [hx.2]⟩,hh_eq'⟩
  -- Package side2 uniformly (empty when ¬ 0 < cutIndex O i S.lowerCut)
  have hside2_exists : ∃ (side2 Uside2 : Set (W U)), IsOpen Uside2 ∧ S2 ⊆ Uside2 ∧
      side2 ⊆ M.carrier ∩ C.K_high ∧ closure Uside2 ∩ M.carrier ⊆ side2 ∧ side2 ⊆ closure Uside2 ∧
      ∀ x ∈ side2, ∀ t ∈ Icc (C.germ.height x - 1) (C.germ.height x),
        C.flow.flow (t,x) ∈ side2 ∧ C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by
    by_cases hnL : 0 < cutIndex O i S.lowerCut
    · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
      have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
      obtain ⟨hS2_int,hK2_box,hK2_h,hK2_V⟩ := C.K_high_pos hnL
      obtain ⟨W2,hW2o,hS2_W2,hW2_K2,hW2_stay⟩ := side_tube hS2_int fun x hx t ht => hS2_int (hstays.2 x hx t ht).1
      let sum2 : W U → ℝ := fun x => ridgeDepth O i (!S.lowerEnd) x + B2.depths.cut x
      have hsum2_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ sum2 := (ridgeDepth_smooth O i (!S.lowerEnd)).add B2.depths.smooth
      obtain ⟨ε2,hε2,hε2_W2⟩ := pos_margin (M.compact.inter_right C.K_high_compact.isClosed) hW2o hsum2_sm.continuous fun x hx => by
        have hcar := (hhf x (hK2_box hx.1.2)).1.1 hx.1.1
        refine lt_of_le_of_ne hcar.2.2 (Ne.symm fun heq => hx.2 (hS2_W2 ?_))
        have hms := (hhf x (hK2_box hx.1.2)).2.1.2 ⟨hx.1.1,heq⟩
        rcases (hdec.2.2.2 ▸ hms : x ∈ S1 ∪ S2) with h1 | h2
        · exfalso; exact disjoint_left.1 C.K_high_disjoint (interior_subset (C.low_side_in_K h1)) hx.1.2
        · exact h2
      let side2 : Set (W U) := M.carrier ∩ C.K_high ∩ {x | sum2 x ≤ B2.radius + ε2}
      let Uside2 : Set (W U) := interior C.K_high ∩ sum2 ⁻¹' Iio (B2.radius + ε2)
      refine ⟨side2,Uside2,isOpen_interior.inter (isOpen_Iio.preimage hsum2_sm.continuous),
        fun x hx => ⟨hS2_int hx,by
          change sum2 x < B2.radius + ε2; have heq := ((hhf x (hdec.2.1 hnL hx)).2.1.1 (hdec.2.2.2 ▸ Or.inr hx)).2; linarith⟩,
        fun _ h => h.1,fun x hx => ⟨⟨hx.2,C.K_high_compact.isClosed.closure_subset (closure_mono (inter_subset_left.trans interior_subset) hx.1)⟩,
          (isClosed_Iic.preimage hsum2_sm.continuous).closure_subset (closure_mono (inter_subset_right.trans fun _ h => le_of_lt h) hx.1)⟩,
        fun x hx => ?_,fun x hx t ht => ?_⟩
      · have hxW := hε2_W2 x hx.1 hx.2
        rcases lt_or_eq_of_le hx.2 with hlt | heq
        · exact subset_closure ⟨hW2_K2 hxW,hlt⟩
        · have hnb : x ∉ cylinderBoundary U := mark_free_off_physical O i (C.K_bdry_free (C.K_high_in_bdry hx.1.2))
          have hdv : mvfderiv nativeModel sum2 x (-bevelSideField B2 x) < 0 := by
            rw [map_neg]; have hd := (bevelSideField_derivs B2 false (actualRidgeBox_region_sub B2 (hK2_box hx.1.2))).2.2
            change -(mvfderiv nativeModel sum2 x (bevelSideField B2 x)) < 0
            rw [hd]; change -(sum2 x) < 0; linarith [B2.radius_pos]
          exact mem_closure_sublevel isOpen_interior (hW2_K2 hxW) hnb hsum2_sm heq (-bevelSideField B2 x) hdv
      · have hhr := C.germ.height_range x hx.1.1
        have h0in : (0 : ℝ) ∈ Icc (C.germ.height x - 1) (C.germ.height x) := ⟨by linarith [hhr.2],hhr.1⟩
        have hstay : ∀ s ∈ Icc (C.germ.height x - 1) (C.germ.height x), C.flow.flow (s,x) ∈ C.K_high :=
          fun s hs => interior_subset (hW2_stay x (hε2_W2 x hx.1 hx.2) s hs)
        have hsum2_d : ∀ y ∈ C.K_high, mvfderiv nativeModel sum2 y (C.V_nat y) = 0 := fun y hy => by
          rw [hK2_V y hy]
          have hSp : bevelHeightSum false (B2.depths.cut y,ridgeDepth O i (!S.lowerEnd) y) ≠ 0 := by
            intro h0; have hr := C.hV_unit y (C.K_high_in_bdry hy); rw [hK2_V y hy] at hr
            have hvf0 : bevelVertField B2 false y = 0 := by simp [bevelVertField,bevelHeightSum] at h0 ⊢; rw [h0]; simp
            rw [hvf0,map_zero] at hr; norm_num at hr
          exact (bevelVertField_derivs B2 false (actualRidgeBox_region_sub B2 (hK2_box hy)) hSp).1
        have hst := nativeFlow_deriv_const C.flow hsum2_sm hsum2_d h0in hstay t ht
        have hht := nativeFlow_deriv_const C.flow C.germ.smooth (fun y hy => C.hV_unit y (C.K_high_in_bdry hy)) h0in hstay t ht
        have hsum_eq : sum2 (C.flow.flow (t,x)) = sum2 x := by linarith
        have hh_eq' : C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by linarith
        have hsum_ge : B2.radius ≤ sum2 x := ((hhf x (hK2_box hx.1.2)).1.1 hx.1.1).2.2
        have hsum_pos : 0 < sum2 (C.flow.flow (t,x)) := by linarith [B2.radius_pos]
        have hh_bv : C.germ.height (C.flow.flow (t,x)) = B2.depths.cut (C.flow.flow (t,x)) / sum2 (C.flow.flow (t,x)) := by
          rw [hK2_h _ (hstay t ht)]; rfl
        have hht_rng : C.germ.height (C.flow.flow (t,x)) ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
        have hf_nn : 0 ≤ B2.depths.cut (C.flow.flow (t,x)) := by
          have := mul_nonneg hht_rng.1 hsum_pos.le; rw [hh_bv,div_mul_cancel₀ _ hsum_pos.ne'] at this; exact this
        have hg_nn : 0 ≤ ridgeDepth O i (!S.lowerEnd) (C.flow.flow (t,x)) := by
          have := mul_le_mul_of_nonneg_right hht_rng.2 hsum_pos.le; rw [hh_bv,div_mul_cancel₀ _ hsum_pos.ne',one_mul] at this
          change B2.depths.cut _ ≤ ridgeDepth O i (!S.lowerEnd) _ + B2.depths.cut _ at this; linarith
        refine ⟨⟨⟨(hhf _ (hK2_box (hstay t ht))).1.2 ⟨hg_nn,hf_nn,by linarith⟩,hstay t ht⟩,by linarith [hx.2]⟩,hh_eq'⟩
    · refine ⟨∅,∅,isOpen_empty,by rw [hdec.2.2.1 hnL],empty_subset _,by simp,by simp,fun _ h => h.elim⟩
  obtain ⟨side2,Uside2,hUside2_open,hS2_Us2,hside2_sub,hUs2_cl,hside2_cl,hside2_flow⟩ := hside2_exists
  -- Choose small δ ∈ (0, 1/4) so low and high flow inside interior C.K_bdry
  obtain ⟨δL,hδL,GL,hGLo,hL_GL,_,hGL_stay⟩ := C.flow.uniformConfinement M.lower_compact isOpen_interior
    (fun x hx => C.bdry_in_K (M.boundary_eq ▸ Or.inl (Or.inl hx)))
  obtain ⟨δU,hδU,GU,hGUo,hU_GU,_,hGU_stay⟩ := C.flow.uniformConfinement M.upper_compact isOpen_interior
    (fun x hx => C.bdry_in_K (M.boundary_eq ▸ Or.inr hx))
  obtain ⟨εL,hεL,hεL_GL⟩ := pos_margin M.compact (hGLo.inter isOpen_interior) C.germ.smooth.continuous (r := 0) fun x hx => by
    have hr := C.germ.height_range x hx.1
    refine lt_of_le_of_ne hr.1 (Ne.symm fun h0 => hx.2 ⟨hL_GL ((C.hlow_iff x hx.1).1 h0.symm),
      C.bdry_in_K (M.boundary_eq ▸ Or.inl (Or.inl ((C.hlow_iff x hx.1).1 h0.symm)))⟩)
  obtain ⟨εU,hεU,hεU_GU⟩ := pos_margin M.compact (hGUo.inter isOpen_interior) (continuous_const.sub C.germ.smooth.continuous) (r := 0) fun x hx => by
    have hr := C.germ.height_range x hx.1
    refine lt_of_le_of_ne (sub_nonneg.2 hr.2) (Ne.symm fun h0 => hx.2 ⟨hU_GU ((C.hhigh_iff x hx.1).1 (by linarith)),
      C.bdry_in_K (M.boundary_eq ▸ Or.inr ((C.hhigh_iff x hx.1).1 (by linarith)))⟩)
  let δ := min (1 / 4 : ℝ) (min (min δL δU) (min εL εU))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (lt_min hδL hδU) (lt_min hεL hεU))
  have hδ_lt_half : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_le_δL : δ ≤ δL := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_le_δU : δ ≤ δU := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_le_εL : δ ≤ εL := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_εU : δ ≤ εU := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let low : Set (W U) := {x ∈ M.carrier | C.germ.height x ≤ δ}
  let high : Set (W U) := {x ∈ M.carrier | 1 - δ ≤ C.germ.height x}
  let side : Set (W U) := side1 ∪ side2
  let Ulow : Set (W U) := C.germ.height ⁻¹' Iio δ
  let Uhigh : Set (W U) := C.germ.height ⁻¹' Ioi (1 - δ)
  let near : Opens (W U) := ⟨Ulow ∪ Uhigh ∪ (Uside1 ∪ Uside2),
    ((isOpen_Iio.preimage C.germ.smooth.continuous).union (isOpen_Ioi.preimage C.germ.smooth.continuous)).union
      (hUside1_open.union hUside2_open)⟩
  have hlow_in_GL : ∀ x ∈ low, x ∈ GL ∧ x ∈ interior C.K_bdry := fun x hx => hεL_GL x hx.1 (by linarith [hx.2])
  have hhigh_in_GU : ∀ x ∈ high, x ∈ GU ∧ x ∈ interior C.K_bdry := fun x hx => hεU_GU x hx.1 (by change 1 - C.germ.height x ≤ 0 + εU; linarith [hx.2])
  have hside_all_stay : ∀ y ∈ M.side, ∀ t ∈ Icc (C.germ.height y - 1) (C.germ.height y), C.flow.flow (t,y) ∈ M.side := fun y hy t ht => by
    rw [hdec.2.2.2] at hy ⊢; rcases hy with h1 | h2
    · exact Or.inl (hstays.1 y h1 t ht).1
    · exact Or.inr (hstays.2 y h2 t ht).1
  refine ⟨{
    near := near
    marked_in := fun x hx => by
      rw [M.boundary_eq] at hx
      rcases hx with (hl | hs) | hu
      · exact Or.inl (Or.inl (show C.germ.height x < δ by rw [C.germ.height_low x hl]; exact hδ_pos))
      · refine Or.inr ?_; rcases (hdec.2.2.2 ▸ hs : x ∈ S1 ∪ S2) with h1 | h2
        · exact Or.inl ⟨C.low_side_in_K h1,by
            change sum1 x < B1.radius + ε1; have := ((hlow_f x (hdec.1 h1)).2.1.1 hs).2; linarith⟩
        · exact Or.inr (hS2_Us2 h2)
      · exact Or.inl (Or.inr (show 1 - δ < C.germ.height x by rw [C.germ.height_high x hu]; linarith))
    frontier_marked := hfr
    δ := δ
    δ_pos := hδ_pos
    δ_lt_half := hδ_lt_half
    low := low
    high := high
    side := side
    partition := by
      ext x; constructor
      · rintro ⟨hcl,hxM⟩
        change x ∈ closure (Ulow ∪ Uhigh ∪ (Uside1 ∪ Uside2)) at hcl
        rw [closure_union,closure_union,closure_union] at hcl
        rcases hcl with (hL | hH) | (hS1 | hS2)
        · exact Or.inl (Or.inl ⟨hxM,(isClosed_Iic.preimage C.germ.smooth.continuous).closure_subset (closure_mono (fun _ h => le_of_lt h) hL)⟩)
        · exact Or.inl (Or.inr ⟨hxM,(isClosed_Ici.preimage C.germ.smooth.continuous).closure_subset (closure_mono (fun _ h => le_of_lt h) hH)⟩)
        · exact Or.inr (Or.inl ⟨⟨hxM,C.K_low_compact.isClosed.closure_subset (closure_mono (inter_subset_left.trans interior_subset) hS1)⟩,
            (isClosed_Iic.preimage hsum1_sm.continuous).closure_subset (closure_mono (inter_subset_right.trans fun _ h => le_of_lt h) hS1)⟩)
        · exact Or.inr (Or.inr (hUs2_cl ⟨hS2,hxM⟩))
      · rintro ((hL | hH) | (hS1 | hS2))
        · refine ⟨?_,hL.1⟩
          rcases lt_or_eq_of_le hL.2 with hlt | heq
          · exact subset_closure (Or.inl (Or.inl hlt))
          · have hnb : x ∉ cylinderBoundary U := mark_free_off_physical O i (C.K_bdry_free (interior_subset (hlow_in_GL x hL).2))
            have hdv : mvfderiv nativeModel C.germ.height x (C.V_nat x) < 0 := by rw [C.hV_unit x (interior_subset (hlow_in_GL x hL).2)]; norm_num
            have hcl := mem_closure_sublevel isOpen_univ trivial hnb C.germ.smooth heq (C.V_nat x) hdv
            exact closure_mono (fun y hy => Or.inl (Or.inl hy.2)) hcl
        · refine ⟨?_,hH.1⟩
          rcases lt_or_eq_of_le hH.2 with hlt | heq
          · exact subset_closure (Or.inl (Or.inr hlt))
          · have hnb : x ∉ cylinderBoundary U := mark_free_off_physical O i (C.K_bdry_free (interior_subset (hhigh_in_GU x hH).2))
            have hdv : mvfderiv nativeModel (fun w => 1 - C.germ.height w) x (-C.V_nat x) < 0 := by
              have hsub : mvfderiv nativeModel (fun w => 1 - C.germ.height w) x = -mvfderiv nativeModel C.germ.height x := by
                have hd := (hasMFDerivAt_const (I := nativeModel) (I' := 𝓘(ℝ)) (1:ℝ) x).sub ((C.germ.smooth x).mdifferentiableAt (by simp)).hasMFDerivAt
                simpa using hd.mfderiv
              rw [hsub]; change -(mvfderiv nativeModel C.germ.height x (-C.V_nat x)) < 0
              rw [map_neg,neg_neg,C.hV_unit x (interior_subset (hhigh_in_GU x hH).2)]; norm_num
            have hcl := mem_closure_sublevel isOpen_univ trivial hnb (contMDiff_const.sub C.germ.smooth) (by linarith) (-C.V_nat x) hdv
            exact closure_mono (fun y hy => Or.inl (Or.inr (show 1 - δ < C.germ.height y by change 1 - C.germ.height y < δ at hy; linarith))) hcl
        · refine ⟨?_,hS1.1.1⟩
          have hxW := hside1_W1 hS1
          rcases lt_or_eq_of_le hS1.2 with hlt | heq
          · exact subset_closure (Or.inr (Or.inl ⟨hW1_K1 hxW,hlt⟩))
          · have hnb : x ∉ cylinderBoundary U := mark_free_off_physical O i (C.K_bdry_free (C.K_low_in_bdry hS1.1.2))
            have hdv : mvfderiv nativeModel sum1 x (-bevelSideField B1 x) < 0 := by
              rw [map_neg]; have hd := (bevelSideField_derivs B1 true (actualRidgeBox_region_sub B1 (C.K_low_in_box hS1.1.2))).2.2
              change -(mvfderiv nativeModel sum1 x (bevelSideField B1 x)) < 0
              rw [hd]; change -(sum1 x) < 0; linarith [B1.radius_pos]
            exact closure_mono (fun _ h => Or.inr (Or.inl h)) (mem_closure_sublevel isOpen_interior (hW1_K1 hxW) hnb hsum1_sm heq (-bevelSideField B1 x) hdv)
        · exact ⟨closure_mono (fun _ h => Or.inr (Or.inr h)) (hside2_cl hS2),(hside2_sub hS2).1⟩
    low_height := fun _ h => h.2
    high_height := fun _ h => h.2
    low_descent := fun x hx => by
      rw [C.V_eq,dfV_toFiveField C.germ.smooth,C.hV_unit x (interior_subset (hlow_in_GL x hx).2)]; norm_num
    high_descent := fun x hx => by
      rw [C.V_eq,dfV_toFiveField C.germ.smooth,C.hV_unit x (interior_subset (hhigh_in_GU x hx).2)]; norm_num
    side_unit := fun x hx => by
      rw [C.V_eq,dfV_toFiveField C.germ.smooth]
      rcases hx with h1 | h2
      · exact C.hV_unit x (C.K_low_in_bdry h1.1.2)
      · exact C.hV_unit x (C.K_high_in_bdry (hside2_sub h2).2)
    low_fiber := fun x hx => by
      have hhr := C.germ.height_range x hx.1
      refine ⟨C.germ.height x,hhr.1,fun t => C.flow.flow (t,x),C.flow.zero x,?_,?_,?_⟩
      · have hstayK : ∀ t ∈ Icc 0 (C.germ.height x), C.flow.flow (t,x) ∈ C.K_bdry := fun t ht =>
          interior_subset (hGL_stay ⟨⟨by linarith [ht.1,hδ_pos],ht.2.trans (hx.2.trans hδ_le_δL)⟩,(hlow_in_GL x hx).1⟩)
        have hht : ∀ t ∈ Icc 0 (C.germ.height x), C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := fun t ht => by
          have := nativeFlow_deriv_const C.flow C.germ.smooth C.hV_unit ⟨le_rfl,hhr.1⟩ hstayK t ht; linarith
        have hcar_T : C.flow.flow (C.germ.height x,x) ∈ M.carrier := by
          by_cases hxL : x ∈ M.lower
          · have h0 : C.germ.height x = 0 := C.germ.height_low x hxL; rw [h0,C.flow.zero]; exact hx.1
          by_cases hxS : x ∈ M.side
          · exact M.side_in (hside_all_stay x hxS (C.germ.height x) ⟨by linarith [hhr.2],le_rfl⟩)
          · have hxInt : x ∈ interior M.carrier := by
              by_contra hni; have hb := hfr ⟨subset_closure hx.1,hni⟩; rw [M.boundary_eq] at hb
              rcases hb with (hl | hs) | hu
              · exact hxL hl
              · exact hxS hs
              · have := C.germ.height_high x hu; linarith [hx.2,hδ_lt_half]
            refine path_stays_in_closed M.compact.isClosed (nativeFlow_curve_smooth C.flow x).continuous hhr.1 (by rwa [C.flow.zero])
              (fun t ht hft => ?_) (C.germ.height x) ⟨hhr.1,le_rfl⟩
            have hb := hfr hft; rw [M.boundary_eq] at hb
            have hht' := hht t ⟨ht.1,ht.2.le⟩
            rcases hb with (hl | hs) | hu
            · have := C.germ.height_low _ hl; linarith [ht.2]
            · have hy_h := C.germ.height_range _ (M.side_in hs)
              have hback := hside_all_stay _ hs (-t) ⟨by linarith [hx.2,hδ_lt_half],by linarith [ht.1]⟩
              rw [← C.flow.add,neg_add_cancel,C.flow.zero] at hback; exact hxS hback
            · have := C.germ.height_high _ hu; linarith [ht.1,hx.2,hδ_lt_half]
        exact (C.hlow_iff _ hcar_T).1 (by rw [hht _ ⟨hhr.1,le_rfl⟩,sub_self])
      · intro t ht
        have hstayK : ∀ s ∈ Icc 0 (C.germ.height x), C.flow.flow (s,x) ∈ C.K_bdry := fun s hs =>
          interior_subset (hGL_stay ⟨⟨by linarith [hs.1,hδ_pos],hs.2.trans (hx.2.trans hδ_le_δL)⟩,(hlow_in_GL x hx).1⟩)
        have hht : ∀ s ∈ Icc 0 (C.germ.height x), C.germ.height (C.flow.flow (s,x)) = C.germ.height x - s := fun s hs => by
          have := nativeFlow_deriv_const C.flow C.germ.smooth C.hV_unit ⟨le_rfl,hhr.1⟩ hstayK s hs; linarith
        refine ⟨?_,by rw [hht t ht]; linarith [ht.1,hx.2]⟩
        by_cases hxL : x ∈ M.lower
        · have h0 : C.germ.height x = 0 := C.germ.height_low x hxL
          have ht0 : t = 0 := le_antisymm (h0 ▸ ht.2) ht.1; rw [ht0,C.flow.zero]; exact hx.1
        by_cases hxS : x ∈ M.side
        · exact M.side_in (hside_all_stay x hxS t ⟨by linarith [hhr.2,ht.1],ht.2⟩)
        · have hxInt : x ∈ interior M.carrier := by
            by_contra hni; have hb := hfr ⟨subset_closure hx.1,hni⟩; rw [M.boundary_eq] at hb
            rcases hb with (hl | hs) | hu
            · exact hxL hl
            · exact hxS hs
            · have := C.germ.height_high x hu; linarith [hx.2,hδ_lt_half]
          refine path_stays_in_closed M.compact.isClosed (nativeFlow_curve_smooth C.flow x).continuous hhr.1 (by rwa [C.flow.zero])
            (fun s hs hfs => ?_) t ht
          have hb := hfr hfs; rw [M.boundary_eq] at hb
          have hhs' := hht s ⟨hs.1,hs.2.le⟩
          rcases hb with (hl | hsi) | hu
          · have := C.germ.height_low _ hl; linarith [hs.2]
          · have hback := hside_all_stay _ hsi (-s) ⟨by linarith [hx.2,hδ_lt_half],by linarith [hs.1]⟩
            rw [← C.flow.add,neg_add_cancel,C.flow.zero] at hback; exact hxS hback
          · have := C.germ.height_high _ hu; linarith [hs.1,hx.2,hδ_lt_half]
      · rw [C.V_eq]; exact integralCurve_toFiveFieldOn _ (C.flow.integral x)
    high_fiber := fun x hx => by
      have hhr := C.germ.height_range x hx.1
      refine ⟨C.germ.height x - 1,by linarith [hhr.2],fun t => C.flow.flow (t,x),C.flow.zero x,?_,?_,?_⟩
      · have hstayK : ∀ t ∈ Icc (C.germ.height x - 1) 0, C.flow.flow (t,x) ∈ C.K_bdry := fun t ht =>
          interior_subset (hGU_stay ⟨⟨by linarith [ht.1,hx.2,hδ_le_δU],by linarith [ht.2,hδ_pos]⟩,(hhigh_in_GU x hx).1⟩)
        have hht : ∀ t ∈ Icc (C.germ.height x - 1) 0, C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := fun t ht => by
          have := nativeFlow_deriv_const C.flow C.germ.smooth C.hV_unit ⟨by linarith [hhr.2],le_rfl⟩ hstayK t ht; linarith
        have hcar_T : C.flow.flow (C.germ.height x - 1,x) ∈ M.carrier := by
          by_cases hxU : x ∈ M.upper
          · have h1 : C.germ.height x = 1 := C.germ.height_high x hxU; rw [h1,sub_self,C.flow.zero]; exact hx.1
          by_cases hxS : x ∈ M.side
          · exact M.side_in (hside_all_stay x hxS (C.germ.height x - 1) ⟨le_rfl,by linarith [hhr.2]⟩)
          · have hxInt : x ∈ interior M.carrier := by
              by_contra hni; have hb := hfr ⟨subset_closure hx.1,hni⟩; rw [M.boundary_eq] at hb
              rcases hb with (hl | hs) | hu
              · have := C.germ.height_low x hl; linarith [hx.2,hδ_lt_half]
              · exact hxS hs
              · exact hxU hu
            have hst := path_stays_in_closed M.compact.isClosed ((nativeFlow_curve_smooth C.flow x).continuous.comp continuous_neg)
              (show (0:ℝ) ≤ 1 - C.germ.height x by linarith [hhr.2]) (by simpa [C.flow.zero] using hxInt)
              (fun s hs hfs => ?_) (1 - C.germ.height x) ⟨by linarith [hhr.2],le_rfl⟩
            · simpa [neg_sub] using hst
            · have hb := hfr hfs; rw [M.boundary_eq] at hb
              have hhs' := hht (-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
              rcases hb with (hl | hsi) | hu
              · have := C.germ.height_low _ hl; linarith [hs.1,hx.2,hδ_lt_half]
              · have hback := hside_all_stay _ hsi s ⟨by linarith [hs.1],by linarith [hx.2,hδ_lt_half]⟩
                rw [← C.flow.add,add_neg_cancel,C.flow.zero] at hback; exact hxS hback
              · have := C.germ.height_high _ hu; linarith [hs.2]
        exact (C.hhigh_iff _ hcar_T).1 (by rw [hht _ ⟨le_rfl,by linarith [hhr.2]⟩]; ring)
      · intro t ht
        have hstayK : ∀ s ∈ Icc (C.germ.height x - 1) 0, C.flow.flow (s,x) ∈ C.K_bdry := fun s hs =>
          interior_subset (hGU_stay ⟨⟨by linarith [hs.1,hx.2,hδ_le_δU],by linarith [hs.2,hδ_pos]⟩,(hhigh_in_GU x hx).1⟩)
        have hht : ∀ s ∈ Icc (C.germ.height x - 1) 0, C.germ.height (C.flow.flow (s,x)) = C.germ.height x - s := fun s hs => by
          have := nativeFlow_deriv_const C.flow C.germ.smooth C.hV_unit ⟨by linarith [hhr.2],le_rfl⟩ hstayK s hs; linarith
        refine ⟨?_,by rw [hht t ht]; linarith [ht.2,hx.2]⟩
        by_cases hxU : x ∈ M.upper
        · have h1 : C.germ.height x = 1 := C.germ.height_high x hxU
          have ht0 : t = 0 := le_antisymm ht.2 (by linarith [ht.1]); rw [ht0,C.flow.zero]; exact hx.1
        by_cases hxS : x ∈ M.side
        · exact M.side_in (hside_all_stay x hxS t ⟨ht.1,by linarith [ht.2,hhr.1]⟩)
        · have hxInt : x ∈ interior M.carrier := by
            by_contra hni; have hb := hfr ⟨subset_closure hx.1,hni⟩; rw [M.boundary_eq] at hb
            rcases hb with (hl | hs) | hu
            · have := C.germ.height_low x hl; linarith [hx.2,hδ_lt_half]
            · exact hxS hs
            · exact hxU hu
          have hst := path_stays_in_closed M.compact.isClosed ((nativeFlow_curve_smooth C.flow x).continuous.comp continuous_neg)
            (show (0:ℝ) ≤ 1 - C.germ.height x by linarith [hhr.2]) (by simpa [C.flow.zero] using hxInt)
            (fun s hs hfs => ?_) (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
          · simpa using hst
          · have hb := hfr hfs; rw [M.boundary_eq] at hb
            have hhs' := hht (-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
            rcases hb with (hl | hsi) | hu
            · have := C.germ.height_low _ hl; linarith [hs.1,hx.2,hδ_lt_half]
            · have hback := hside_all_stay _ hsi s ⟨by linarith [hs.1],by linarith [hx.2,hδ_lt_half]⟩
              rw [← C.flow.add,add_neg_cancel,C.flow.zero] at hback; exact hxS hback
            · have := C.germ.height_high _ hu; linarith [hs.2]
      · rw [C.V_eq]; exact integralCurve_toFiveFieldOn _ (C.flow.integral x)
    side_fiber := fun x hx => by
      refine ⟨fun t => C.flow.flow (t,x),C.flow.zero x,?_,?_,?_⟩
      · intro t ht; rcases hx with h1 | h2
        · exact Or.inl (hside1_flow x h1 t ht).1
        · exact Or.inr (hside2_flow x h2 t ht).1
      · rw [C.V_eq]; exact integralCurve_toFiveFieldOn _ (C.flow.integral x)
      · intro t ht; rcases hx with h1 | h2
        · exact (hside1_flow x h1 t ht).2
        · exact (hside2_flow x h2 t ht).2 }⟩

end Poincare4D.H2N
