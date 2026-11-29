import H2NChamberFlowStayR2

/-! Protected boundary bands `A3ProtectedBands C.germ` on pushed raw chambers
`yChamber O i` and `qChamber O i` for every index `i : ℕ` (including `0`). -/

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

local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U); infer_instance

theorem chamber_protectedBands_exists (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) (C : ChamberFlowData O i S hnU)
    (hfr : frontier (markImage (rawMotionAt O i) S.rawMarking).carrier ⊆
      (markImage (rawMotionAt O i) S.rawMarking).boundary)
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
  obtain ⟨W1,hW1o,hS1_W1,hW1_K1,hW1_stay⟩ := chamber_side_tube C.flow hfl_cont C.germ.smooth.continuous
    C.low_side_in_K fun x hx t ht => C.low_side_in_K (hstays.1 x hx t ht).1
  let sum1 : W U → ℝ := fun x => ridgeDepth O i j1.1 x - B1.depths.cut x
  have hsum1_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ sum1 := (ridgeDepth_smooth O i j1.1).sub B1.depths.smooth
  obtain ⟨ε1,hε1,hε1_W1⟩ := pos_margin_on (M.compact.inter_right C.K_low_compact.isClosed) hW1o hsum1_sm.continuous fun x hx => by
    have hcar := (hlow_f x (C.K_low_in_box hx.1.2)).1.1 hx.1.1
    refine lt_of_le_of_ne hcar.2.2 (Ne.symm fun heq => hx.2 (hS1_W1 ?_))
    rcases (hdec.2.2.2 ▸ (hlow_f x (C.K_low_in_box hx.1.2)).2.1.2 ⟨hx.1.1,heq⟩ : x ∈ S1 ∪ S2) with h1 | h2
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
    obtain ⟨hhr0,hhr1⟩ := C.germ.height_range x hx.1.1
    have h0in : (0 : ℝ) ∈ Icc (C.germ.height x - 1) (C.germ.height x) := ⟨by linarith,hhr0⟩
    have hstay : ∀ s ∈ Icc (C.germ.height x - 1) (C.germ.height x), C.flow.flow (s,x) ∈ C.K_low :=
      fun s hs => interior_subset (hW1_stay x (hside1_W1 hx) s hs)
    have hsum1_d : ∀ y ∈ C.K_low, mvfderiv nativeModel sum1 y (C.V_nat y) = 0 := fun y hy => by
      rw [C.V_on_Klow y hy]
      have hSp : bevelHeightSum true (B1.depths.cut y,ridgeDepth O i j1.1 y) ≠ 0 := fun h0 => by
        have hr := C.hV_unit y (C.K_low_in_bdry hy)
        rw [C.V_on_Klow y hy,bevelVertField_eq_zero_of_sum_zero B1 true h0,map_zero] at hr; norm_num at hr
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
    have hge_t : B1.radius ≤ ridgeDepth O i j1.1 (C.flow.flow (t,x)) - B1.depths.cut (C.flow.flow (t,x)) := by
      change B1.radius ≤ sum1 (C.flow.flow (t,x)); linarith
    have hle_t : sum1 (C.flow.flow (t,x)) ≤ B1.radius + ε1 := by have hxle : sum1 x ≤ B1.radius + ε1 := hx.2; linarith
    exact ⟨⟨⟨(hlow_f _ (C.K_low_in_box (hstay t ht))).1.2 ⟨hg_nn,hf_np,hge_t⟩,hstay t ht⟩,hle_t⟩,hh_eq'⟩
  have hside2_exists : ∃ (side2 Uside2 : Set (W U)), IsOpen Uside2 ∧ S2 ⊆ Uside2 ∧
      side2 ⊆ M.carrier ∩ C.K_high ∧ closure Uside2 ∩ M.carrier ⊆ side2 ∧ side2 ⊆ closure Uside2 ∧
      ∀ x ∈ side2, ∀ t ∈ Icc (C.germ.height x - 1) (C.germ.height x),
        C.flow.flow (t,x) ∈ side2 ∧ C.germ.height (C.flow.flow (t,x)) = C.germ.height x - t := by
    by_cases hnL : 0 < cutIndex O i S.lowerCut
    · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
      have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
      obtain ⟨hS2_int,hK2_box,hK2_h,hK2_V⟩ := C.K_high_pos hnL
      obtain ⟨W2,hW2o,hS2_W2,hW2_K2,hW2_stay⟩ := chamber_side_tube C.flow hfl_cont C.germ.smooth.continuous
        hS2_int fun x hx t ht => hS2_int (hstays.2 x hx t ht).1
      let sum2 : W U → ℝ := fun x => ridgeDepth O i (!S.lowerEnd) x + B2.depths.cut x
      have hsum2_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ sum2 := (ridgeDepth_smooth O i (!S.lowerEnd)).add B2.depths.smooth
      obtain ⟨ε2,hε2,hε2_W2⟩ := pos_margin_on (M.compact.inter_right C.K_high_compact.isClosed) hW2o hsum2_sm.continuous fun x hx => by
        have hcar := (hhf x (hK2_box hx.1.2)).1.1 hx.1.1
        refine lt_of_le_of_ne hcar.2.2 (Ne.symm fun heq => hx.2 (hS2_W2 ?_))
        rcases (hdec.2.2.2 ▸ (hhf x (hK2_box hx.1.2)).2.1.2 ⟨hx.1.1,heq⟩ : x ∈ S1 ∪ S2) with h1 | h2
        · exfalso; exact disjoint_left.1 C.K_high_disjoint (interior_subset (C.low_side_in_K h1)) hx.1.2
        · exact h2
      let side2 : Set (W U) := M.carrier ∩ C.K_high ∩ {x | sum2 x ≤ B2.radius + ε2}
      let Uside2 : Set (W U) := interior C.K_high ∩ sum2 ⁻¹' Iio (B2.radius + ε2)
      refine ⟨side2,Uside2,isOpen_interior.inter (isOpen_Iio.preimage hsum2_sm.continuous),
        fun x hx => ⟨hS2_int hx,by
          change sum2 x < B2.radius + ε2
          have heq : sum2 x = B2.radius := ((hhf x (hdec.2.1 hnL hx)).2.1.1 (hdec.2.2.2 ▸ Or.inr hx)).2; linarith⟩,
        fun _ h => h.1,
        fun x hx => ⟨⟨hx.2,C.K_high_compact.isClosed.closure_subset
            (closure_mono (fun y (hy : y ∈ Uside2) => interior_subset hy.1) hx.1)⟩,
          closure_minimal (fun _ (hy : _ ∈ Uside2) => le_of_lt hy.2) (isClosed_le hsum2_sm.continuous continuous_const) hx.1⟩,
        fun x hx => ?_,fun x hx t ht => ?_⟩
      · have hxW := hε2_W2 x hx.1 hx.2
        rcases lt_or_eq_of_le (show sum2 x ≤ B2.radius + ε2 from hx.2) with hlt | heq
        · exact subset_closure ⟨hW2_K2 hxW,hlt⟩
        · have hnb : x ∉ cylinderBoundary U := mark_free_off_physical O i (C.K_bdry_free (C.K_high_in_bdry hx.1.2))
          have hdv : mvfderiv nativeModel sum2 x (-bevelSideField B2 x) < 0 := by
            rw [map_neg]; have hd := (bevelSideField_derivs B2 false (actualRidgeBox_region_sub B2 (hK2_box hx.1.2))).2.2
            change -(mvfderiv nativeModel (fun y => bevelHeightSum false (B2.depths.cut y,ridgeDepth O i (!S.lowerEnd,S.lowerCut).1 y)) x (bevelSideField B2 x)) < 0
            rw [hd]; change -(sum2 x) < 0; linarith [B2.radius_pos]
          exact mem_closure_sublevel isOpen_interior (hW2_K2 hxW) hnb hsum2_sm heq (-bevelSideField B2 x) hdv
      · obtain ⟨hhr0,hhr1⟩ := C.germ.height_range x hx.1.1
        have h0in : (0 : ℝ) ∈ Icc (C.germ.height x - 1) (C.germ.height x) := ⟨by linarith,hhr0⟩
        have hstay : ∀ s ∈ Icc (C.germ.height x - 1) (C.germ.height x), C.flow.flow (s,x) ∈ C.K_high :=
          fun s hs => interior_subset (hW2_stay x (hε2_W2 x hx.1 hx.2) s hs)
        have hsum2_d : ∀ y ∈ C.K_high, mvfderiv nativeModel sum2 y (C.V_nat y) = 0 := fun y hy => by
          rw [hK2_V y hy]
          have hSp : bevelHeightSum false (B2.depths.cut y,ridgeDepth O i (!S.lowerEnd) y) ≠ 0 := fun h0 => by
            have hr := C.hV_unit y (C.K_high_in_bdry hy)
            rw [hK2_V y hy,bevelVertField_eq_zero_of_sum_zero B2 false h0,map_zero] at hr; norm_num at hr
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
        have hge_t : B2.radius ≤ ridgeDepth O i (!S.lowerEnd) (C.flow.flow (t,x)) + B2.depths.cut (C.flow.flow (t,x)) := by
          change B2.radius ≤ sum2 (C.flow.flow (t,x)); linarith
        have hle_t : sum2 (C.flow.flow (t,x)) ≤ B2.radius + ε2 := by have hxle : sum2 x ≤ B2.radius + ε2 := hx.2; linarith
        exact ⟨⟨⟨(hhf _ (hK2_box (hstay t ht))).1.2 ⟨hg_nn,hf_nn,hge_t⟩,hstay t ht⟩,hle_t⟩,hh_eq'⟩
    · refine ⟨∅,∅,isOpen_empty,by dsimp only [S2]; rw [hdec.2.2.1 hnL],empty_subset _,by simp,by simp,fun _ h => h.elim⟩
  obtain ⟨side2,Uside2,hUside2_open,hS2_Us2,hside2_sub,hUs2_cl,hside2_cl,hside2_flow⟩ := hside2_exists
  obtain ⟨δL,hδL,G_L,hGLo,hL_GL,_,hGL_stay⟩ := C.flow.uniformConfinement M.lower_compact isOpen_interior
    (fun x hx => C.bdry_in_K (M.boundary_eq ▸ Or.inl (Or.inl hx)))
  obtain ⟨δU,hδU,G_U,hGUo,hU_GU,_,hGU_stay⟩ := C.flow.uniformConfinement M.upper_compact isOpen_interior
    (fun x hx => C.bdry_in_K (M.boundary_eq ▸ Or.inr hx))
  obtain ⟨εL,hεL,hεL_GL⟩ := pos_margin_on M.compact (hGLo.inter isOpen_interior) C.germ.smooth.continuous (r := 0) fun x hx => by
    have hr := C.germ.height_range x hx.1
    refine lt_of_le_of_ne hr.1 (Ne.symm fun h0 => hx.2 ⟨hL_GL ((C.hlow_iff x hx.1).1 h0),
      C.bdry_in_K (M.boundary_eq ▸ Or.inl (Or.inl ((C.hlow_iff x hx.1).1 h0)))⟩)
  obtain ⟨εU,hεU,hεU_GU⟩ := pos_margin_on (f := fun w => 1 - C.germ.height w) M.compact (hGUo.inter isOpen_interior)
      (continuous_const.sub C.germ.smooth.continuous) (r := 0) fun x hx => by
    have hr := C.germ.height_range x hx.1
    refine lt_of_le_of_ne (sub_nonneg.2 hr.2) (Ne.symm fun h0 => ?_)
    have hh1 : C.germ.height x = 1 := by change 1 - C.germ.height x = 0 at h0; linarith
    exact hx.2 ⟨hU_GU ((C.hhigh_iff x hx.1).1 hh1),C.bdry_in_K (M.boundary_eq ▸ Or.inr ((C.hhigh_iff x hx.1).1 hh1))⟩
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
  have hlow_in_GL : ∀ x ∈ low, x ∈ G_L ∧ x ∈ interior C.K_bdry := fun x hx =>
    hεL_GL x hx.1 (by have hle : C.germ.height x ≤ δ := hx.2; linarith)
  have hhigh_in_GU : ∀ x ∈ high, x ∈ G_U ∧ x ∈ interior C.K_bdry := fun x hx =>
    hεU_GU x hx.1 (by have hle : 1 - δ ≤ C.germ.height x := hx.2; change 1 - C.germ.height x ≤ 0 + εU; linarith)
  have hside_all_stay : ∀ y ∈ M.side, ∀ t ∈ Icc (C.germ.height y - 1) (C.germ.height y), C.flow.flow (t,y) ∈ M.side := fun y hy t ht => by
    rw [hdec.2.2.2] at hy ⊢; exact hy.imp (fun h1 => (hstays.1 y h1 t ht).1) (fun h2 => (hstays.2 y h2 t ht).1)
  refine ⟨{
    near := near
    marked_in := fun x hx => by
      rw [M.boundary_eq] at hx
      rcases hx with (hl | hs) | hu
      · exact Or.inl (Or.inl (show C.germ.height x < δ by rw [C.germ.height_low x hl]; exact hδ_pos))
      · refine Or.inr ?_; rcases (hdec.2.2.2 ▸ hs : x ∈ S1 ∪ S2) with h1 | h2
        · exact Or.inl ⟨C.low_side_in_K h1,by
            change sum1 x < B1.radius + ε1; have heq : sum1 x = B1.radius := ((hlow_f x (hdec.1 h1)).2.1.1 hs).2; linarith⟩
        · exact Or.inr (hS2_Us2 h2)
      · exact Or.inl (Or.inr (show 1 - δ < C.germ.height x by rw [C.germ.height_high x hu]; linarith))
    frontier_marked := hfr, δ := δ, δ_pos := hδ_pos, δ_lt_half := hδ_lt_half, low := low, high := high, side := side
    partition := by
      ext x; constructor
      · rintro ⟨hcl,hxM⟩
        change x ∈ closure (Ulow ∪ Uhigh ∪ (Uside1 ∪ Uside2)) at hcl
        rw [closure_union,closure_union,closure_union] at hcl
        rcases hcl with (hL | hH) | (hS1 | hS2)
        · exact Or.inl (Or.inl ⟨hxM,(isClosed_Iic.preimage C.germ.smooth.continuous).closure_subset
            (closure_mono (fun _ (h : _ < δ) => le_of_lt h) hL)⟩)
        · exact Or.inl (Or.inr ⟨hxM,(isClosed_Ici.preimage C.germ.smooth.continuous).closure_subset
            (closure_mono (fun _ (h : 1 - δ < _) => le_of_lt h) hH)⟩)
        · exact Or.inr (Or.inl ⟨⟨hxM,C.K_low_compact.isClosed.closure_subset
              (closure_mono (fun y (hy : y ∈ Uside1) => interior_subset hy.1) hS1)⟩,
            closure_minimal (fun _ (hy : _ ∈ Uside1) => le_of_lt hy.2) (isClosed_le hsum1_sm.continuous continuous_const) hS1⟩)
        · exact Or.inr (Or.inr (hUs2_cl ⟨hS2,hxM⟩))
      · rintro ((hL | hH) | (hS1 | hS2))
        · refine ⟨?_,hL.1⟩
          rcases lt_or_eq_of_le (show C.germ.height x ≤ δ from hL.2) with hlt | heq
          · exact subset_closure (Or.inl (Or.inl hlt))
          · have hnb : x ∉ cylinderBoundary U := mark_free_off_physical O i (C.K_bdry_free (interior_subset (hlow_in_GL x hL).2))
            have hdv : mvfderiv nativeModel C.germ.height x (C.V_nat x) < 0 := by
              rw [C.hV_unit x (interior_subset (hlow_in_GL x hL).2)]; norm_num
            exact closure_mono (fun y hy => Or.inl (Or.inl hy.2))
              (mem_closure_sublevel isOpen_univ trivial hnb C.germ.smooth heq (C.V_nat x) hdv)
        · refine ⟨?_,hH.1⟩
          rcases lt_or_eq_of_le (show 1 - δ ≤ C.germ.height x from hH.2) with hlt | heq
          · exact subset_closure (Or.inl (Or.inr hlt))
          · have hnb : x ∉ cylinderBoundary U := mark_free_off_physical O i (C.K_bdry_free (interior_subset (hhigh_in_GU x hH).2))
            have hneg := ((C.germ.smooth x).mdifferentiableAt (by simp)).hasMFDerivAt.neg.mfderiv
            have hdv : mvfderiv nativeModel (-C.germ.height) x (-C.V_nat x) < 0 := by
              rw [mvfderiv,hneg]; change -(mvfderiv nativeModel C.germ.height x (-C.V_nat x)) < 0
              rw [map_neg,neg_neg,C.hV_unit x (interior_subset (hhigh_in_GU x hH).2)]; norm_num
            exact closure_mono (fun y hy => Or.inl (Or.inr (show 1 - δ < C.germ.height y by
              have hylt : -C.germ.height y < δ - 1 := hy.2; linarith)))
              (mem_closure_sublevel (f := -C.germ.height) (c := δ - 1) isOpen_univ trivial hnb C.germ.smooth.neg
                (by change -C.germ.height x = δ - 1; linarith [heq]) (-C.V_nat x) hdv)
        · refine ⟨?_,hS1.1.1⟩; have hxW := hside1_W1 hS1
          rcases lt_or_eq_of_le (show sum1 x ≤ B1.radius + ε1 from hS1.2) with hlt | heq
          · exact subset_closure (Or.inr (Or.inl ⟨hW1_K1 hxW,hlt⟩))
          · have hnb : x ∉ cylinderBoundary U := mark_free_off_physical O i (C.K_bdry_free (C.K_low_in_bdry hS1.1.2))
            have hdv : mvfderiv nativeModel sum1 x (-bevelSideField B1 x) < 0 := by
              rw [map_neg]; have hd := (bevelSideField_derivs B1 true (actualRidgeBox_region_sub B1 (C.K_low_in_box hS1.1.2))).2.2
              change -(mvfderiv nativeModel (fun y => bevelHeightSum true (B1.depths.cut y,ridgeDepth O i j1.1 y)) x (bevelSideField B1 x)) < 0
              rw [hd]; change -(sum1 x) < 0; linarith [B1.radius_pos]
            exact closure_mono (fun _ h => Or.inr (Or.inl h))
              (mem_closure_sublevel isOpen_interior (hW1_K1 hxW) hnb hsum1_sm heq (-bevelSideField B1 x) hdv)
        · exact ⟨closure_mono (fun _ h => Or.inr (Or.inr h)) (hside2_cl hS2),(hside2_sub hS2).1⟩
    low_height := fun _ h => h.2, high_height := fun _ h => h.2
    low_descent := fun x hx => by
      rw [C.V_eq,dfV_toFiveField C.germ.smooth,C.hV_unit x (interior_subset (hlow_in_GL x hx).2)]; norm_num
    high_descent := fun x hx => by
      rw [C.V_eq,dfV_toFiveField C.germ.smooth,C.hV_unit x (interior_subset (hhigh_in_GU x hx).2)]; norm_num
    side_unit := fun x hx => by
      rw [C.V_eq,dfV_toFiveField C.germ.smooth]
      exact hx.elim (fun h1 => C.hV_unit x (C.K_low_in_bdry h1.1.2)) (fun h2 => C.hV_unit x (C.K_high_in_bdry (hside2_sub h2).2))
    low_fiber := fun x hx => by
      obtain ⟨hhr0,_⟩ := C.germ.height_range x hx.1; have hxle : C.germ.height x ≤ δ := hx.2
      have hstayK : ∀ s ∈ Icc 0 (C.germ.height x), C.flow.flow (s,x) ∈ C.K_bdry := fun s hs =>
        interior_subset (hGL_stay ⟨⟨by linarith [hs.1,hδL],hs.2.trans (hxle.trans hδ_le_δL)⟩,(hlow_in_GL x hx).1⟩)
      have hdown := chamber_flow_down_stays O i S hnU C hfr hside_all_stay hx.1 (by linarith) hhr0 le_rfl hstayK
      exact ⟨C.germ.height x,hhr0,fun t => C.flow.flow (t,x),C.flow.zero x,
        (C.hlow_iff _ (hdown _ ⟨hhr0,le_rfl⟩).1).1 (by rw [(hdown _ ⟨hhr0,le_rfl⟩).2,sub_self]),
        fun t ht => ⟨(hdown t ht).1,by change C.germ.height _ ≤ δ; rw [(hdown t ht).2]; linarith [ht.1]⟩,
        by rw [C.V_eq]; exact integralCurve_toFiveFieldOn _ (C.flow.integral x)⟩
    high_fiber := fun x hx => by
      obtain ⟨_,hhr1⟩ := C.germ.height_range x hx.1; have hxge : 1 - δ ≤ C.germ.height x := hx.2
      have hstayK : ∀ s ∈ Icc (C.germ.height x - 1) 0, C.flow.flow (s,x) ∈ C.K_bdry := fun s hs =>
        interior_subset (hGU_stay ⟨⟨by linarith [hs.1],by linarith [hs.2,hδU]⟩,(hhigh_in_GU x hx).1⟩)
      have hup := chamber_flow_up_stays O i S hnU C hfr hside_all_stay hx.1 (by linarith) (by linarith) le_rfl hstayK
      exact ⟨C.germ.height x - 1,by linarith,fun t => C.flow.flow (t,x),C.flow.zero x,
        (C.hhigh_iff _ (hup _ ⟨le_rfl,by linarith⟩).1).1 (by rw [(hup _ ⟨le_rfl,by linarith⟩).2]; ring),
        fun t ht => ⟨(hup t ht).1,by change 1 - δ ≤ C.germ.height _; rw [(hup t ht).2]; linarith [ht.2]⟩,
        by rw [C.V_eq]; exact integralCurve_toFiveFieldOn _ (C.flow.integral x)⟩
    side_fiber := fun x hx => ⟨fun t => C.flow.flow (t,x),C.flow.zero x,
      fun t ht => hx.imp (fun h1 => (hside1_flow x h1 t ht).1) (fun h2 => (hside2_flow x h2 t ht).1),
      by rw [C.V_eq]; exact integralCurve_toFiveFieldOn _ (C.flow.integral x),
      fun t ht => hx.elim (fun h1 => (hside1_flow x h1 t ht).2) (fun h2 => (hside2_flow x h2 t ht).2)⟩ }⟩

end Poincare4D.H2N
