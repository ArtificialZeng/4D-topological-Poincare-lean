import H2NChamberFaceChartsR2
import H2NChamberBandsR2

/-! T2 (layer 7b): all three `CollaredFace`s (`lower`, `upper`, `side`) and full
`ComponentCollarData` on `yChamber O i` and `qChamber O i` for every `i : ℕ`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Bundle
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K DifferentialGeometry.Topology
open CompactTriadInterface (Corner5 triadModel CollaredFace)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem pos_margin_on {K A : Set (W U)} {f : W U → ℝ} {r : ℝ} (hK : IsCompact K) (hA : IsOpen A)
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

/-- Build complete `ComponentCollarData` on any pushed raw chamber `S`. -/
theorem chamber_collarData_exists (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) (C : ChamberFlowData O i S hnU)
    (B : A3ProtectedBands C.germ)
    (hcharts : ∀ x : (markImage (rawMotionAt O i) S.rawMarking).carrier, HasMarkChart x)
    (hfr : frontier (markImage (rawMotionAt O i) S.rawMarking).carrier ⊆ (markImage (rawMotionAt O i) S.rawMarking).boundary)
    (hcrossU : sameMark O i (S.lowerEnd,S.upperCut) = false)
    (hcrossL : ∀ _ : 0 < cutIndex O i S.lowerCut, sameMark O i (!S.lowerEnd,S.lowerCut) = false)
    (hrawU : ∀ y ∈ chosenClearance O i (S.lowerEnd,S.upperCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i S.lowerEnd y ∧ (chosenBox O i (S.lowerEnd,S.upperCut) hnU).depths.cut y ≤ 0)
    (hrawL : ∀ hnL : 0 < cutIndex O i S.lowerCut, ∀ y ∈ chosenClearance O i (!S.lowerEnd,S.lowerCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i (!S.lowerEnd) y ∧ 0 ≤ (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut y) :
    Nonempty (ComponentCollarData (markImage (rawMotionAt O i) S.rawMarking)) := by
  classical
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) := nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) := ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  let : SigmaCompactSpace (W U) := SigmaCompactSpace_iff_exists_compact_covering.mpr
    ⟨seed.original_exhaustion,seed.original_exhaustion.isCompact,seed.original_exhaustion.iUnion_eq'⟩
  let M := markImage (rawMotionAt O i) S.rawMarking
  let K_DS := (uniformShellCharts hcharts).1
  let DS : ∀ x : M.carrier, ShellLocalChart K_DS x := (uniformShellCharts hcharts).2
  let piece : CorneredPiece M.carrier := ⟨shellChartedSpace DS,shellIsManifold DS,shellInclusionSmooth DS,shellInclusionTangent DS⟩
  have hfaces := chamber_faceCharts O i S hnU C hcrossU hcrossL hrawU hrawL
  let DFL : ∀ a : M.lower, FaceLocalChart M.lower a := fun a => Classical.choice (hfaces.1 a)
  let DFU : ∀ a : M.upper, FaceLocalChart M.upper a := fun a => Classical.choice (hfaces.2.1 a)
  let DFS : ∀ a : M.side, FaceLocalChart M.side a := fun a => Classical.choice (hfaces.2.2 a)
  have hS_ne : M.side.Nonempty := chamber_side_nonempty O i S hnU
  obtain ⟨hL_ne,hU_ne⟩ := a3_marked_residents hS_ne
  have hdec := chamber_side_in_boxes O i S hnU hcrossU hcrossL
  have hlow_f := chamber_lowBand_faces O i S hnU hcrossU hrawU
  have hstays := chamber_side_flow_stays O i S hnU C hcrossU hcrossL hrawU hrawL
  have hside_all_stay : ∀ y ∈ M.side, ∀ t ∈ Icc (C.germ.height y - 1) (C.germ.height y), C.flow.flow (t,y) ∈ M.side := fun y hy t ht => by
    rw [hdec.2.2.2] at hy ⊢; rcases hy with h1 | h2
    · exact Or.inl (hstays.1 y h1 t ht).1
    · exact Or.inr (hstays.2 y h2 t ht).1
  -- 1. LOWER COLLAR via Ψ_neg := nativeFlow_reverse C.flow and ρ := C.germ.height
  have hlow_col : letI := shellChartedSpace DS; CollaredFace M.carrier {x | x.val ∈ M.lower} := by
    let Ψ := nativeFlow_reverse C.flow
    obtain ⟨ε0,hε0,G0,hG0o,hL_G0,hsm0,hstay0⟩ := nativeFlowFamily_smooth_tube Ψ M.lower_compact isOpen_interior
      (fun x hx => C.bdry_in_K (M.boundary_eq ▸ Or.inl (Or.inl hx)))
    obtain ⟨ε1,hε1,G1,hG1o,hL_G1,_,hstay1⟩ := Ψ.uniformConfinement M.lower_compact (hG0o.inter isOpen_interior)
      (fun x hx => ⟨hL_G0 hx,C.bdry_in_K (M.boundary_eq ▸ Or.inl (Or.inl hx))⟩)
    obtain ⟨ε2,hε2,hM_G1⟩ := pos_margin_on M.compact (hG1o.inter isOpen_interior) C.germ.smooth.continuous (r := 0) fun x hx => by
      have hr := C.germ.height_range x hx.1
      refine lt_of_le_of_ne hr.1 (Ne.symm fun h0 => hx.2 ⟨hL_G1 ((C.hlow_iff x hx.1).1 h0.symm),
        C.bdry_in_K (M.boundary_eq ▸ Or.inl (Or.inl ((C.hlow_iff x hx.1).1 h0.symm)))⟩)
    let ε := min (1/4 : ℝ) (min (min ε0 ε1) ε2)
    have hε : 0 < ε := lt_min (by norm_num) (lt_min (lt_min hε0 hε1) hε2)
    have hε_0 : ε ≤ ε0 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hε_1 : ε ≤ ε1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hε_2 : ε ≤ ε2 := (min_le_right _ _).trans (min_le_right _ _)
    have hε_q : ε ≤ 1/4 := min_le_left _ _
    let Ucol := G0 ∩ C.germ.height ⁻¹' Iio ε
    have hUcol : IsOpen Ucol := hG0o.inter (isOpen_Iio.preimage C.germ.smooth.continuous)
    refine collaredFace_of_flow DS M.lower_in hL_ne DFL C.germ.smooth Ψ hε hUcol
      (fun x hx => ⟨hL_G0 hx,by change C.germ.height x < ε; rw [C.germ.height_low x hx]; exact hε⟩)
      (hsm0.mono (Set.prod_mono (Ioo_subset_Ioo (by linarith) hε_0) inter_subset_left))
      (fun x hx => (C.germ.height_range x hx.1).1) (fun x hx => hx.2.2)
      (fun x hx => (C.hlow_iff x hx.1).symm) ?_ ?_
    · rintro x ⟨hxM,hxG0,hxh⟩
      have hhr := C.germ.height_range x hxM
      have hstayK : ∀ s ∈ Icc 0 (C.germ.height x), C.flow.flow (s,x) ∈ C.K_bdry := fun s hs => by
        have h1 := hstay0 ⟨show -s ∈ Icc (-ε0) ε0 from ⟨by linarith [hs.2,hxh,hε_0],by linarith [hs.1,hε0]⟩,hxG0⟩
        exact interior_subset h1
      have hht : ∀ s ∈ Icc 0 (C.germ.height x), C.germ.height (C.flow.flow (s,x)) = C.germ.height x - s := fun s hs => by
        have := nativeFlow_deriv_const C.flow C.germ.smooth C.hV_unit ⟨le_rfl,hhr.1⟩ hstayK s hs; linarith
      have hcar_T : C.flow.flow (C.germ.height x,x) ∈ M.carrier := by
        by_cases hxL : x ∈ M.lower
        · rw [C.germ.height_low x hxL,C.flow.zero]; exact hxM
        by_cases hxS : x ∈ M.side
        · exact M.side_in (hside_all_stay x hxS (C.germ.height x) ⟨by linarith [hhr.2],le_rfl⟩)
        · have hxInt : x ∈ interior M.carrier := by
            by_contra hni; have hb := hfr ⟨subset_closure hxM,hni⟩; rw [M.boundary_eq] at hb
            rcases hb with (hl | hs) | hu
            · exact hxL hl
            · exact hxS hs
            · have := C.germ.height_high x hu; linarith [hxh,hε_q]
          refine path_stays_in_closed M.compact.isClosed (nativeFlow_curve_smooth C.flow x).continuous hhr.1 (by rwa [C.flow.zero])
            (fun s hs hfs => ?_) (C.germ.height x) ⟨hhr.1,le_rfl⟩
          have hb := hfr hfs; rw [M.boundary_eq] at hb; have hhs' := hht s ⟨hs.1,hs.2.le⟩
          rcases hb with (hl | hsi) | hu
          · have := C.germ.height_low _ hl; linarith [hs.2]
          · have hback := hside_all_stay _ hsi (-s) ⟨by linarith [hxh,hε_q],by linarith [hs.1]⟩
            rw [← C.flow.add,neg_add_cancel,C.flow.zero] at hback; exact hxS hback
          · have := C.germ.height_high _ hu; linarith [hs.1,hxh,hε_q]
      change C.flow.flow (- -C.germ.height x,x) ∈ M.lower
      rw [neg_neg]; exact (C.hlow_iff _ hcar_T).1 (by rw [hht _ ⟨hhr.1,le_rfl⟩,sub_self])
    · intro a ha t ht
      have hstayG : ∀ s ∈ Icc 0 t, Ψ.flow (s,a) ∈ G0 ∩ interior C.K_bdry := fun s hs =>
        hstay1 ⟨⟨by linarith [hs.1,hε1],hs.2.trans (ht.2.le.trans hε_1)⟩,hL_G1 ha⟩
      have hrate : ∀ y ∈ C.K_bdry, mvfderiv nativeModel C.germ.height y (-C.V_nat y) = 1 := fun y hy => by
        rw [map_neg,C.hV_unit y hy,neg_neg]
      have hht : ∀ s ∈ Icc 0 t, C.germ.height (Ψ.flow (s,a)) = s := fun s hs => by
        have := nativeFlow_deriv_const Ψ C.germ.smooth hrate ⟨le_rfl,ht.1⟩ (fun u hu => interior_subset (hstayG u hu).2) s hs
        rw [C.germ.height_low a ha,zero_add,one_mul] at this; exact this
      have hcar_t : Ψ.flow (t,a) ∈ M.carrier := by
        rcases eq_or_lt_of_le ht.1 with rfl | htpos
        · rw [Ψ.zero]; exact M.lower_in ha
        by_cases haS : a ∈ M.side
        · exact M.side_in (hside_all_stay a haS (-t) ⟨by rw [C.germ.height_low a ha]; linarith [ht.2,hε_q],by rw [C.germ.height_low a ha]; linarith⟩)
        · obtain ⟨hcar_g,_⟩ := C.hlow_germ a ⟨ha,haS⟩
          have hcont : Continuous (fun s => Ψ.flow (s,a)) := (nativeFlow_curve_smooth Ψ a).continuous
          have hev : ∀ᶠ s in 𝓝 (0:ℝ), Ψ.flow (s,a) ∈ M.carrier ↔ 0 ≤ C.germ.height (Ψ.flow (s,a)) := by
            have := hcont.continuousAt.eventually (by rwa [Ψ.zero] : ∀ᶠ y in 𝓝 (Ψ.flow (0,a)), y ∈ M.carrier ↔ 0 ≤ C.germ.height y)
            exact this
          obtain ⟨r,hr,hbr⟩ := Metric.eventually_nhds_iff.1 hev
          let t1 := min (t / 2) (r / 2)
          have ht1_pos : 0 < t1 := lt_min (by positivity) (by positivity)
          have ht1_lt : t1 < t := (min_le_left _ _).trans_lt (by linarith)
          have ht1_int : Ψ.flow (t1,a) ∈ interior M.carrier := by
            have h1 : Ψ.flow (t1,a) ∈ M.carrier := (hbr (show dist t1 0 < r by
              rw [Real.dist_eq,sub_zero,abs_of_pos ht1_pos]; exact (min_le_right _ _).trans_lt (by linarith))).2
              (by rw [hht t1 ⟨ht1_pos.le,ht1_lt.le⟩]; exact ht1_pos.le)
            by_contra hni; have hb := hfr ⟨subset_closure h1,hni⟩; rw [M.boundary_eq] at hb
            have hh1 := hht t1 ⟨ht1_pos.le,ht1_lt.le⟩
            rcases hb with (hl | hsi) | hu
            · have := C.germ.height_low _ hl; linarith
            · have hback := hside_all_stay _ hsi t1 ⟨by linarith [ht1_lt,ht.2,hε_q],by linarith⟩
              change C.flow.flow (t1,C.flow.flow (-t1,a)) ∈ M.side at hback
              rw [← C.flow.add,add_neg_cancel,C.flow.zero] at hback; exact haS hback
            · have := C.germ.height_high _ hu; linarith [ht1_lt,ht.2,hε_q]
          refine path_stays_in_closed M.compact.isClosed hcont ht1_lt.le ht1_int (fun s hs hfs => ?_) t ⟨ht1_lt.le,le_rfl⟩
          have hb := hfr hfs; rw [M.boundary_eq] at hb
          have hhs := hht s ⟨ht1_pos.le.trans hs.1,hs.2.le⟩
          rcases hb with (hl | hsi) | hu
          · have := C.germ.height_low _ hl; linarith [ht1_pos,hs.1]
          · have hback := hside_all_stay _ hsi s ⟨by linarith [hs.2,ht.2,hε_q],by linarith⟩
            change C.flow.flow (s,C.flow.flow (-s,a)) ∈ M.side at hback
            rw [← C.flow.add,add_neg_cancel,C.flow.zero] at hback; exact haS hback
          · have := C.germ.height_high _ hu; linarith [hs.2,ht.2,hε_q]
      exact ⟨⟨hcar_t,(hstayG t ⟨ht.1,le_rfl⟩).1,by change C.germ.height (Ψ.flow (t,a)) < ε; rw [hht t ⟨ht.1,le_rfl⟩]; exact ht.2⟩,
        hht t ⟨ht.1,le_rfl⟩⟩
  -- 2. UPPER COLLAR via Ψ := C.flow and ρ := fun x => 1 - C.germ.height x
  have hupp_col : letI := shellChartedSpace DS; CollaredFace M.carrier {x | x.val ∈ M.upper} := by
    let ρU : W U → ℝ := fun x => 1 - C.germ.height x
    have hρU_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ ρU := contMDiff_const.sub C.germ.smooth
    obtain ⟨ε0,hε0,G0,hG0o,hU_G0,hsm0,hstay0⟩ := nativeFlowFamily_smooth_tube C.flow M.upper_compact isOpen_interior
      (fun x hx => C.bdry_in_K (M.boundary_eq ▸ Or.inr hx))
    obtain ⟨ε1,hε1,G1,hG1o,hU_G1,_,hstay1⟩ := C.flow.uniformConfinement M.upper_compact (hG0o.inter isOpen_interior)
      (fun x hx => ⟨hU_G0 hx,C.bdry_in_K (M.boundary_eq ▸ Or.inr hx)⟩)
    obtain ⟨ε2,hε2,hM_G1⟩ := pos_margin_on M.compact (hG1o.inter isOpen_interior) hρU_sm.continuous (r := 0) fun x hx => by
      have hr := C.germ.height_range x hx.1
      refine lt_of_le_of_ne (sub_nonneg.2 hr.2) (Ne.symm fun h0 => hx.2 ⟨hU_G1 ((C.hhigh_iff x hx.1).1 (by linarith)),
        C.bdry_in_K (M.boundary_eq ▸ Or.inr ((C.hhigh_iff x hx.1).1 (by linarith)))⟩)
    let ε := min (1/4 : ℝ) (min (min ε0 ε1) ε2)
    have hε : 0 < ε := lt_min (by norm_num) (lt_min (lt_min hε0 hε1) hε2)
    have hε_0 : ε ≤ ε0 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hε_1 : ε ≤ ε1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hε_q : ε ≤ 1/4 := min_le_left _ _
    let Ucol := G0 ∩ ρU ⁻¹' Iio ε
    have hUcol : IsOpen Ucol := hG0o.inter (isOpen_Iio.preimage hρU_sm.continuous)
    refine collaredFace_of_flow DS M.upper_in hU_ne DFU hρU_sm C.flow hε hUcol
      (fun x hx => ⟨hU_G0 hx,by change 1 - C.germ.height x < ε; rw [C.germ.height_high x hx,sub_self]; exact hε⟩)
      (hsm0.mono (Set.prod_mono (Ioo_subset_Ioo (by linarith) hε_0) inter_subset_left))
      (fun x hx => sub_nonneg.2 (C.germ.height_range x hx.1).2) (fun x hx => hx.2.2)
      (fun x hx => (C.hhigh_iff x hx.1).symm.trans (by constructor <;> intro h <;> linarith)) ?_ ?_
    · rintro x ⟨hxM,hxG0,hxh⟩
      have hhr := C.germ.height_range x hxM
      have hstayK : ∀ s ∈ Icc (C.germ.height x - 1) 0, C.flow.flow (s,x) ∈ C.K_bdry := fun s hs =>
        interior_subset (hstay0 ⟨⟨by linarith [hs.1,hxh,hε_0],by linarith [hs.2,hε0]⟩,hxG0⟩)
      have hht : ∀ s ∈ Icc (C.germ.height x - 1) 0, C.germ.height (C.flow.flow (s,x)) = C.germ.height x - s := fun s hs => by
        have := nativeFlow_deriv_const C.flow C.germ.smooth C.hV_unit ⟨by linarith [hhr.2],le_rfl⟩ hstayK s hs; linarith
      have hcar_T : C.flow.flow (C.germ.height x - 1,x) ∈ M.carrier := by
        by_cases hxU : x ∈ M.upper
        · rw [C.germ.height_high x hxU,sub_self,C.flow.zero]; exact hxM
        by_cases hxS : x ∈ M.side
        · exact M.side_in (hside_all_stay x hxS (C.germ.height x - 1) ⟨le_rfl,by linarith [hhr.2]⟩)
        · have hxInt : x ∈ interior M.carrier := by
            by_contra hni; have hb := hfr ⟨subset_closure hxM,hni⟩; rw [M.boundary_eq] at hb
            rcases hb with (hl | hs) | hu
            · have := C.germ.height_low x hl; linarith [hxh,hε_q]
            · exact hxS hs
            · exact hxU hu
          have hst := path_stays_in_closed M.compact.isClosed ((nativeFlow_curve_smooth C.flow x).continuous.comp continuous_neg)
            (show (0:ℝ) ≤ 1 - C.germ.height x by linarith [hhr.2]) (by simpa [C.flow.zero] using hxInt)
            (fun s hs hfs => ?_) (1 - C.germ.height x) ⟨by linarith [hhr.2],le_rfl⟩
          · simpa [neg_sub] using hst
          · have hb := hfr hfs; rw [M.boundary_eq] at hb; have hhs' := hht (-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
            rcases hb with (hl | hsi) | hu
            · have := C.germ.height_low _ hl; linarith [hs.1,hxh,hε_q]
            · have hback := hside_all_stay _ hsi s ⟨by linarith [hs.1],by linarith [hxh,hε_q]⟩
              rw [← C.flow.add,add_neg_cancel,C.flow.zero] at hback; exact hxS hback
            · have := C.germ.height_high _ hu; linarith [hs.2]
      have hneg : -ρU x = C.germ.height x - 1 := by dsimp only [ρU]; ring
      rw [hneg]; exact (C.hhigh_iff _ hcar_T).1 (by rw [hht _ ⟨le_rfl,by linarith [hhr.2]⟩]; ring)
    · intro a ha t ht
      have hstayG : ∀ s ∈ Icc 0 t, C.flow.flow (s,a) ∈ G0 ∩ interior C.K_bdry := fun s hs =>
        hstay1 ⟨⟨by linarith [hs.1,hε1],hs.2.trans (ht.2.le.trans hε_1)⟩,hU_G1 ha⟩
      have hht : ∀ s ∈ Icc 0 t, C.germ.height (C.flow.flow (s,a)) = 1 - s := fun s hs => by
        have := nativeFlow_deriv_const C.flow C.germ.smooth C.hV_unit ⟨le_rfl,ht.1⟩ (fun u hu => interior_subset (hstayG u hu).2) s hs
        rw [C.germ.height_high a ha] at this; linarith
      have hcar_t : C.flow.flow (t,a) ∈ M.carrier := by
        rcases eq_or_lt_of_le ht.1 with rfl | htpos
        · rw [C.flow.zero]; exact M.upper_in ha
        by_cases haS : a ∈ M.side
        · exact M.side_in (hside_all_stay a haS t ⟨by rw [C.germ.height_high a ha]; linarith,by rw [C.germ.height_high a ha]; linarith [ht.2,hε_q]⟩)
        · obtain ⟨hcar_g,_⟩ := C.hhigh_germ a ⟨ha,haS⟩
          have hcont : Continuous (fun s => C.flow.flow (s,a)) := (nativeFlow_curve_smooth C.flow a).continuous
          have hev : ∀ᶠ s in 𝓝 (0:ℝ), C.flow.flow (s,a) ∈ M.carrier ↔ C.germ.height (C.flow.flow (s,a)) ≤ 1 :=
            hcont.continuousAt.eventually (by rwa [C.flow.zero] : ∀ᶠ y in 𝓝 (C.flow.flow (0,a)), y ∈ M.carrier ↔ C.germ.height y ≤ 1)
          obtain ⟨r,hr,hbr⟩ := Metric.eventually_nhds_iff.1 hev
          let t1 := min (t / 2) (r / 2)
          have ht1_pos : 0 < t1 := lt_min (by positivity) (by positivity)
          have ht1_lt : t1 < t := (min_le_left _ _).trans_lt (by linarith)
          have ht1_int : C.flow.flow (t1,a) ∈ interior M.carrier := by
            have h1 : C.flow.flow (t1,a) ∈ M.carrier := (hbr (show dist t1 0 < r by
              rw [Real.dist_eq,sub_zero,abs_of_pos ht1_pos]; exact (min_le_right _ _).trans_lt (by linarith))).2
              (by rw [hht t1 ⟨ht1_pos.le,ht1_lt.le⟩]; linarith)
            by_contra hni; have hb := hfr ⟨subset_closure h1,hni⟩; rw [M.boundary_eq] at hb
            have hh1 := hht t1 ⟨ht1_pos.le,ht1_lt.le⟩
            rcases hb with (hl | hsi) | hu
            · have := C.germ.height_low _ hl; linarith [ht1_lt,ht.2,hε_q]
            · have hback := hside_all_stay _ hsi (-t1) ⟨by linarith,by linarith [ht1_lt,ht.2,hε_q]⟩
              rw [← C.flow.add,neg_add_cancel,C.flow.zero] at hback; exact haS hback
            · have := C.germ.height_high _ hu; linarith
          refine path_stays_in_closed M.compact.isClosed hcont ht1_lt.le ht1_int (fun s hs hfs => ?_) t ⟨ht1_lt.le,le_rfl⟩
          have hb := hfr hfs; rw [M.boundary_eq] at hb
          have hhs := hht s ⟨ht1_pos.le.trans hs.1,hs.2.le⟩
          rcases hb with (hl | hsi) | hu
          · have := C.germ.height_low _ hl; linarith [hs.2,ht.2,hε_q]
          · have hback := hside_all_stay _ hsi (-s) ⟨by linarith,by linarith [hs.2,ht.2,hε_q]⟩
            rw [← C.flow.add,neg_add_cancel,C.flow.zero] at hback; exact haS hback
          · have := C.germ.height_high _ hu; linarith [ht1_pos,hs.1]
      exact ⟨⟨hcar_t,(hstayG t ⟨ht.1,le_rfl⟩).1,by change 1 - C.germ.height (C.flow.flow (t,a)) < ε; rw [hht t ⟨ht.1,le_rfl⟩]; linarith [ht.2]⟩,
        by change 1 - C.germ.height (C.flow.flow (t,a)) = t; rw [hht t ⟨ht.1,le_rfl⟩]; ring⟩
  -- 3. SIDE COLLAR via bevelSideField + log(bevelHeightSum / r)
  have hside_col : letI := shellChartedSpace DS; CollaredFace M.carrier {x | x.val ∈ M.side} := by
    let j1 := (S.lowerEnd,S.upperCut); let B1 := chosenBox O i j1 hnU
    let S1 := (rawMotionAt O i).finish '' S.lowBand.mark.side
    let S2 := (rawMotionAt O i).finish '' S.highBand.mark.side
    have hS1_comp : IsCompact S1 := S.lowBand.mark.side_compact.image (finish_continuous (rawMotionAt O i))
    have hS2_comp : IsCompact S2 := S.highBand.mark.side_compact.image (finish_continuous (rawMotionAt O i))
    let sum1 : W U → ℝ := fun x => ridgeDepth O i j1.1 x - B1.depths.cut x
    have hsum1_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ sum1 := (ridgeDepth_smooth O i j1.1).sub B1.depths.smooth
    let U1p : Set (W U) := interior C.K_low ∩ sum1 ⁻¹' Ioi (B1.radius / 2)
    have hU1p : IsOpen U1p := isOpen_interior.inter (isOpen_Ioi.preimage hsum1_sm.continuous)
    have hS1_U1p : S1 ⊆ U1p := fun x hx => ⟨C.low_side_in_K hx,by
      change B1.radius / 2 < sum1 x; have := ((hlow_f x (hdec.1 hx)).2.1.1 (hdec.2.2.2 ▸ Or.inl hx)).2; linarith [B1.radius_pos]⟩
    obtain ⟨D1,hD1,hS1_D1,hD1_U1⟩ := exists_compact_between hS1_comp hU1p hS1_U1p
    obtain ⟨K1,hK1,hS1_K1,hK1_D1⟩ := exists_compact_between hS1_comp isOpen_interior hS1_D1
    obtain ⟨χ1,hχ1_sm,_,hχ1_one,hχ1_zero⟩ := smooth_cutoff_on_W seed hK1.isClosed isOpen_interior.isClosed_compl
      (disjoint_compl_right_iff_subset.2 hK1_D1)
    let ρ1 : W U → ℝ := fun x => if x ∈ D1 then χ1 x * Real.log (sum1 x / B1.radius) else 0
    have hρ1_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ ρ1 := fun x => by
      by_cases hx : x ∈ D1
      · have hpos : 0 < sum1 x / B1.radius := div_pos (by linarith [(hD1_U1 hx).2,B1.radius_pos]) B1.radius_pos
        have hsm : ContMDiffAt nativeModel 𝓘(ℝ) ∞ (fun w => χ1 w * Real.log (sum1 w / B1.radius)) x :=
          (hχ1_sm x).mul ((Real.contDiffAt_log hpos.ne').contMDiffAt.comp x ((hsum1_sm x).div_const _))
        refine hsm.congr_of_eventuallyEq (Filter.mem_of_superset (hU1p.mem_nhds (hD1_U1 hx)) fun w _ => ?_)
        dsimp only [ρ1]; split_ifs with hw
        · rfl
        · rw [hχ1_zero w (fun hi => hw (interior_subset hi)),zero_mul]
      · exact contMDiffAt_const.congr_of_eventuallyEq (Filter.mem_of_superset (hD1.isClosed.isOpen_compl.mem_nhds hx) fun w hw => by
          dsimp only [ρ1]; rw [if_neg hw])
    -- High-band side data (empty if ¬ 0 < cutIndex O i S.lowerCut)
    let U2p : Set (W U) := if hnL : 0 < cutIndex O i S.lowerCut then
      interior C.K_high ∩ (fun x => ridgeDepth O i (!S.lowerEnd) x + (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut x) ⁻¹'
        Ioi ((chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).radius / 2) else ∅
    have hU2p : IsOpen U2p := by
      dsimp only [U2p]; split_ifs with hnL
      · exact isOpen_interior.inter (isOpen_Ioi.preimage ((ridgeDepth_smooth O i (!S.lowerEnd)).add (chosenBox O i _ hnL).depths.smooth).continuous)
      · exact isOpen_empty
    have hS2_U2p : S2 ⊆ U2p := by
      dsimp only [U2p]; split_ifs with hnL
      · intro x hx; refine ⟨(C.K_high_pos hnL).1 hx,?_⟩
        have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
        have := ((hhf x (hdec.2.1 hnL hx)).2.1.1 (hdec.2.2.2 ▸ Or.inr hx)).2
        linarith [(chosenBox O i _ hnL).radius_pos]
      · rw [hdec.2.2.1 hnL]
    obtain ⟨D2,hD2,hS2_D2,hD2_U2⟩ := exists_compact_between hS2_comp hU2p hS2_U2p
    obtain ⟨K2,hK2,hS2_K2,hK2_D2⟩ := exists_compact_between hS2_comp isOpen_interior hS2_D2
    obtain ⟨χ2,hχ2_sm,_,hχ2_one,hχ2_zero⟩ := smooth_cutoff_on_W seed hK2.isClosed isOpen_interior.isClosed_compl
      (disjoint_compl_right_iff_subset.2 hK2_D2)
    let ρ2 : W U → ℝ := if hnL : 0 < cutIndex O i S.lowerCut then
      fun x => if x ∈ D2 then χ2 x * Real.log ((ridgeDepth O i (!S.lowerEnd) x + (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut x) /
        (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).radius) else 0 else fun _ => 0
    have hρ2_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ ρ2 := by
      dsimp only [ρ2]; split_ifs with hnL
      · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
        have hU2e : U2p = interior C.K_high ∩ (fun x => ridgeDepth O i (!S.lowerEnd) x + B2.depths.cut x) ⁻¹' Ioi (B2.radius / 2) := dif_pos hnL
        intro x; by_cases hx : x ∈ D2
        · have hxU : x ∈ interior C.K_high ∧ B2.radius / 2 < ridgeDepth O i (!S.lowerEnd) x + B2.depths.cut x := hU2e ▸ hD2_U2 hx
          have hpos : 0 < (ridgeDepth O i (!S.lowerEnd) x + B2.depths.cut x) / B2.radius := div_pos (by linarith [hxU.2,B2.radius_pos]) B2.radius_pos
          have hsm : ContMDiffAt nativeModel 𝓘(ℝ) ∞ (fun w => χ2 w * Real.log ((ridgeDepth O i (!S.lowerEnd) w + B2.depths.cut w) / B2.radius)) x :=
            (hχ2_sm x).mul ((Real.contDiffAt_log hpos.ne').contMDiffAt.comp x
              (((ridgeDepth_smooth O i (!S.lowerEnd) x).add (B2.depths.smooth x)).div_const _))
          refine hsm.congr_of_eventuallyEq (Filter.mem_of_superset (hU2p.mem_nhds (hD2_U2 hx)) fun w _ => ?_)
          split_ifs with hw
          · rfl
          · rw [hχ2_zero w (fun hi => hw (interior_subset hi)),zero_mul]
        · exact contMDiffAt_const.congr_of_eventuallyEq (Filter.mem_of_superset (hD2.isClosed.isOpen_compl.mem_nhds hx) fun w hw => by rw [if_neg hw])
      · exact contMDiff_const
    have hdisD : Disjoint D1 D2 := C.K_high_disjoint.mono
      (fun x hx => interior_subset (hD1_U1 hx).1)
      (fun x hx => by
        by_cases hnL : 0 < cutIndex O i S.lowerCut
        · have hU2e : U2p = _ := dif_pos hnL; exact interior_subset (hU2e ▸ hD2_U2 hx).1
        · have hU2e : U2p = ∅ := dif_neg hnL; exact (hU2e ▸ hD2_U2 hx).elim)
    let ρS : W U → ℝ := fun x => ρ1 x + ρ2 x
    have hρS_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ ρS := hρ1_sm.add hρ2_sm
    -- Glue W_side matching bevelSideField B1 on K1 and bevelSideField B2 on K2, supported in D1 ∪ D2
    let W2 : NativeField U := if hnL : 0 < cutIndex O i S.lowerCut then bevelSideField (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL) else fun _ => 0
    have hW2_sm : ContMDiff nativeModel nativeModel.tangent ∞ (fun x => (⟨x,W2 x⟩ : TangentBundle nativeModel (W U))) := by
      dsimp only [W2]; split_ifs with hnL; exact bevelSideField_smooth _; exact contMDiff_zeroSection ℝ (TangentSpace nativeModel)
    let Ts (x : W U) : Set (TangentSpace nativeModel x) :=
      if x ∈ K1 then {bevelSideField B1 x}
      else if x ∈ K2 then {W2 x}
      else if x ∈ interior D1 ∪ interior D2 then univ
      else {0}
    have hconvS (x : W U) : Convex ℝ (Ts x) := by
      by_cases h1 : x ∈ K1; · simp [Ts,h1]
      by_cases h2 : x ∈ K2; · simp [Ts,h1,h2]
      by_cases h3 : x ∈ interior D1 ∪ interior D2; · simp [Ts,h1,h2,h3,convex_univ]
      · simp [Ts,h1,h2,h3]
    have hlocS (x : W U) : ∃ J ∈ 𝓝 x, ∃ L : NativeField U,
        ContMDiffOn nativeModel nativeModel.tangent ∞ (fun y => (⟨y,L y⟩ : TangentBundle nativeModel (W U))) J ∧
        ∀ y ∈ J, L y ∈ Ts y := by
      by_cases h1 : x ∈ K1
      · refine ⟨interior D1 ∩ K2ᶜ,inter_mem (isOpen_interior.mem_nhds (hK1_D1 h1))
          (hK2.isClosed.isOpen_compl.mem_nhds (disjoint_left.1 hdisD (interior_subset (hK1_D1 h1)) ∘ (hK2_D2.trans interior_subset))),
          bevelSideField B1,(bevelSideField_smooth B1).contMDiffOn,fun y hy => ?_⟩
        by_cases hy1 : y ∈ K1; · simp [Ts,hy1]
        · simp [Ts,hy1,hy.2,Or.inl hy.1]
      by_cases h2 : x ∈ K2
      · refine ⟨interior D2 ∩ K1ᶜ,inter_mem (isOpen_interior.mem_nhds (hK2_D2 h2))
          (hK1.isClosed.isOpen_compl.mem_nhds (disjoint_right.1 hdisD (interior_subset (hK2_D2 h2)) ∘ (hK1_D1.trans interior_subset))),
          W2,hW2_sm.contMDiffOn,fun y hy => ?_⟩
        by_cases hy2 : y ∈ K2; · simp [Ts,hy.2,hy2]
        · simp [Ts,hy.2,hy2,Or.inr hy.1]
      · refine ⟨(K1 ∪ K2)ᶜ,(hK1.isClosed.union hK2.isClosed).isOpen_compl.mem_nhds (fun h => h.elim h1 h2),
          fun _ => 0,(contMDiff_zeroSection ℝ (TangentSpace nativeModel)).contMDiffOn,fun y hy => ?_⟩
        have hy1 : y ∉ K1 := fun h => hy (Or.inl h); have hy2 : y ∉ K2 := fun h => hy (Or.inr h)
        by_cases hy3 : y ∈ interior D1 ∪ interior D2 <;> simp [Ts,hy1,hy2,hy3]
    obtain ⟨sW,hsW⟩ := exists_contMDiffSection_forall_mem_convex_of_local
      (I := nativeModel) (n := (⊤ : ℕ∞)) (F_fiber := ShellE) (TangentSpace nativeModel) Ts hconvS hlocS
    let Wside : NativeField U := fun x => sW x
    have hW_supp : tsupport Wside ⊆ D1 ∪ D2 := closure_minimal (fun x hx => by
      by_contra hxd
      have h1 : x ∉ K1 := fun h => hxd (Or.inl (interior_subset (hK1_D1 h)))
      have h2 : x ∉ K2 := fun h => hxd (Or.inr (interior_subset (hK2_D2 h)))
      have h3 : x ∉ interior D1 ∪ interior D2 := fun h => hxd (h.imp interior_subset interior_subset)
      exact hx (by simpa [Wside,Ts,h1,h2,h3] using hsW x)) (hD1.isClosed.union hD2.isClosed)
    have hW_comp : IsCompact (tsupport Wside) := (hD1.union hD2).of_isClosed_subset isClosed_closure hW_supp
    have hW_away : Disjoint (tsupport Wside) (cylinderBoundary U) := disjoint_left.2 fun x hx hb => by
      rcases hW_supp hx with h1 | h2
      · exact mark_free_off_physical O i (C.K_bdry_free (C.K_low_in_bdry (interior_subset (hD1_U1 h1).1))) hb
      · by_cases hnL : 0 < cutIndex O i S.lowerCut
        · have hU2e : U2p = _ := dif_pos hnL
          exact mark_free_off_physical O i (C.K_bdry_free (C.K_high_in_bdry (interior_subset (hU2e ▸ hD2_U2 h2).1))) hb
        · have hU2e : U2p = ∅ := dif_neg hnL; exact (hU2e ▸ hD2_U2 h2).elim
    obtain ⟨Ψs⟩ := nativeFlowFamily_exists Wside sW.contMDiff hW_comp hW_away
    have hW_on1 : ∀ x ∈ K1, Wside x = bevelSideField B1 x := fun x hx => by simpa [Wside,Ts,hx] using hsW x
    have hW_on2 : ∀ x ∈ K2, Wside x = W2 x := fun x hx => by
      have hn1 : x ∉ K1 := fun h => disjoint_left.1 hdisD (interior_subset (hK1_D1 h)) (interior_subset (hK2_D2 hx))
      simpa [Wside,Ts,hn1,hx] using hsW x
    -- Smooth flow tube around M.side inside interior K1 ∪ interior K2
    have hS_in_K : M.side ⊆ interior K1 ∪ interior K2 := by rw [hdec.2.2.2]; exact union_subset_union hS1_K1 hS2_K2
    obtain ⟨ε0,hε0,G0,hG0o,hS_G0,hsm0,hstay0⟩ := nativeFlowFamily_smooth_tube Ψs M.side_compact
      (isOpen_interior.union isOpen_interior) hS_in_K
    obtain ⟨ε1,hε1,G1,hG1o,hS_G1,_,hstay1⟩ := Ψs.uniformConfinement M.side_compact
      (hG0o.inter (isOpen_interior.union isOpen_interior)) (fun x hx => ⟨hS_G0 hx,hS_in_K hx⟩)
    let ε := min ε0 ε1
    have hε : 0 < ε := lt_min hε0 hε1
    let Ucol := G0 ∩ (interior K1 ∪ interior K2) ∩ ρS ⁻¹' Iio ε
    have hUcol : IsOpen Ucol := (hG0o.inter (isOpen_interior.union isOpen_interior)).inter (isOpen_Iio.preimage hρS_sm.continuous)
    have hρS_on1 (x : W U) (hx : x ∈ K1) : ρS x = Real.log (sum1 x / B1.radius) := by
      have hn2 : x ∉ D2 := disjoint_left.1 hdisD (interior_subset (hK1_D1 hx))
      have h2 : ρ2 x = 0 := by dsimp only [ρ2]; split_ifs <;> simp [hn2]
      dsimp only [ρS,ρ1]; rw [if_pos (interior_subset (hK1_D1 hx)),hχ1_one x hx,one_mul,h2,add_zero]
    have hρS_on2 (hnL : 0 < cutIndex O i S.lowerCut) (x : W U) (hx : x ∈ K2) :
        ρS x = Real.log ((ridgeDepth O i (!S.lowerEnd) x + (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut x) /
          (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).radius) := by
      have hn1 : x ∉ D1 := disjoint_right.1 hdisD (interior_subset (hK2_D2 hx))
      have h1 : ρ1 x = 0 := by dsimp only [ρ1]; rw [if_neg hn1]
      dsimp only [ρS,ρ2]; rw [dif_pos hnL,if_pos (interior_subset (hK2_D2 hx)),hχ2_one x hx,one_mul,h1,zero_add]
    have hstay_K1 (x : W U) (hxG0 : x ∈ G0) (hx1 : x ∈ interior K1) {a b : ℝ} (h0 : (0:ℝ) ∈ Icc a b)
        (hab : Icc a b ⊆ Icc (-ε0) ε0) : ∀ s ∈ Icc a b, Ψs.flow (s,x) ∈ interior K1 := by
      have hcont : Continuous (fun s => Ψs.flow (s,x)) := (nativeFlow_curve_smooth Ψs x).continuous
      have hcov : Icc a b ⊆ (fun s => Ψs.flow (s,x)) ⁻¹' interior K1 ∪ (fun s => Ψs.flow (s,x)) ⁻¹' interior K2 := fun s hs =>
        hstay0 ⟨hab hs,hxG0⟩
      rcases isPreconnected_Icc.subset_or_subset (isOpen_interior.preimage hcont) (isOpen_interior.preimage hcont)
        (disjoint_left.2 fun s h1 h2 => disjoint_left.1 hdisD (interior_subset (hK1_D1 (interior_subset h1)))
          (interior_subset (hK2_D2 (interior_subset h2)))) hcov with h1 | h2
      · exact h1
      · exfalso; have := h2 h0; rw [Ψs.zero] at this
        exact disjoint_left.1 hdisD (interior_subset (hK1_D1 (interior_subset hx1))) (interior_subset (hK2_D2 (interior_subset this)))
    have hstay_K2 (x : W U) (hxG0 : x ∈ G0) (hx2 : x ∈ interior K2) {a b : ℝ} (h0 : (0:ℝ) ∈ Icc a b)
        (hab : Icc a b ⊆ Icc (-ε0) ε0) : ∀ s ∈ Icc a b, Ψs.flow (s,x) ∈ interior K2 := by
      have hcont : Continuous (fun s => Ψs.flow (s,x)) := (nativeFlow_curve_smooth Ψs x).continuous
      have hcov : Icc a b ⊆ (fun s => Ψs.flow (s,x)) ⁻¹' interior K1 ∪ (fun s => Ψs.flow (s,x)) ⁻¹' interior K2 := fun s hs =>
        hstay0 ⟨hab hs,hxG0⟩
      rcases isPreconnected_Icc.subset_or_subset (isOpen_interior.preimage hcont) (isOpen_interior.preimage hcont)
        (disjoint_left.2 fun s h1 h2 => disjoint_left.1 hdisD (interior_subset (hK1_D1 (interior_subset h1)))
          (interior_subset (hK2_D2 (interior_subset h2)))) hcov with h1 | h2
      · exfalso; have := h1 h0; rw [Ψs.zero] at this
        exact disjoint_left.1 hdisD (interior_subset (hK1_D1 (interior_subset this))) (interior_subset (hK2_D2 (interior_subset hx2)))
      · exact h2
    refine collaredFace_of_flow DS M.side_in hS_ne DFS hρS_sm Ψs hε hUcol
      (fun x hx => ⟨⟨hS_G0 hx,hS_in_K hx⟩,by
        change ρS x < ε
        rcases (hdec.2.2.2 ▸ hx : x ∈ S1 ∪ S2) with h1 | h2
        · rw [hρS_on1 x (interior_subset (hS1_K1 h1)),((hlow_f x (hdec.1 h1)).2.1.1 hx).2,div_self B1.radius_pos.ne',Real.log_one]; exact hε
        · by_cases hnL : 0 < cutIndex O i S.lowerCut
          · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
            have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
            rw [hρS_on2 hnL x (interior_subset (hS2_K2 h2)),((hhf x (hdec.2.1 hnL h2)).2.1.1 hx).2,div_self B2.radius_pos.ne',Real.log_one]; exact hε
          · rw [hdec.2.2.1 hnL] at h2; exact h2.elim⟩)
      (hsm0.mono (Set.prod_mono (Ioo_subset_Ioo (by linarith [min_le_left ε0 ε1]) (min_le_left _ _)) (inter_subset_left.trans inter_subset_left)))
      ?_ (fun x hx => hx.2.2) ?_ ?_ ?_
    · rintro x ⟨hxM,⟨_,hk1 | hk2⟩,_⟩
      · rw [hρS_on1 x (interior_subset hk1)]
        have hcar := (hlow_f x (C.K_low_in_box (interior_subset (hD1_U1 (interior_subset (hK1_D1 (interior_subset hk1)))).1))).1.1 hxM
        exact Real.log_nonneg ((one_le_div B1.radius_pos).2 hcar.2.2)
      · by_cases hnL : 0 < cutIndex O i S.lowerCut
        · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
          have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
          have hU2e : U2p = _ := dif_pos hnL
          have hbox := (C.K_high_pos hnL).2.1 (interior_subset (hU2e ▸ hD2_U2 (interior_subset (hK2_D2 (interior_subset hk2)))).1)
          rw [hρS_on2 hnL x (interior_subset hk2)]
          exact Real.log_nonneg ((one_le_div B2.radius_pos).2 ((hhf x hbox).1.1 hxM).2.2)
        · have hU2e : U2p = ∅ := dif_neg hnL; exact (hU2e ▸ hD2_U2 (interior_subset (hK2_D2 (interior_subset hk2)))).elim
    · rintro x ⟨hxM,⟨_,hk1 | hk2⟩,_⟩
      · have hbox := C.K_low_in_box (interior_subset (hD1_U1 (interior_subset (hK1_D1 (interior_subset hk1)))).1)
        rw [hρS_on1 x (interior_subset hk1),(hlow_f x hbox).2.1,and_iff_right hxM]
        have hpos : 0 < sum1 x / B1.radius := div_pos (by linarith [((hlow_f x hbox).1.1 hxM).2.2,B1.radius_pos]) B1.radius_pos
        rw [Real.log_eq_zero]
        exact ⟨fun heq => Or.inr (Or.inl (by rw [heq,div_self B1.radius_pos.ne'])),fun h => by
          rcases h with h0 | h1 | hm
          · linarith
          · exact (div_eq_one_iff_eq B1.radius_pos.ne').1 h1
          · linarith⟩
      · by_cases hnL : 0 < cutIndex O i S.lowerCut
        · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
          have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
          have hU2e : U2p = _ := dif_pos hnL
          have hbox := (C.K_high_pos hnL).2.1 (interior_subset (hU2e ▸ hD2_U2 (interior_subset (hK2_D2 (interior_subset hk2)))).1)
          rw [hρS_on2 hnL x (interior_subset hk2),(hhf x hbox).2.1,and_iff_right hxM]
          have hpos : 0 < (ridgeDepth O i (!S.lowerEnd) x + B2.depths.cut x) / B2.radius :=
            div_pos (by linarith [((hhf x hbox).1.1 hxM).2.2,B2.radius_pos]) B2.radius_pos
          rw [Real.log_eq_zero]
          exact ⟨fun heq => Or.inr (Or.inl (by rw [heq,div_self B2.radius_pos.ne'])),fun h => by
            rcases h with h0 | h1 | hm
            · linarith
            · exact (div_eq_one_iff_eq B2.radius_pos.ne').1 h1
            · linarith⟩
        · have hU2e : U2p = ∅ := dif_neg hnL; exact (hU2e ▸ hD2_U2 (interior_subset (hK2_D2 (interior_subset hk2)))).elim
    · rintro x ⟨hxM,⟨hxG0,hk1 | hk2⟩,hρlt⟩
      · have hbox := C.K_low_in_box (interior_subset (hD1_U1 (interior_subset (hK1_D1 (interior_subset hk1)))).1)
        have hcar := (hlow_f x hbox).1.1 hxM
        have hρe := hρS_on1 x (interior_subset hk1)
        have hρnn : 0 ≤ ρS x := by rw [hρe]; exact Real.log_nonneg ((one_le_div B1.radius_pos).2 hcar.2.2)
        have hst : ∀ s ∈ Icc (-ρS x) 0, Ψs.flow (s,x) ∈ K1 := fun s hs =>
          interior_subset (hstay_K1 x hxG0 hk1 ⟨by linarith,le_rfl⟩ (fun u hu => ⟨by linarith [hu.1,hρlt,min_le_left ε0 ε1],by linarith [hu.2,hε0]⟩) s hs)
        have hdf : ∀ y ∈ K1, mvfderiv nativeModel B1.depths.cut y (Wside y) = B1.depths.cut y := fun y hy => by
          rw [hW_on1 y hy]; exact (bevelSideField_derivs B1 true (actualRidgeBox_region_sub B1 (C.K_low_in_box (interior_subset (hD1_U1 (interior_subset (hK1_D1 hy))).1)))).1
        have hdg : ∀ y ∈ K1, mvfderiv nativeModel (ridgeDepth O i j1.1) y (Wside y) = ridgeDepth O i j1.1 y := fun y hy => by
          rw [hW_on1 y hy]; exact (bevelSideField_derivs B1 true (actualRidgeBox_region_sub B1 (C.K_low_in_box (interior_subset (hD1_U1 (interior_subset (hK1_D1 hy))).1)))).2.1
        have hf_t := nativeFlow_deriv_linear Ψs B1.depths.smooth hdf ⟨by linarith,le_rfl⟩ hst (-ρS x) ⟨le_rfl,by linarith⟩
        have hg_t := nativeFlow_deriv_linear Ψs (ridgeDepth_smooth O i j1.1) hdg ⟨by linarith,le_rfl⟩ hst (-ρS x) ⟨le_rfl,by linarith⟩
        have hbox_t := C.K_low_in_box (interior_subset (hD1_U1 (interior_subset (hK1_D1 (hst (-ρS x) ⟨le_rfl,by linarith⟩)))).1)
        have hexp : Real.exp (-ρS x) = B1.radius / sum1 x := by
          rw [hρe,Real.exp_neg,Real.exp_log (div_pos (by linarith [hcar.2.2,B1.radius_pos]) B1.radius_pos),inv_div]
        have hsum_t : ridgeDepth O i j1.1 (Ψs.flow (-ρS x,x)) - B1.depths.cut (Ψs.flow (-ρS x,x)) = B1.radius := by
          rw [hg_t,hf_t,← mul_sub,hexp]; change (B1.radius / sum1 x) * sum1 x = B1.radius
          exact div_mul_cancel₀ _ (by linarith [hcar.2.2,B1.radius_pos])
        exact (hlow_f _ hbox_t).2.1.2 ⟨(hlow_f _ hbox_t).1.2 ⟨by rw [hg_t]; positivity [hcar.1],
          by rw [hf_t]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcar.2.1,hsum_t.ge⟩,hsum_t⟩
      · by_cases hnL : 0 < cutIndex O i S.lowerCut
        · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
          have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
          have hU2e : U2p = _ := dif_pos hnL
          have hbox := (C.K_high_pos hnL).2.1 (interior_subset (hU2e ▸ hD2_U2 (interior_subset (hK2_D2 (interior_subset hk2)))).1)
          have hcar := (hhf x hbox).1.1 hxM
          have hρe := hρS_on2 hnL x (interior_subset hk2)
          have hρnn : 0 ≤ ρS x := by rw [hρe]; exact Real.log_nonneg ((one_le_div B2.radius_pos).2 hcar.2.2)
          have hst : ∀ s ∈ Icc (-ρS x) 0, Ψs.flow (s,x) ∈ K2 := fun s hs =>
            interior_subset (hstay_K2 x hxG0 hk2 ⟨by linarith,le_rfl⟩ (fun u hu => ⟨by linarith [hu.1,hρlt,min_le_left ε0 ε1],by linarith [hu.2,hε0]⟩) s hs)
          have hdf : ∀ y ∈ K2, mvfderiv nativeModel B2.depths.cut y (Wside y) = B2.depths.cut y := fun y hy => by
            rw [hW_on2 y hy]; have hWe : W2 y = bevelSideField B2 y := by dsimp only [W2]; rw [dif_pos hnL]
            rw [hWe]; exact (bevelSideField_derivs B2 false (actualRidgeBox_region_sub B2 ((C.K_high_pos hnL).2.1 (interior_subset (hU2e ▸ hD2_U2 (interior_subset (hK2_D2 hy))).1)))).1
          have hdg : ∀ y ∈ K2, mvfderiv nativeModel (ridgeDepth O i (!S.lowerEnd)) y (Wside y) = ridgeDepth O i (!S.lowerEnd) y := fun y hy => by
            rw [hW_on2 y hy]; have hWe : W2 y = bevelSideField B2 y := by dsimp only [W2]; rw [dif_pos hnL]
            rw [hWe]; exact (bevelSideField_derivs B2 false (actualRidgeBox_region_sub B2 ((C.K_high_pos hnL).2.1 (interior_subset (hU2e ▸ hD2_U2 (interior_subset (hK2_D2 hy))).1)))).2.1
          have hf_t := nativeFlow_deriv_linear Ψs B2.depths.smooth hdf ⟨by linarith,le_rfl⟩ hst (-ρS x) ⟨le_rfl,by linarith⟩
          have hg_t := nativeFlow_deriv_linear Ψs (ridgeDepth_smooth O i (!S.lowerEnd)) hdg ⟨by linarith,le_rfl⟩ hst (-ρS x) ⟨le_rfl,by linarith⟩
          have hbox_t := (C.K_high_pos hnL).2.1 (interior_subset (hU2e ▸ hD2_U2 (interior_subset (hK2_D2 (hst (-ρS x) ⟨le_rfl,by linarith⟩)))).1)
          have hexp : Real.exp (-ρS x) = B2.radius / (ridgeDepth O i (!S.lowerEnd) x + B2.depths.cut x) := by
            rw [hρe,Real.exp_neg,Real.exp_log (div_pos (by linarith [hcar.2.2,B2.radius_pos]) B2.radius_pos),inv_div]
          have hsum_t : ridgeDepth O i (!S.lowerEnd) (Ψs.flow (-ρS x,x)) + B2.depths.cut (Ψs.flow (-ρS x,x)) = B2.radius := by
            rw [hg_t,hf_t,← mul_add,hexp]; exact div_mul_cancel₀ _ (by linarith [hcar.2.2,B2.radius_pos])
          exact (hhf _ hbox_t).2.1.2 ⟨(hhf _ hbox_t).1.2 ⟨by rw [hg_t]; positivity [hcar.1],by rw [hf_t]; positivity [hcar.2.1],hsum_t.ge⟩,hsum_t⟩
        · have hU2e : U2p = ∅ := dif_neg hnL; exact (hU2e ▸ hD2_U2 (interior_subset (hK2_D2 (interior_subset hk2)))).elim
    · intro a ha t ht
      have hst_G := hstay1 ⟨⟨by linarith [ht.1,hε1],ht.2.le.trans (min_le_right ε0 ε1)⟩,hS_G1 ha⟩
      rcases (hdec.2.2.2 ▸ ha : a ∈ S1 ∪ S2) with h1 | h2
      · have hcar := (hlow_f a (hdec.1 h1)).1.1 (M.side_in ha)
        have hsum_a : sum1 a = B1.radius := ((hlow_f a (hdec.1 h1)).2.1.1 ha).2
        have hst : ∀ s ∈ Icc 0 t, Ψs.flow (s,a) ∈ K1 := fun s hs =>
          interior_subset (hstay_K1 a (hS_G0 ha) (hS1_K1 h1) ⟨le_rfl,ht.1⟩ (fun u hu => ⟨by linarith [hu.1,hε0],hu.2.trans (ht.2.le.trans (min_le_left _ _))⟩) s hs)
        have hdf : ∀ y ∈ K1, mvfderiv nativeModel B1.depths.cut y (Wside y) = B1.depths.cut y := fun y hy => by
          rw [hW_on1 y hy]; exact (bevelSideField_derivs B1 true (actualRidgeBox_region_sub B1 (C.K_low_in_box (interior_subset (hD1_U1 (interior_subset (hK1_D1 hy))).1)))).1
        have hdg : ∀ y ∈ K1, mvfderiv nativeModel (ridgeDepth O i j1.1) y (Wside y) = ridgeDepth O i j1.1 y := fun y hy => by
          rw [hW_on1 y hy]; exact (bevelSideField_derivs B1 true (actualRidgeBox_region_sub B1 (C.K_low_in_box (interior_subset (hD1_U1 (interior_subset (hK1_D1 hy))).1)))).2.1
        have hf_t := nativeFlow_deriv_linear Ψs B1.depths.smooth hdf ⟨le_rfl,ht.1⟩ hst t ⟨ht.1,le_rfl⟩
        have hg_t := nativeFlow_deriv_linear Ψs (ridgeDepth_smooth O i j1.1) hdg ⟨le_rfl,ht.1⟩ hst t ⟨ht.1,le_rfl⟩
        have hsum_t : sum1 (Ψs.flow (t,a)) = Real.exp t * B1.radius := by
          dsimp only [sum1]; rw [hg_t,hf_t,← mul_sub]; exact congrArg (Real.exp t * ·) hsum_a
        have hρ_t : ρS (Ψs.flow (t,a)) = t := by
          rw [hρS_on1 _ (hst t ⟨ht.1,le_rfl⟩),hsum_t,mul_div_cancel_right₀ _ B1.radius_pos.ne',Real.log_exp]
        have hbox_t := C.K_low_in_box (interior_subset (hD1_U1 (interior_subset (hK1_D1 (hst t ⟨ht.1,le_rfl⟩)))).1)
        have hcar_t : Ψs.flow (t,a) ∈ M.carrier := (hlow_f _ hbox_t).1.2 ⟨by rw [hg_t]; positivity [hcar.1],
          by rw [hf_t]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcar.2.1,
          by change B1.radius ≤ sum1 _; rw [hsum_t]; exact le_mul_of_one_le_left B1.radius_pos.le (Real.one_le_exp ht.1)⟩
        exact ⟨⟨hcar_t,⟨hst_G.1,hst_G.2⟩,by change ρS _ < ε; rw [hρ_t]; exact ht.2⟩,hρ_t⟩
      · by_cases hnL : 0 < cutIndex O i S.lowerCut
        · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
          have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
          have hU2e : U2p = _ := dif_pos hnL
          have hcar := (hhf a (hdec.2.1 hnL h2)).1.1 (M.side_in ha)
          have hsum_a : ridgeDepth O i (!S.lowerEnd) a + B2.depths.cut a = B2.radius := ((hhf a (hdec.2.1 hnL h2)).2.1.1 ha).2
          have hst : ∀ s ∈ Icc 0 t, Ψs.flow (s,a) ∈ K2 := fun s hs =>
            interior_subset (hstay_K2 a (hS_G0 ha) (hS2_K2 h2) ⟨le_rfl,ht.1⟩ (fun u hu => ⟨by linarith [hu.1,hε0],hu.2.trans (ht.2.le.trans (min_le_left _ _))⟩) s hs)
          have hdf : ∀ y ∈ K2, mvfderiv nativeModel B2.depths.cut y (Wside y) = B2.depths.cut y := fun y hy => by
            rw [hW_on2 y hy]; have hWe : W2 y = bevelSideField B2 y := by dsimp only [W2]; rw [dif_pos hnL]
            rw [hWe]; exact (bevelSideField_derivs B2 false (actualRidgeBox_region_sub B2 ((C.K_high_pos hnL).2.1 (interior_subset (hU2e ▸ hD2_U2 (interior_subset (hK2_D2 hy))).1)))).1
          have hdg : ∀ y ∈ K2, mvfderiv nativeModel (ridgeDepth O i (!S.lowerEnd)) y (Wside y) = ridgeDepth O i (!S.lowerEnd) y := fun y hy => by
            rw [hW_on2 y hy]; have hWe : W2 y = bevelSideField B2 y := by dsimp only [W2]; rw [dif_pos hnL]
            rw [hWe]; exact (bevelSideField_derivs B2 false (actualRidgeBox_region_sub B2 ((C.K_high_pos hnL).2.1 (interior_subset (hU2e ▸ hD2_U2 (interior_subset (hK2_D2 hy))).1)))).2.1
          have hf_t := nativeFlow_deriv_linear Ψs B2.depths.smooth hdf ⟨le_rfl,ht.1⟩ hst t ⟨ht.1,le_rfl⟩
          have hg_t := nativeFlow_deriv_linear Ψs (ridgeDepth_smooth O i (!S.lowerEnd)) hdg ⟨le_rfl,ht.1⟩ hst t ⟨ht.1,le_rfl⟩
          have hsum_t : ridgeDepth O i (!S.lowerEnd) (Ψs.flow (t,a)) + B2.depths.cut (Ψs.flow (t,a)) = Real.exp t * B2.radius := by
            rw [hg_t,hf_t,← mul_add,hsum_a]
          have hρ_t : ρS (Ψs.flow (t,a)) = t := by
            rw [hρS_on2 hnL _ (hst t ⟨ht.1,le_rfl⟩),hsum_t,mul_div_cancel_right₀ _ B2.radius_pos.ne',Real.log_exp]
          have hbox_t := (C.K_high_pos hnL).2.1 (interior_subset (hU2e ▸ hD2_U2 (interior_subset (hK2_D2 (hst t ⟨ht.1,le_rfl⟩)))).1)
          have hcar_t : Ψs.flow (t,a) ∈ M.carrier := (hhf _ hbox_t).1.2 ⟨by rw [hg_t]; positivity [hcar.1],
            by rw [hf_t]; positivity [hcar.2.1],by rw [hsum_t]; exact le_mul_of_one_le_left B2.radius_pos.le (Real.one_le_exp ht.1)⟩
          exact ⟨⟨hcar_t,⟨hst_G.1,hst_G.2⟩,by change ρS _ < ε; rw [hρ_t]; exact ht.2⟩,hρ_t⟩
        · rw [hdec.2.2.1 hnL] at h2; exact h2.elim
  exact ⟨⟨piece,hlow_col,hupp_col,hside_col,C.germ,B⟩⟩

theorem yChamber_collarData_exists (O : AnchoredOutput seed) (i : ℕ) :
    Nonempty (ComponentCollarData (yChamber O i)) := by
  obtain ⟨C⟩ := yChamber_flowData O i
  obtain ⟨B⟩ := chamber_protectedBands_exists O i (ySpec O i) (ySpec_upperCut_pos O i) C
    (yChamber_frontier O i) (ySpec_bevel_cross O i).1 (fun _ => (ySpec_bevel_cross O i).2)
    (fun y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).1)
    (fun _ y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).1)
  exact chamber_collarData_exists O i (ySpec O i) (ySpec_upperCut_pos O i) C B
    (yChamber_hasMarkChart O i) (yChamber_frontier O i) (ySpec_bevel_cross O i).1
    (fun _ => (ySpec_bevel_cross O i).2)
    (fun y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).1)
    (fun _ y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).1)

theorem qChamber_collarData_exists (O : AnchoredOutput seed) (i : ℕ) :
    Nonempty (ComponentCollarData (qChamber O i)) := by
  obtain ⟨C⟩ := qChamber_flowData O i
  obtain ⟨B⟩ := chamber_protectedBands_exists O i (qSpec O i) (qSpec_upperCut_pos O i) C
    (qChamber_frontier O i) (qSpec_bevel_cross O i).1 (fun _ => (qSpec_bevel_cross O i).2)
    (fun y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).2.1)
    (fun _ y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).2.1)
  exact chamber_collarData_exists O i (qSpec O i) (qSpec_upperCut_pos O i) C B
    (qChamber_hasMarkChart O i) (qChamber_frontier O i) (qSpec_bevel_cross O i).1
    (fun _ => (qSpec_bevel_cross O i).2)
    (fun y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).2.1)
    (fun _ y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).2.1)

end Poincare4D.H2N
