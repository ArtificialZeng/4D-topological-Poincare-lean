import H2NSlabRolesR2
import H2NChamberBandsR2
import H2NChamberSideCollarR2

/-! End `CollaredFace`s (`lower`, `upper`), complete `ComponentCollarData` on both pushed
raw chambers (`T1`: `yChamber_collarData_exists`, `T2`: `qChamber_collarData_exists`), and
unconditional leaf A3 on the canonical R2 layout (`T3`: `a3_on_jointR2`). -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K B2S DifferentialGeometry.Topology
open CompactTriadInterface (Corner5 triadModel CollaredFace)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem chamber_lowerCollar (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) (C : ChamberFlowData O i S hnU) {K_DS : Set (W U)}
    (DS : ∀ x : (markImage (rawMotionAt O i) S.rawMarking).carrier, ShellLocalChart K_DS x)
    (DFL : ∀ a : (markImage (rawMotionAt O i) S.rawMarking).lower,
      FaceLocalChart (markImage (rawMotionAt O i) S.rawMarking).lower a)
    (hL_ne : (markImage (rawMotionAt O i) S.rawMarking).lower.Nonempty)
    (hfr : frontier (markImage (rawMotionAt O i) S.rawMarking).carrier ⊆
      (markImage (rawMotionAt O i) S.rawMarking).boundary)
    (hside : ∀ y ∈ (markImage (rawMotionAt O i) S.rawMarking).side,
      ∀ t ∈ Icc (C.germ.height y - 1) (C.germ.height y),
        C.flow.flow (t,y) ∈ (markImage (rawMotionAt O i) S.rawMarking).side) :
    letI := shellChartedSpace DS
    Nonempty (CollaredFace (markImage (rawMotionAt O i) S.rawMarking).carrier
      {x | x.val ∈ (markImage (rawMotionAt O i) S.rawMarking).lower}) := by
  letI := shellChartedSpace DS
  let M := markImage (rawMotionAt O i) S.rawMarking
  let Ψ := nativeFlow_reverse C.flow
  obtain ⟨ε0,hε0,G0,hG0o,hL_G0,hsm0,hstay0⟩ := nativeFlowFamily_smooth_tube Ψ M.lower_compact isOpen_interior
    (fun x hx => C.bdry_in_K (M.boundary_eq ▸ Or.inl (Or.inl hx)))
  obtain ⟨ε1,hε1,G1,hG1o,hL_G1,_,hstay1⟩ := Ψ.uniformConfinement M.lower_compact (hG0o.inter isOpen_interior)
    (fun x hx => ⟨hL_G0 hx,C.bdry_in_K (M.boundary_eq ▸ Or.inl (Or.inl hx))⟩)
  let ε := min (1/4 : ℝ) (min ε0 ε1)
  have hε : 0 < ε := lt_min (by norm_num) (lt_min hε0 hε1)
  have hε_0 : ε ≤ ε0 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_1 : ε ≤ ε1 := (min_le_right _ _).trans (min_le_right _ _)
  have hε_q : ε ≤ 1/4 := min_le_left _ _
  let Ucol := G0 ∩ C.germ.height ⁻¹' Iio ε
  refine ⟨collaredFace_of_flow DS M.lower_in hL_ne DFL C.germ.smooth Ψ hε
    (hG0o.inter (isOpen_Iio.preimage C.germ.smooth.continuous))
    (fun x hx => ⟨hL_G0 hx,by change C.germ.height x < ε; rw [C.germ.height_low x hx]; exact hε⟩)
    (hsm0.mono (Set.prod_mono (Ioo_subset_Ioo (by linarith) hε_0) inter_subset_left))
    (fun x hx => (C.germ.height_range x hx.1).1) (fun x hx => hx.2.2) (fun x hx => (C.hlow_iff x hx.1).symm) ?_ ?_⟩
  · rintro x ⟨hxM,hxG0,hxh⟩; change C.germ.height x < ε at hxh
    obtain ⟨hhr0,_⟩ := C.germ.height_range x hxM
    have hstayK : ∀ s ∈ Icc 0 (C.germ.height x), C.flow.flow (s,x) ∈ C.K_bdry := fun s hs => by
      have hm : Ψ.flow (-s,x) ∈ interior C.K_bdry := hstay0 ⟨⟨by linarith [hs.2,hxh,hε_0],by linarith [hs.1,hε0]⟩,hxG0⟩
      change C.flow.flow (- -s,x) ∈ interior C.K_bdry at hm; rw [neg_neg] at hm; exact interior_subset hm
    have hdown := chamber_flow_down_stays O i S hnU C hfr hside hxM (by linarith [hxh,hε_q]) hhr0 le_rfl hstayK
      (C.germ.height x) ⟨hhr0,le_rfl⟩
    change C.flow.flow (- -C.germ.height x,x) ∈ M.lower
    rw [neg_neg]; exact (C.hlow_iff _ hdown.1).1 (by rw [hdown.2,sub_self])
  · intro a ha t ht
    have hstayG : ∀ s ∈ Icc 0 t, Ψ.flow (s,a) ∈ G0 ∩ interior C.K_bdry := fun s hs =>
      hstay1 ⟨⟨by linarith [hs.1],hs.2.trans (ht.2.le.trans hε_1)⟩,hL_G1 ha⟩
    have hrate : ∀ y ∈ C.K_bdry, mvfderiv nativeModel C.germ.height y (-C.V_nat y) = 1 := fun y hy => by
      rw [map_neg,C.hV_unit y hy,neg_neg]
    have hht : ∀ s ∈ Icc 0 t, C.germ.height (Ψ.flow (s,a)) = s := fun s hs => by
      have := nativeFlow_deriv_const Ψ C.germ.smooth hrate ⟨le_rfl,ht.1⟩ (fun u hu => interior_subset (hstayG u hu).2) s hs
      rw [C.germ.height_low a ha,zero_add,one_mul] at this; exact this
    have hcar_t : Ψ.flow (t,a) ∈ M.carrier := by
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · rw [Ψ.zero]; exact M.lower_in ha
      by_cases haS : a ∈ M.side
      · exact M.side_in (hside a haS (-t) ⟨by rw [C.germ.height_low a ha]; linarith [ht.2,hε_q],by rw [C.germ.height_low a ha]; linarith [ht.1]⟩)
      · obtain ⟨hcar_g,_⟩ := C.hlow_germ a ⟨ha,haS⟩
        have hcont : Continuous (fun s => Ψ.flow (s,a)) := (nativeFlow_curve_smooth Ψ a).continuous
        have hcar_g' : ∀ᶠ y in 𝓝 (Ψ.flow (0,a)), y ∈ M.carrier ↔ 0 ≤ C.germ.height y := by rw [Ψ.zero]; exact hcar_g
        have hev : ∀ᶠ s in 𝓝 (0:ℝ), Ψ.flow (s,a) ∈ M.carrier ↔ 0 ≤ C.germ.height (Ψ.flow (s,a)) :=
          (hcont.continuousAt (x := 0)).eventually hcar_g'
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
          · have hback := hside _ hsi t1 ⟨by linarith [hh1],by linarith [hh1]⟩
            change C.flow.flow (t1,C.flow.flow (-t1,a)) ∈ M.side at hback
            rw [← C.flow.add,add_neg_cancel,C.flow.zero] at hback; exact haS hback
          · have := C.germ.height_high _ hu; linarith [ht.2]
        refine path_stays_in_closed M.compact.isClosed hcont ht1_lt.le ht1_int (fun s hs hfs => ?_) t ⟨ht1_lt.le,le_rfl⟩
        have hb := hfr hfs; rw [M.boundary_eq] at hb; have hhs := hht s ⟨ht1_pos.le.trans hs.1,hs.2.le⟩
        rcases hb with (hl | hsi) | hu
        · have := C.germ.height_low _ hl; linarith [hs.1]
        · have hback := hside _ hsi s ⟨by linarith [hhs],by linarith [hhs]⟩
          change C.flow.flow (s,C.flow.flow (-s,a)) ∈ M.side at hback
          rw [← C.flow.add,add_neg_cancel,C.flow.zero] at hback; exact haS hback
        · have := C.germ.height_high _ hu; linarith [hs.2,ht.2]
    exact ⟨⟨hcar_t,(hstayG t ⟨ht.1,le_rfl⟩).1,by change C.germ.height (Ψ.flow (t,a)) < ε; rw [hht t ⟨ht.1,le_rfl⟩]; exact ht.2⟩,
      hht t ⟨ht.1,le_rfl⟩⟩

theorem chamber_upperCollar (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) (C : ChamberFlowData O i S hnU) {K_DS : Set (W U)}
    (DS : ∀ x : (markImage (rawMotionAt O i) S.rawMarking).carrier, ShellLocalChart K_DS x)
    (DFU : ∀ a : (markImage (rawMotionAt O i) S.rawMarking).upper,
      FaceLocalChart (markImage (rawMotionAt O i) S.rawMarking).upper a)
    (hU_ne : (markImage (rawMotionAt O i) S.rawMarking).upper.Nonempty)
    (hfr : frontier (markImage (rawMotionAt O i) S.rawMarking).carrier ⊆
      (markImage (rawMotionAt O i) S.rawMarking).boundary)
    (hside : ∀ y ∈ (markImage (rawMotionAt O i) S.rawMarking).side,
      ∀ t ∈ Icc (C.germ.height y - 1) (C.germ.height y),
        C.flow.flow (t,y) ∈ (markImage (rawMotionAt O i) S.rawMarking).side) :
    letI := shellChartedSpace DS
    Nonempty (CollaredFace (markImage (rawMotionAt O i) S.rawMarking).carrier
      {x | x.val ∈ (markImage (rawMotionAt O i) S.rawMarking).upper}) := by
  letI := shellChartedSpace DS
  let M := markImage (rawMotionAt O i) S.rawMarking
  let ρU : W U → ℝ := fun x => 1 - C.germ.height x
  have hρU_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ ρU := contMDiff_const.sub C.germ.smooth
  obtain ⟨ε0,hε0,G0,hG0o,hU_G0,hsm0,hstay0⟩ := nativeFlowFamily_smooth_tube C.flow M.upper_compact isOpen_interior
    (fun x hx => C.bdry_in_K (M.boundary_eq ▸ Or.inr hx))
  obtain ⟨ε1,hε1,G1,hG1o,hU_G1,_,hstay1⟩ := C.flow.uniformConfinement M.upper_compact (hG0o.inter isOpen_interior)
    (fun x hx => ⟨hU_G0 hx,C.bdry_in_K (M.boundary_eq ▸ Or.inr hx)⟩)
  let ε := min (1/4 : ℝ) (min ε0 ε1)
  have hε : 0 < ε := lt_min (by norm_num) (lt_min hε0 hε1)
  have hε_0 : ε ≤ ε0 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_1 : ε ≤ ε1 := (min_le_right _ _).trans (min_le_right _ _)
  have hε_q : ε ≤ 1/4 := min_le_left _ _
  let Ucol := G0 ∩ ρU ⁻¹' Iio ε
  refine ⟨collaredFace_of_flow DS M.upper_in hU_ne DFU hρU_sm C.flow hε
    (hG0o.inter (isOpen_Iio.preimage hρU_sm.continuous))
    (fun x hx => ⟨hU_G0 hx,by change 1 - C.germ.height x < ε; rw [C.germ.height_high x hx,sub_self]; exact hε⟩)
    (hsm0.mono (Set.prod_mono (Ioo_subset_Ioo (by linarith) hε_0) inter_subset_left))
    (fun x hx => sub_nonneg.2 (C.germ.height_range x hx.1).2) (fun x hx => hx.2.2)
    (fun x hx => (C.hhigh_iff x hx.1).symm.trans (by dsimp only [ρU]; constructor <;> intro h <;> linarith)) ?_ ?_⟩
  · rintro x ⟨hxM,hxG0,hxh⟩; change 1 - C.germ.height x < ε at hxh
    obtain ⟨_,hhr1⟩ := C.germ.height_range x hxM
    have hstayK : ∀ s ∈ Icc (C.germ.height x - 1) 0, C.flow.flow (s,x) ∈ C.K_bdry := fun s hs =>
      interior_subset (hstay0 ⟨⟨by linarith [hs.1,hxh,hε_0],by linarith [hs.2,hε0]⟩,hxG0⟩)
    have hup := chamber_flow_up_stays O i S hnU C hfr hside hxM (by linarith [hxh,hε_q]) (by linarith [hhr1]) le_rfl hstayK
      (C.germ.height x - 1) ⟨le_rfl,by linarith [hhr1]⟩
    have hneg : -ρU x = C.germ.height x - 1 := by dsimp only [ρU]; ring
    rw [hneg]; exact (C.hhigh_iff _ hup.1).1 (by rw [hup.2]; ring)
  · intro a ha t ht
    have hstayG : ∀ s ∈ Icc 0 t, C.flow.flow (s,a) ∈ G0 ∩ interior C.K_bdry := fun s hs =>
      hstay1 ⟨⟨by linarith [hs.1],hs.2.trans (ht.2.le.trans hε_1)⟩,hU_G1 ha⟩
    have hht : ∀ s ∈ Icc 0 t, C.germ.height (C.flow.flow (s,a)) = 1 - s := fun s hs => by
      have := nativeFlow_deriv_const C.flow C.germ.smooth C.hV_unit ⟨le_rfl,ht.1⟩ (fun u hu => interior_subset (hstayG u hu).2) s hs
      rw [C.germ.height_high a ha] at this; linarith
    have hcar_t : C.flow.flow (t,a) ∈ M.carrier := by
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · rw [C.flow.zero]; exact M.upper_in ha
      by_cases haS : a ∈ M.side
      · exact M.side_in (hside a haS t ⟨by rw [C.germ.height_high a ha]; linarith [ht.1],by rw [C.germ.height_high a ha]; linarith [ht.2,hε_q]⟩)
      · obtain ⟨hcar_g,_⟩ := C.hhigh_germ a ⟨ha,haS⟩
        have hcont : Continuous (fun s => C.flow.flow (s,a)) := (nativeFlow_curve_smooth C.flow a).continuous
        have hcar_g' : ∀ᶠ y in 𝓝 (C.flow.flow (0,a)), y ∈ M.carrier ↔ C.germ.height y ≤ 1 := by rw [C.flow.zero]; exact hcar_g
        have hev : ∀ᶠ s in 𝓝 (0:ℝ), C.flow.flow (s,a) ∈ M.carrier ↔ C.germ.height (C.flow.flow (s,a)) ≤ 1 :=
          (hcont.continuousAt (x := 0)).eventually hcar_g'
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
          · have := C.germ.height_low _ hl; linarith [ht.2]
          · have hback := hside _ hsi (-t1) ⟨by linarith [hh1],by linarith [hh1]⟩
            rw [← C.flow.add,neg_add_cancel,C.flow.zero] at hback; exact haS hback
          · have := C.germ.height_high _ hu; linarith
        refine path_stays_in_closed M.compact.isClosed hcont ht1_lt.le ht1_int (fun s hs hfs => ?_) t ⟨ht1_lt.le,le_rfl⟩
        have hb := hfr hfs; rw [M.boundary_eq] at hb; have hhs := hht s ⟨ht1_pos.le.trans hs.1,hs.2.le⟩
        rcases hb with (hl | hsi) | hu
        · have := C.germ.height_low _ hl; linarith [hs.2,ht.2]
        · have hback := hside _ hsi (-s) ⟨by linarith [hhs],by linarith [hhs]⟩
          rw [← C.flow.add,neg_add_cancel,C.flow.zero] at hback; exact haS hback
        · have := C.germ.height_high _ hu; linarith [hs.1]
    exact ⟨⟨hcar_t,(hstayG t ⟨ht.1,le_rfl⟩).1,by change 1 - C.germ.height (C.flow.flow (t,a)) < ε; rw [hht t ⟨ht.1,le_rfl⟩]; linarith [ht.2]⟩,
      by change 1 - C.germ.height (C.flow.flow (t,a)) = t; rw [hht t ⟨ht.1,le_rfl⟩]; ring⟩

theorem chamber_collarData_exists (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) (C : ChamberFlowData O i S hnU) (B : A3ProtectedBands C.germ)
    (hcharts : ∀ x : (markImage (rawMotionAt O i) S.rawMarking).carrier, HasMarkChart x)
    (hfr : frontier (markImage (rawMotionAt O i) S.rawMarking).carrier ⊆
      (markImage (rawMotionAt O i) S.rawMarking).boundary)
    (hcrossU : sameMark O i (S.lowerEnd,S.upperCut) = false)
    (hcrossL : ∀ _ : 0 < cutIndex O i S.lowerCut, sameMark O i (!S.lowerEnd,S.lowerCut) = false)
    (hrawU : ∀ y ∈ chosenClearance O i (S.lowerEnd,S.upperCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i S.lowerEnd y ∧ (chosenBox O i (S.lowerEnd,S.upperCut) hnU).depths.cut y ≤ 0)
    (hrawL : ∀ hnL : 0 < cutIndex O i S.lowerCut, ∀ y ∈ chosenClearance O i (!S.lowerEnd,S.lowerCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i (!S.lowerEnd) y ∧ 0 ≤ (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut y) :
    Nonempty (ComponentCollarData (markImage (rawMotionAt O i) S.rawMarking)) := by
  classical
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
  have hstays := chamber_side_flow_stays O i S hnU C hcrossU hcrossL hrawU hrawL
  have hside_all_stay : ∀ y ∈ M.side, ∀ t ∈ Icc (C.germ.height y - 1) (C.germ.height y), C.flow.flow (t,y) ∈ M.side := fun y hy t ht => by
    rw [hdec.2.2.2] at hy ⊢; exact hy.imp (fun h1 => (hstays.1 y h1 t ht).1) (fun h2 => (hstays.2 y h2 t ht).1)
  letI := shellChartedSpace DS
  obtain ⟨cL⟩ := chamber_lowerCollar O i S hnU C DS DFL hL_ne hfr hside_all_stay
  obtain ⟨cU⟩ := chamber_upperCollar O i S hnU C DS DFU hU_ne hfr hside_all_stay
  obtain ⟨cS⟩ := chamber_sideCollar O i S hnU C DS DFS hS_ne hcrossU hcrossL hrawU hrawL
  exact ⟨⟨piece,cL,cU,cS,C.germ,B⟩⟩

theorem yChamber_collarData_exists (O : AnchoredOutput seed) (i : ℕ) :
    Nonempty (ComponentCollarData (yChamber O i)) := by
  obtain ⟨C⟩ := yChamber_flowData O i
  obtain ⟨B⟩ := chamber_protectedBands_exists O i (ySpec O i) (ySpec_upperCut_pos O i) C
    (yChamber_frontier O i) (ySpec_bevel_cross O i).1 (fun _ => (ySpec_bevel_cross O i).2)
    (fun y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).1)
    (fun _ y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).1)
  exact chamber_collarData_exists O i (ySpec O i) (ySpec_upperCut_pos O i) C B
    (yChamber_hasMarkChart O i) (yChamber_frontier O i) (ySpec_bevel_cross O i).1 (fun _ => (ySpec_bevel_cross O i).2)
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
    (qChamber_hasMarkChart O i) (qChamber_frontier O i) (qSpec_bevel_cross O i).1 (fun _ => (qSpec_bevel_cross O i).2)
    (fun y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).2.1)
    (fun _ y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).2.1)

def jointMarkSupplyR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    JointMarkSupply (jointLayoutR2 O B X) :=
  jointMarkSupplyR2OfChambers O B X
    (fun i => Classical.choice (yChamber_collarData_exists O i))
    (fun i => Classical.choice (qChamber_collarData_exists O i))

theorem a3_on_jointR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    ∃ A : JointMarkSupply (jointLayoutR2 O B X),
      A3Target (jointLayoutR2 O B X) (jointYInputFrom A) (jointQInputFrom A) ∧
      (∀ i, Nonempty (B2S.StandaloneR3b.AdmissibleInputR3 (jointYInputFrom A i).boundaryData) ∧
        (A.Y i).seed ∈ interior ((jointLayoutR2 O B X).Yplus i).carrier \
          closure (jointYInputFrom A i).boundaryData.N) ∧
      (∀ i, Nonempty (B2S.StandaloneR3b.AdmissibleInputR3 (jointQInputFrom A i).boundaryData) ∧
        (A.Q i).seed ∈ interior ((jointLayoutR2 O B X).Qplus i).carrier \
          closure (jointQInputFrom A i).boundaryData.N) :=
  ⟨jointMarkSupplyR2 O B X,a3_from_jointMarkSupply (jointMarkSupplyR2 O B X)⟩

end Poincare4D.H2N
