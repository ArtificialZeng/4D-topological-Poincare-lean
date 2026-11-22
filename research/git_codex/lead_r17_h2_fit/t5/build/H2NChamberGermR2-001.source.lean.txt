import H2NChamberDepthR2
import H2NModelBridge

/-! T2 (layer 5): global smooth height `h`, vertical native field `V`, complete flow `Φ`,
and `A3ProductGerm` bundled as `ChamberFlowData` on `yChamber O i` and `qChamber O i`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Bundle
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

theorem actualRidgeBox_region_sub {O : AnchoredOutput seed} {i : ℕ} {j : Bool × CutRole} {C : Set (W U)}
    (B : ActualRidgeBox O i j C) {x : W U} (hx : x ∈ B.localBox.region) : x ∈ B.boxContainer :=
  interior_subset (B.localBox.region_eq ▸ hx).1

/-- Complete height, vertical field, bevel-box locks, and flow package on a pushed raw chamber. -/
structure ChamberFlowData (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) where
  germ : A3ProductGerm (markImage (rawMotionAt O i) S.rawMarking)
  V_nat : NativeField U
  V_eq : germ.V = toFiveField V_nat
  V_nat_smooth : ContMDiff nativeModel nativeModel.tangent ∞
    (fun x => (⟨x,V_nat x⟩ : TangentBundle nativeModel (W U)))
  V_supp_compact : IsCompact (tsupport V_nat)
  V_supp_free : tsupport V_nat ⊆ freeBand O i
  flow : NativeFlowFamily V_nat
  K_bdry : Set (W U)
  K_bdry_compact : IsCompact K_bdry
  bdry_in_K : (markImage (rawMotionAt O i) S.rawMarking).boundary ⊆ interior K_bdry
  K_bdry_free : K_bdry ⊆ freeBand O i
  hV_unit : ∀ x ∈ K_bdry, mvfderiv nativeModel germ.height x (V_nat x) = -1
  hlow_iff : ∀ x ∈ (markImage (rawMotionAt O i) S.rawMarking).carrier,
    germ.height x = 0 ↔ x ∈ (markImage (rawMotionAt O i) S.rawMarking).lower
  hhigh_iff : ∀ x ∈ (markImage (rawMotionAt O i) S.rawMarking).carrier,
    germ.height x = 1 ↔ x ∈ (markImage (rawMotionAt O i) S.rawMarking).upper
  hlow_germ : ∀ x ∈ (markImage (rawMotionAt O i) S.rawMarking).lower \ (markImage (rawMotionAt O i) S.rawMarking).side,
    (∀ᶠ y in 𝓝 x, y ∈ (markImage (rawMotionAt O i) S.rawMarking).carrier ↔ 0 ≤ germ.height y) ∧
    Surjective (mfderiv nativeModel 𝓘(ℝ) germ.height x)
  hhigh_germ : ∀ x ∈ (markImage (rawMotionAt O i) S.rawMarking).upper \ (markImage (rawMotionAt O i) S.rawMarking).side,
    (∀ᶠ y in 𝓝 x, y ∈ (markImage (rawMotionAt O i) S.rawMarking).carrier ↔ germ.height y ≤ 1) ∧
    Surjective (mfderiv nativeModel 𝓘(ℝ) germ.height x)
  K_low : Set (W U)
  K_low_compact : IsCompact K_low
  low_side_in_K : (rawMotionAt O i).finish '' S.lowBand.mark.side ⊆ interior K_low
  K_low_in_box : K_low ⊆ (chosenBox O i (S.lowerEnd,S.upperCut) hnU).localBox.region
  K_low_in_bdry : K_low ⊆ K_bdry
  h_on_Klow : ∀ x ∈ K_low, germ.height x =
    bevelHeight true ((chosenBox O i (S.lowerEnd,S.upperCut) hnU).depths.cut x, ridgeDepth O i S.lowerEnd x)
  V_on_Klow : ∀ x ∈ K_low, V_nat x = bevelVertField (chosenBox O i (S.lowerEnd,S.upperCut) hnU) true x
  K_high : Set (W U)
  K_high_compact : IsCompact K_high
  K_high_in_bdry : K_high ⊆ K_bdry
  K_high_disjoint : Disjoint K_low K_high
  K_high_empty : ¬ 0 < cutIndex O i S.lowerCut → K_high = ∅
  K_high_pos : ∀ hnL : 0 < cutIndex O i S.lowerCut,
    (rawMotionAt O i).finish '' S.highBand.mark.side ⊆ interior K_high ∧
    K_high ⊆ (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).localBox.region ∧
    (∀ x ∈ K_high, germ.height x =
      bevelHeight false ((chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut x, ridgeDepth O i (!S.lowerEnd) x)) ∧
    (∀ x ∈ K_high, V_nat x = bevelVertField (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL) false x)

private theorem surj_of_smul_eq {f g : W U → ℝ} {x : W U} {c : ℝ} (hc : c ≠ 0)
    (heq : mvfderiv nativeModel f x = c • mvfderiv nativeModel g x)
    (hg : Surjective (mfderiv nativeModel 𝓘(ℝ) g x)) :
    Surjective (mfderiv nativeModel 𝓘(ℝ) f x) := by
  change Surjective (mvfderiv nativeModel f x); intro r
  obtain ⟨v,hv⟩ := hg (r / c)
  refine ⟨v,?_⟩
  rw [heq]; change c * mvfderiv nativeModel g x v = r
  rw [show mvfderiv nativeModel g x v = r / c from hv,mul_div_cancel₀ _ hc]

/-- Construct `ChamberFlowData` on any chamber `S` satisfying the standard bevel & local-face reads. -/
theorem chamberFlowData_exists (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) (hlt : cutIndex O i S.lowerCut < cutIndex O i S.upperCut)
    (hcrossU : sameMark O i (S.lowerEnd,S.upperCut) = false)
    (hcrossL : ∀ _ : 0 < cutIndex O i S.lowerCut, sameMark O i (!S.lowerEnd,S.lowerCut) = false)
    (hfree : (markImage (rawMotionAt O i) S.rawMarking).carrier ⊆ freeBand O i)
    (hrawU : ∀ y ∈ chosenClearance O i (S.lowerEnd,S.upperCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i S.lowerEnd y ∧ (chosenBox O i (S.lowerEnd,S.upperCut) hnU).depths.cut y ≤ 0)
    (hrawL : ∀ hnL : 0 < cutIndex O i S.lowerCut, ∀ y ∈ chosenClearance O i (!S.lowerEnd,S.lowerCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i (!S.lowerEnd) y ∧ 0 ≤ (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut y)
    (hlocL : ∀ x ∈ (markImage (rawMotionAt O i) S.rawMarking).lower \ (markImage (rawMotionAt O i) S.rawMarking).side,
      Nonempty (LocalRegularFace (markImage (rawMotionAt O i) S.rawMarking).carrier (markImage (rawMotionAt O i) S.rawMarking).lower x))
    (hlocU : ∀ x ∈ (markImage (rawMotionAt O i) S.rawMarking).upper \ (markImage (rawMotionAt O i) S.rawMarking).side,
      Nonempty (LocalRegularFace (markImage (rawMotionAt O i) S.rawMarking).carrier (markImage (rawMotionAt O i) S.rawMarking).upper x)) :
    Nonempty (ChamberFlowData O i S hnU) := by
  classical
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) := nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) := ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  let : SigmaCompactSpace (W U) := SigmaCompactSpace_iff_exists_compact_covering.mpr
    ⟨seed.original_exhaustion,seed.original_exhaustion.isCompact,seed.original_exhaustion.iUnion_eq'⟩
  let M := markImage (rawMotionAt O i) S.rawMarking
  let j1 := (S.lowerEnd,S.upperCut); let B1 := chosenBox O i j1 hnU
  let S1 := (rawMotionAt O i).finish '' S.lowBand.mark.side
  let S2 := (rawMotionAt O i).finish '' S.highBand.mark.side
  have hS1_comp : IsCompact S1 := S.lowBand.mark.side_compact.image (finish_continuous (rawMotionAt O i))
  have hS2_comp : IsCompact S2 := S.highBand.mark.side_compact.image (finish_continuous (rawMotionAt O i))
  have hside_dec := chamber_side_in_boxes O i S hnU hcrossU hcrossL
  have hlow_f := chamber_lowBand_faces O i S hnU hcrossU hrawU
  have hB1_free : B1.localBox.region ⊆ freeBand O i := fun y hy =>
    (germRegion_clear O i j1 ((chosenClearance_spec O i j1).2.2 (B1.source_within hy))).1
  -- Nested compacts around S1 in U1 := B1.localBox.region
  obtain ⟨K1_out,hK1o,hS1_o,hK1oU⟩ := exists_compact_between hS1_comp B1.localBox.region_open hside_dec.1
  obtain ⟨K1_in,hK1i,hS1_i,hK1io⟩ := exists_compact_between hS1_comp isOpen_interior hS1_o
  obtain ⟨K1_v,hK1v,hS1_v,hK1vi⟩ := exists_compact_between hS1_comp isOpen_interior hS1_i
  -- Package high box uniformly (empty when cutIndex S.lowerCut = 0)
  let U2 : Set (W U) := if hnL : 0 < cutIndex O i S.lowerCut then (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).localBox.region else ∅
  have hU2_open : IsOpen U2 := by dsimp only [U2]; split_ifs with hnL; exact (chosenBox O i _ hnL).localBox.region_open; exact isOpen_empty
  have hS2_U2 : S2 ⊆ U2 := by
    dsimp only [U2]; split_ifs with hnL
    · exact hside_dec.2.1 hnL
    · change (rawMotionAt O i).finish '' S.highBand.mark.side ⊆ ∅; rw [hside_dec.2.2.1 hnL]
  have hdis12 : Disjoint B1.localBox.region U2 := by
    dsimp only [U2]; split_ifs with hnL
    · refine (chosenClearance_pairwise O i (show j1 ≠ (!S.lowerEnd,S.lowerCut) by
        intro h; exact S.cut_ne (congrArg Prod.snd h).symm)).mono (fun _ h => B1.source_within h)
        (fun _ h => (chosenBox O i _ hnL).source_within h)
    · exact disjoint_empty _
  have hU2_free : U2 ⊆ freeBand O i := by
    dsimp only [U2]; split_ifs with hnL
    · exact fun y hy => (germRegion_clear O i _ ((chosenClearance_spec O i _).2.2 ((chosenBox O i _ hnL).source_within hy))).1
    · exact empty_subset _
  obtain ⟨K2_out,hK2o,hS2_o,hK2oU⟩ := exists_compact_between hS2_comp hU2_open hS2_U2
  obtain ⟨K2_in,hK2i,hS2_i,hK2io⟩ := exists_compact_between hS2_comp isOpen_interior hS2_o
  obtain ⟨K2_v,hK2v,hS2_v,hK2vi⟩ := exists_compact_between hS2_comp isOpen_interior hS2_i
  have hK2v_empty (hnl : ¬ 0 < cutIndex O i S.lowerCut) : K2_v = ∅ := by
    have hU2e : U2 = ∅ := by dsimp only [U2]; rw [dif_neg hnl]
    exact subset_empty_iff.1 ((hK2vi.trans interior_subset).trans ((hK2io.trans interior_subset).trans (hK2oU.trans hU2e.subset)))
  -- Coordinate functions on U1 and U2
  let d1L : W U → ℝ := ridgeDepth O i j1.1
  let d1U : W U → ℝ := fun x => -B1.depths.cut x
  let d2L : W U → ℝ := if hnL : 0 < cutIndex O i S.lowerCut then (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut else fun _ => 0
  let d2U : W U → ℝ := ridgeDepth O i (!S.lowerEnd)
  have hd1L_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ d1L := ridgeDepth_smooth O i j1.1
  have hd1U_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ d1U := B1.depths.smooth.neg
  have hd2L_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ d2L := by dsimp only [d2L]; split_ifs with hnL; exact (chosenBox O i _ hnL).depths.smooth; exact contMDiff_const
  have hd2U_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ d2U := ridgeDepth_smooth O i (!S.lowerEnd)
  have hsurj_cut {j : Bool × CutRole} (hn : 0 < cutIndex O i j.2) {y : W U} (hy : y ∈ (chosenBox O i j hn).localBox.region) :
      Surjective (mfderiv nativeModel 𝓘(ℝ) (chosenBox O i j hn).depths.cut y) := by
    have hR := joint_ridge_rank O i j hn y hy
    change Surjective (mvfderiv nativeModel (chosenBox O i j hn).depths.cut y)
    intro r; obtain ⟨v,hv⟩ := hR (r,0)
    have hprod := (((chosenBox O i j hn).depths.smooth y).mdifferentiableAt (by simp)).hasMFDerivAt.prodMk
      ((ridgeDepth_smooth O i j.1 y).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [hprod.mfderiv] at hv
    exact ⟨v,congrArg Prod.fst hv⟩
  have hd1L_reg : ∀ y ∈ B1.localBox.region ∩ (M.lower \ M.side),
      (∀ᶠ w in 𝓝 y, w ∈ M.carrier ↔ 0 ≤ d1L w) ∧ Surjective (mfderiv nativeModel 𝓘(ℝ) d1L y) := by
    rintro y ⟨hyB,hyL,hyNS⟩
    refine ⟨?_,mark_end_depth_rank O i j1.1 y⟩
    have hfy := hlow_f y hyB
    have hcar := hfy.1.1 (M.lower_in hyL)
    have hg0 := (hfy.2.2.1.1 hyL).2
    have hgt : B1.radius < d1L y - B1.depths.cut y :=
      lt_of_le_of_ne hcar.2.2 (Ne.symm fun heq => hyNS (hfy.2.1.2 ⟨M.lower_in hyL,heq⟩))
    have hflt : B1.depths.cut y < 0 := by linarith [B1.radius_pos]
    filter_upwards [B1.localBox.region_open.mem_nhds hyB,
      (isOpen_Iio.preimage B1.depths.smooth.continuous).mem_nhds hflt,
      (isOpen_Ioi.preimage (hd1L_sm.continuous.sub B1.depths.smooth.continuous)).mem_nhds hgt] with w hwB hwf hwg
    rw [(hlow_f w hwB).1]; exact ⟨fun h => h.1,fun h => ⟨h,hwf.le,hwg.le⟩⟩
  have hd1U_reg : ∀ y ∈ B1.localBox.region ∩ (M.upper \ M.side),
      (∀ᶠ w in 𝓝 y, w ∈ M.carrier ↔ 0 ≤ d1U w) ∧ Surjective (mfderiv nativeModel 𝓘(ℝ) d1U y) := by
    rintro y ⟨hyB,hyU,hyNS⟩
    refine ⟨?_,?_⟩
    · have hfy := hlow_f y hyB; have hcar := hfy.1.1 (M.upper_in hyU); have hf0 := (hfy.2.2.2.1.1 hyU).2
      have hgt : B1.radius < ridgeDepth O i j1.1 y - B1.depths.cut y :=
        lt_of_le_of_ne hcar.2.2 (Ne.symm fun heq => hyNS (hfy.2.1.2 ⟨M.upper_in hyU,heq⟩))
      have hglt : 0 < ridgeDepth O i j1.1 y := by linarith [B1.radius_pos]
      filter_upwards [B1.localBox.region_open.mem_nhds hyB,
        (isOpen_Ioi.preimage hd1L_sm.continuous).mem_nhds hglt,
        (isOpen_Ioi.preimage (hd1L_sm.continuous.sub B1.depths.smooth.continuous)).mem_nhds hgt] with w hwB hwg hws
      rw [(hlow_f w hwB).1]; change (_ ∧ _ ∧ _) ↔ 0 ≤ -B1.depths.cut w
      exact ⟨fun h => neg_nonneg.2 h.2.1,fun h => ⟨hwg.le,neg_nonneg.1 h,hws.le⟩⟩
    · refine surj_of_smul_eq (c := -1) (by norm_num) ?_ (hsurj_cut hnU hyB)
      have hneg := ((B1.depths.smooth y).mdifferentiableAt (by simp)).hasMFDerivAt.neg.mfderiv
      change mfderiv nativeModel 𝓘(ℝ) (-B1.depths.cut) y = (-1 : ℝ) • mfderiv nativeModel 𝓘(ℝ) B1.depths.cut y
      rw [hneg,neg_one_smul]
      rfl
  have hd2_props :
      (∀ y ∈ U2, y ∈ M.carrier → 0 ≤ d2L y) ∧ (∀ y ∈ U2, y ∈ M.lower ↔ y ∈ M.carrier ∧ d2L y = 0) ∧
      (∀ y ∈ U2 ∩ (M.lower \ M.side), (∀ᶠ w in 𝓝 y, w ∈ M.carrier ↔ 0 ≤ d2L w) ∧ Surjective (mfderiv nativeModel 𝓘(ℝ) d2L y)) ∧
      (∀ y ∈ U2, y ∈ M.carrier → 0 ≤ d2U y) ∧ (∀ y ∈ U2, y ∈ M.upper ↔ y ∈ M.carrier ∧ d2U y = 0) ∧
      (∀ y ∈ U2 ∩ (M.upper \ M.side), (∀ᶠ w in 𝓝 y, w ∈ M.carrier ↔ 0 ≤ d2U w) ∧ Surjective (mfderiv nativeModel 𝓘(ℝ) d2U y)) := by
    by_cases hnL : 0 < cutIndex O i S.lowerCut
    · have hU2_eq : U2 = (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).localBox.region := dif_pos hnL
      have hd2L_eq : d2L = (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut := dif_pos hnL
      let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
      have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
      rw [hU2_eq,hd2L_eq]
      refine ⟨fun y hy hc => ((hhf y hy).1.1 hc).2.1,fun y hy => (hhf y hy).2.2.1,?_,
        fun y hy hc => ((hhf y hy).1.1 hc).1,fun y hy => (hhf y hy).2.2.2.1,?_⟩
      · rintro y ⟨hyB,hyL,hyNS⟩; refine ⟨?_,hsurj_cut hnL hyB⟩
        have hfy := hhf y hyB; have hcar := hfy.1.1 (M.lower_in hyL); have hf0 := (hfy.2.2.1.1 hyL).2
        have hgt : B2.radius < ridgeDepth O i (!S.lowerEnd) y + B2.depths.cut y :=
          lt_of_le_of_ne hcar.2.2 (Ne.symm fun heq => hyNS (hfy.2.1.2 ⟨M.lower_in hyL,heq⟩))
        have hglt : 0 < ridgeDepth O i (!S.lowerEnd) y := by linarith [B2.radius_pos]
        filter_upwards [B2.localBox.region_open.mem_nhds hyB,
          (isOpen_Ioi.preimage hd2U_sm.continuous).mem_nhds hglt,
          (isOpen_Ioi.preimage (hd2U_sm.continuous.add B2.depths.smooth.continuous)).mem_nhds hgt] with w hwB hwg hws
        rw [(hhf w hwB).1]; exact ⟨fun h => h.2.1,fun h => ⟨hwg.le,h,hws.le⟩⟩
      · rintro y ⟨hyB,hyU,hyNS⟩; refine ⟨?_,mark_end_depth_rank O i (!S.lowerEnd) y⟩
        have hfy := hhf y hyB; have hcar := hfy.1.1 (M.upper_in hyU); have hg0 := (hfy.2.2.2.1.1 hyU).2
        have hgt : B2.radius < ridgeDepth O i (!S.lowerEnd) y + B2.depths.cut y :=
          lt_of_le_of_ne hcar.2.2 (Ne.symm fun heq => hyNS (hfy.2.1.2 ⟨M.upper_in hyU,heq⟩))
        have hflt : 0 < B2.depths.cut y := by linarith [B2.radius_pos]
        filter_upwards [B2.localBox.region_open.mem_nhds hyB,
          (isOpen_Ioi.preimage B2.depths.smooth.continuous).mem_nhds hflt,
          (isOpen_Ioi.preimage (hd2U_sm.continuous.add B2.depths.smooth.continuous)).mem_nhds hgt] with w hwB hwf hws
        rw [(hhf w hwB).1]; exact ⟨fun h => h.1,fun h => ⟨h,hwf.le,hws.le⟩⟩
    · have hU2e : U2 = ∅ := dif_neg hnL; rw [hU2e]; simp
  have hside_cov : M.side ⊆ interior K1_in ∪ interior K2_in := by
    rw [hside_dec.2.2.2]; exact union_subset_union hS1_i hS2_i
  obtain ⟨ρL,hρL_sm,hρL_1,hρL_2,hρL_nn,hρL_zero,hρL_reg⟩ := build_face_depth O i M hfree M.lower M.lower_in M.lower_compact hlocL
    B1.localBox.region_open hK1i hK1o hK1io hK1oU hd1L_sm (fun y hy hc => ((hlow_f y hy).1.1 hc).1)
    (fun y hy => (hlow_f y hy).2.2.1) hd1L_reg hU2_open hK2i hK2o hK2io hK2oU hdis12 hd2L_sm
    hd2_props.1 hd2_props.2.1 hd2_props.2.2.1 hside_cov
  obtain ⟨ρU,hρU_sm,hρU_1,hρU_2,hρU_nn,hρU_zero,hρU_reg⟩ := build_face_depth O i M hfree M.upper M.upper_in M.upper_compact hlocU
    B1.localBox.region_open hK1i hK1o hK1io hK1oU hd1U_sm (fun y hy hc => neg_nonneg.2 ((hlow_f y hy).1.1 hc).2.1)
    (fun y hy => (hlow_f y hy).2.2.2.1.trans (and_congr_right fun _ => neg_eq_zero.symm)) hd1U_reg
    hU2_open hK2i hK2o hK2io hK2oU hdis12 hd2U_sm hd2_props.2.2.2.1 hd2_props.2.2.2.2.1 hd2_props.2.2.2.2.2 hside_cov
  -- Denominator ρL + ρU > 0 on M.carrier ∪ K1_in ∪ K2_in? Check: on M.carrier, ρL + ρU > 0!
  have hdisLU := chamber_lower_upper_disjoint O i S hlt
  let Upos : Set (W U) := {x | 0 < ρL x + ρU x}
  have hUpos_open : IsOpen Upos := isOpen_Ioi.preimage (hρL_sm.continuous.add hρU_sm.continuous)
  have hM_Upos : M.carrier ⊆ Upos := fun x hx => by
    have hnn1 := hρL_nn x hx; have hnn2 := hρU_nn x hx
    change 0 < ρL x + ρU x
    by_contra hle; push Not at hle
    have h1 : ρL x = 0 := by linarith
    have h2 : ρU x = 0 := by linarith
    exact disjoint_left.1 hdisLU ((hρL_zero x hx).1 h1) ((hρU_zero x hx).1 h2)
  -- Also shrink K1_v, K2_v so they sit inside a compact Kpos ⊆ Upos containing M.carrier!
  obtain ⟨DM,hDM,hMD,hDMU⟩ := exists_compact_between M.compact hUpos_open hM_Upos
  obtain ⟨KM,hKM,hMK,hKMD⟩ := exists_compact_between M.compact isOpen_interior hMD
  obtain ⟨χM,hχM_sm,hχM_rng,hχM_one,hχM_zero⟩ := smooth_cutoff_on_W seed hKM.isClosed isOpen_interior.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hKMD)
  let h : W U → ℝ := fun x => if x ∈ DM then χM x * (ρL x / (ρL x + ρU x)) else 0
  have hh_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ h := by
    intro x; by_cases hx : x ∈ DM
    · have hpos : 0 < ρL x + ρU x := hDMU hx
      have hinv : ContMDiffAt nativeModel 𝓘(ℝ) ∞ (fun w => (ρL w + ρU w)⁻¹) x :=
        (contDiffAt_inv (𝕜 := ℝ) hpos.ne').contMDiffAt.comp x ((hρL_sm x).add (hρU_sm x))
      have hsm_at : ContMDiffAt nativeModel 𝓘(ℝ) ∞ (fun w => χM w * (ρL w / (ρL w + ρU w))) x := by
        have hm : ContMDiffAt nativeModel 𝓘(ℝ) ∞ (fun w => χM w * (ρL w * (ρL w + ρU w)⁻¹)) x :=
          (hχM_sm x).mul ((hρL_sm x).mul hinv)
        simpa only [div_eq_mul_inv] using hm
      refine hsm_at.congr_of_eventuallyEq (Filter.mem_of_superset (hUpos_open.mem_nhds hpos) fun w _ => ?_)
      show h w = χM w * (ρL w / (ρL w + ρU w))
      dsimp only [h]; split_ifs with hw
      · rfl
      · rw [hχM_zero w (fun hi => hw (interior_subset hi)),zero_mul]
    · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.mem_of_superset (hDM.isClosed.isOpen_compl.mem_nhds hx) fun w hw => by
          show h w = 0; exact if_neg hw)
  have hh_eq_on_KM {x : W U} (hx : x ∈ KM) : h x = ρL x / (ρL x + ρU x) := by
    dsimp only [h]; rw [if_pos (interior_subset (hKMD hx)),hχM_one x hx,one_mul]
  -- Shrink K1_v, K2_v inside interior KM ∩ interior K1_in (resp. interior K2_in)
  obtain ⟨K1_lock,hK1l,hS1_l,hK1l_sub⟩ := exists_compact_between hS1_comp (isOpen_interior.inter isOpen_interior)
    (subset_inter (fun x hx => hMK (M.side_in (hside_dec.2.2.2 ▸ Or.inl hx))) hS1_i)
  obtain ⟨K1_lock2,hK1l2,hS1_l2,hK1l2_sub⟩ := exists_compact_between hS1_comp isOpen_interior hS1_l
  obtain ⟨K2_lock,hK2l,hS2_l,hK2l_sub⟩ := exists_compact_between hS2_comp (isOpen_interior.inter isOpen_interior)
    (subset_inter (fun x hx => hMK (M.side_in (hside_dec.2.2.2 ▸ Or.inr hx))) hS2_i)
  obtain ⟨K2_lock2,hK2l2,hS2_l2,hK2l2_sub⟩ := exists_compact_between hS2_comp isOpen_interior hS2_l
  have hK1_on_h : ∀ x ∈ K1_lock, h x = bevelHeight true (B1.depths.cut x,ridgeDepth O i j1.1 x) := fun x hx => by
    rw [hh_eq_on_KM (interior_subset (hK1l_sub hx).1),hρL_1 x (interior_subset (hK1l_sub hx).2),
      hρU_1 x (interior_subset (hK1l_sub hx).2)]
    simp only [bevelHeight,bevelHeightSum,ite_true,ite_false,d1L,d1U]; ring
  have hK2_on_h (hnL : 0 < cutIndex O i S.lowerCut) : ∀ x ∈ K2_lock,
      h x = bevelHeight false ((chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut x,ridgeDepth O i (!S.lowerEnd) x) := fun x hx => by
    rw [hh_eq_on_KM (interior_subset (hK2l_sub hx).1),hρL_2 x (interior_subset (hK2l_sub hx).2),
      hρU_2 x (interior_subset (hK2l_sub hx).2)]
    have hd2e : d2L x = (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut x := by dsimp only [d2L]; rw [dif_pos hnL]
    rw [hd2e]; simp [bevelHeight,bevelHeightSum,d2U]; ring
  -- Check h on M.carrier, lower, upper, side, and surjectivity on M.boundary
  have hh_rng : ∀ x ∈ M.carrier, h x ∈ Icc (0:ℝ) 1 := fun x hx => by
    rw [hh_eq_on_KM (interior_subset (hMK hx))]
    have hpos : 0 < ρL x + ρU x := hM_Upos hx; have h1 := hρL_nn x hx; have h2 := hρU_nn x hx
    exact ⟨div_nonneg h1 hpos.le,(div_le_one hpos).2 (by linarith)⟩
  have hh_low_iff : ∀ x ∈ M.carrier, h x = 0 ↔ x ∈ M.lower := fun x hx => by
    have hpos : 0 < ρL x + ρU x := hM_Upos hx
    rw [hh_eq_on_KM (interior_subset (hMK hx)),div_eq_zero_iff,or_iff_left hpos.ne',hρL_zero x hx]
  have hh_high_iff : ∀ x ∈ M.carrier, h x = 1 ↔ x ∈ M.upper := fun x hx => by
    have hpos : 0 < ρL x + ρU x := hM_Upos hx
    rw [hh_eq_on_KM (interior_subset (hMK hx)),div_eq_one_iff_eq hpos.ne']
    exact (show ρL x = ρL x + ρU x ↔ ρU x = 0 by constructor <;> intro he <;> linarith).trans (hρU_zero x hx)
  have hh_side : ∀ x : M.side, h x.val = ((M.side_chart x).2 : ℝ) := fun x => by
    have hmem : x.val ∈ S1 ∪ S2 := hside_dec.2.2.2 ▸ x.property
    rcases hmem with h1 | h2
    · rw [hK1_on_h x.val (interior_subset (hS1_l h1))]
      exact (hlow_f x.val (hside_dec.1 h1)).2.2.2.2 x.property
    · by_cases hnL : 0 < cutIndex O i S.lowerCut
      · rw [hK2_on_h hnL x.val (interior_subset (hS2_l h2))]
        exact (chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL) x.val (hside_dec.2.1 hnL h2)).2.2.2.2 x.property
      · change x.val ∈ (rawMotionAt O i).finish '' S.highBand.mark.side at h2
        rw [hside_dec.2.2.1 hnL] at h2; exact h2.elim
  have hh_low_germ : ∀ x ∈ M.lower \ M.side,
      (∀ᶠ y in 𝓝 x, y ∈ M.carrier ↔ 0 ≤ h y) ∧ Surjective (mfderiv nativeModel 𝓘(ℝ) h x) := by
    intro x hx
    have hxM : x ∈ M.carrier := M.lower_in hx.1
    have hpos : 0 < ρL x + ρU x := hM_Upos hxM
    have hρL0 : ρL x = 0 := (hρL_zero x hxM).2 hx.1
    have hreg := hρL_reg x hx
    refine ⟨?_,?_⟩
    · filter_upwards [isOpen_interior.mem_nhds (hMK hxM),hUpos_open.mem_nhds hpos,hreg.1] with y hyK (hyP : 0 < ρL y + ρU y) hyC
      rw [hh_eq_on_KM (interior_subset hyK),div_nonneg_iff]
      refine hyC.trans ⟨fun h0 => Or.inl ⟨h0,hyP.le⟩,fun h0 => h0.elim And.left (fun h => by linarith [hyP,h.2])⟩
    · have heq : h =ᶠ[𝓝 x] fun w => ρL w / (ρL w + ρU w) :=
        Filter.mem_of_superset (isOpen_interior.mem_nhds (hMK hxM)) fun w hw => hh_eq_on_KM (interior_subset hw)
      have hdiv := (((hρL_sm x).mdifferentiableAt (by simp)).hasMFDerivAt.div
        (((hρL_sm x).add (hρU_sm x)).mdifferentiableAt (by simp)).hasMFDerivAt hpos.ne').congr_of_eventuallyEq heq
      have hmf : mvfderiv nativeModel h x = (ρL x + ρU x)⁻¹ • mvfderiv nativeModel ρL x := by
        apply ContinuousLinearMap.ext; intro v
        have hv := congrArg (fun L => L v) hdiv.mfderiv
        change mvfderiv nativeModel h x v = (ρL x + ρU x)⁻¹ * mvfderiv nativeModel ρL x v
        rw [show mvfderiv nativeModel h x v = mfderiv nativeModel 𝓘(ℝ) h x v from rfl,hv]
        simp only [Pi.add_apply,hρL0,zero_div,one_div]
        change (0 + ρU x)⁻¹ * mvfderiv nativeModel ρL x v - 0 * mvfderiv nativeModel (ρL + ρU) x v = _
        ring
      exact surj_of_smul_eq (inv_ne_zero hpos.ne') hmf hreg.2
  have hh_high_germ : ∀ x ∈ M.upper \ M.side,
      (∀ᶠ y in 𝓝 x, y ∈ M.carrier ↔ h y ≤ 1) ∧ Surjective (mfderiv nativeModel 𝓘(ℝ) h x) := by
    intro x hx
    have hxM : x ∈ M.carrier := M.upper_in hx.1
    have hpos : 0 < ρL x + ρU x := hM_Upos hxM
    have hρU0 : ρU x = 0 := (hρU_zero x hxM).2 hx.1
    have hreg := hρU_reg x hx
    refine ⟨?_,?_⟩
    · filter_upwards [isOpen_interior.mem_nhds (hMK hxM),hUpos_open.mem_nhds hpos,hreg.1] with y hyK (hyP : 0 < ρL y + ρU y) hyC
      rw [hh_eq_on_KM (interior_subset hyK),div_le_one hyP]
      exact hyC.trans (by constructor <;> intro h0 <;> linarith)
    · have heq : h =ᶠ[𝓝 x] fun w => 1 - ρU w / (ρL w + ρU w) :=
        Filter.mem_of_superset (inter_mem (isOpen_interior.mem_nhds (hMK hxM)) (hUpos_open.mem_nhds hpos)) fun w ⟨hwK,(hwP : 0 < ρL w + ρU w)⟩ => by
          show h w = 1 - ρU w / (ρL w + ρU w)
          rw [hh_eq_on_KM (interior_subset hwK)]; field_simp [hwP.ne']; ring
      have hdiv := ((hρU_sm x).mdifferentiableAt (by simp)).hasMFDerivAt.div
        (((hρL_sm x).add (hρU_sm x)).mdifferentiableAt (by simp)).hasMFDerivAt hpos.ne'
      have hsub := ((hasMFDerivAt_const (I := nativeModel) (I' := 𝓘(ℝ)) (1 : ℝ) x).sub hdiv).congr_of_eventuallyEq heq
      have hmf : mvfderiv nativeModel h x = (-(ρL x + ρU x)⁻¹) • mvfderiv nativeModel ρU x := by
        apply ContinuousLinearMap.ext; intro v
        have hv := congrArg (fun L => L v) hsub.mfderiv
        change mvfderiv nativeModel h x v = (-(ρL x + ρU x)⁻¹) * mvfderiv nativeModel ρU x v
        rw [show mvfderiv nativeModel h x v = mfderiv nativeModel 𝓘(ℝ) h x v from rfl,hv]
        simp only [Pi.add_apply,hρU0,zero_div,one_div]
        change 0 - ((ρL x + 0)⁻¹ * mvfderiv nativeModel ρU x v - 0 * mvfderiv nativeModel (ρL + ρU) x v) = _
        ring
      exact surj_of_smul_eq (neg_ne_zero.2 (inv_ne_zero hpos.ne')) hmf hreg.2
  -- Derivatives of h along bevelVertField on interior K1_lock and interior K2_lock
  have hV1_rate : ∀ x ∈ interior K1_lock, mvfderiv nativeModel h x (bevelVertField B1 true x) = -1 := by
    intro x hx
    have hbox : x ∈ B1.localBox.region := hK1oU (interior_subset (hK1io (interior_subset (hK1l_sub (interior_subset hx)).2)))
    have hpos : 0 < ρL x + ρU x := hDMU (interior_subset (hKMD (interior_subset (hK1l_sub (interior_subset hx)).1)))
    have hSpos : bevelHeightSum true (B1.depths.cut x,ridgeDepth O i j1.1 x) ≠ 0 := by
      rw [hρL_1 x (interior_subset (hK1l_sub (interior_subset hx)).2),hρU_1 x (interior_subset (hK1l_sub (interior_subset hx)).2)] at hpos
      simp only [bevelHeightSum,ite_true,ite_false,d1L,d1U] at hpos ⊢; linarith
    have heq : h =ᶠ[𝓝 x] fun w => bevelHeight true (B1.depths.cut w,ridgeDepth O i j1.1 w) :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hx) fun w hw => hK1_on_h w (interior_subset hw)
    change mfderiv nativeModel 𝓘(ℝ) h x (bevelVertField B1 true x) = -1
    rw [heq.mfderiv_eq]; exact (bevelVertField_derivs B1 true (actualRidgeBox_region_sub B1 hbox) hSpos).2
  let V2 : NativeField U := if hnL : 0 < cutIndex O i S.lowerCut then bevelVertField (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL) false else fun _ => 0
  have hV2_sm : ContMDiff nativeModel nativeModel.tangent ∞ (fun x => (⟨x,V2 x⟩ : TangentBundle nativeModel (W U))) := by
    dsimp only [V2]; split_ifs with hnL; exact bevelVertField_smooth _ false; exact contMDiff_zeroSection ℝ (TangentSpace nativeModel)
  have hV2_rate : ∀ x ∈ interior K2_lock, mvfderiv nativeModel h x (V2 x) = -1 := by
    intro x hx
    by_cases hnL : 0 < cutIndex O i S.lowerCut
    · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
      have hbox : x ∈ B2.localBox.region := by
        have hu := hK2oU (interior_subset (hK2io (interior_subset (hK2l_sub (interior_subset hx)).2)))
        simpa only [U2,dif_pos hnL] using hu
      have hpos : 0 < ρL x + ρU x := hDMU (interior_subset (hKMD (interior_subset (hK2l_sub (interior_subset hx)).1)))
      have hSpos : bevelHeightSum false (B2.depths.cut x,ridgeDepth O i (!S.lowerEnd) x) ≠ 0 := by
        rw [hρL_2 x (interior_subset (hK2l_sub (interior_subset hx)).2),hρU_2 x (interior_subset (hK2l_sub (interior_subset hx)).2)] at hpos
        have hd2e : d2L x = B2.depths.cut x := by dsimp only [d2L]; rw [dif_pos hnL]
        rw [hd2e] at hpos; simp only [bevelHeightSum,Bool.false_eq_true,ite_false,d2U] at hpos ⊢; linarith
      have heq : h =ᶠ[𝓝 x] fun w => bevelHeight false (B2.depths.cut w,ridgeDepth O i (!S.lowerEnd) w) :=
        Filter.mem_of_superset (isOpen_interior.mem_nhds hx) fun w hw => hK2_on_h hnL w (interior_subset hw)
      have hV2e : V2 x = bevelVertField B2 false x := by dsimp only [V2]; rw [dif_pos hnL]
      change mfderiv nativeModel 𝓘(ℝ) h x (V2 x) = -1
      rw [heq.mfderiv_eq,hV2e]; exact (bevelVertField_derivs B2 false (actualRidgeBox_region_sub B2 hbox) hSpos).2
    · have hU2e : U2 = ∅ := dif_neg hnL
      have hxU := hK2oU (interior_subset (hK2io (interior_subset (hK2l_sub (interior_subset hx)).2)))
      rw [hU2e] at hxU; exact hxU.elim
  have hM_bdry_in : M.boundary ⊆ M.carrier := by
    rw [M.boundary_eq]; exact union_subset (union_subset M.lower_in M.side_in) M.upper_in
  have hM_bdry_comp : IsCompact M.boundary := by
    rw [M.boundary_eq]; exact (M.lower_compact.union M.side_compact).union M.upper_compact
  -- Glue global smooth vertical field V_nat
  have hbdry_loc : ∀ x ∈ M.boundary, ∃ Wx ∈ 𝓝 x, ∃ Lx : NativeField U,
      ContMDiffOn nativeModel nativeModel.tangent ∞ (fun y => (⟨y,Lx y⟩ : TangentBundle nativeModel (W U))) Wx ∧
      ∀ y ∈ Wx, mvfderiv nativeModel h y (Lx y) = -1 := by
    intro x hx
    by_cases hs : x ∈ M.side
    · rcases (hside_dec.2.2.2 ▸ hs : x ∈ S1 ∪ S2) with h1 | h2
      · exact ⟨interior K1_lock,isOpen_interior.mem_nhds (hS1_l h1),bevelVertField B1 true,
          (bevelVertField_smooth B1 true).contMDiffOn,hV1_rate⟩
      · exact ⟨interior K2_lock,isOpen_interior.mem_nhds (hS2_l h2),V2,hV2_sm.contMDiffOn,hV2_rate⟩
    · rw [M.boundary_eq] at hx
      have hsurj : Surjective (mfderiv nativeModel 𝓘(ℝ) h x) := by
        rcases hx with (hl | hs') | hu
        · exact (hh_low_germ x ⟨hl,hs⟩).2
        · exact (hs hs').elim
        · exact (hh_high_germ x ⟨hu,hs⟩).2
      exact local_unit_field_of_surj hh_sm (mark_free_off_physical O i (hfree (hM_bdry_in (M.boundary_eq ▸ hx)))) hsurj
  -- Open neighborhood W_all of M.boundary ∪ K1_lock2 ∪ K2_lock2 inside freeBand O i
  let Wall : Set (W U) := {x ∈ freeBand O i | ∃ Wx ∈ 𝓝 x, ∃ Lx : NativeField U,
    ContMDiffOn nativeModel nativeModel.tangent ∞ (fun y => (⟨y,Lx y⟩ : TangentBundle nativeModel (W U))) Wx ∧
    ∀ y ∈ Wx, mvfderiv nativeModel h y (Lx y) = -1}
  have hWall_open : IsOpen Wall := isOpen_iff_mem_nhds.2 fun x ⟨hxf,Wx,hWx,Lx,hLx,hLr⟩ => by
    obtain ⟨Ux,hUx_sub,hUx_open,hxUx⟩ := mem_nhds_iff.1 hWx
    exact Filter.mem_of_superset ((hUx_open.inter (freeBand_open O i)).mem_nhds ⟨hxUx,hxf⟩) fun y ⟨hyU,hyf⟩ =>
      ⟨hyf,Ux,hUx_open.mem_nhds hyU,Lx,hLx.mono hUx_sub,fun w hw => hLr w (hUx_sub hw)⟩
  have hBK_in_Wall : M.boundary ∪ K1_lock2 ∪ K2_lock2 ⊆ Wall := by
    rintro x ((hxb | hx1) | hx2)
    · exact ⟨hfree (hM_bdry_in hxb),hbdry_loc x hxb⟩
    · exact ⟨hB1_free (hK1oU (interior_subset (hK1io (interior_subset (hK1l_sub (interior_subset (hK1l2_sub hx1))).2)))),
        interior K1_lock,isOpen_interior.mem_nhds (hK1l2_sub hx1),bevelVertField B1 true,(bevelVertField_smooth B1 true).contMDiffOn,hV1_rate⟩
    · exact ⟨hU2_free (hK2oU (interior_subset (hK2io (interior_subset (hK2l_sub (interior_subset (hK2l2_sub hx2))).2)))),
        interior K2_lock,isOpen_interior.mem_nhds (hK2l2_sub hx2),V2,hV2_sm.contMDiffOn,hV2_rate⟩
  have hBK_comp : IsCompact (M.boundary ∪ K1_lock2 ∪ K2_lock2) := (hM_bdry_comp.union hK1l2).union hK2l2
  obtain ⟨Kbdry,hKbdry,hBK_Kb,hKb_W⟩ := exists_compact_between hBK_comp hWall_open hBK_in_Wall
  obtain ⟨Cfree,hCfree,hKb_Cf,hCf_free⟩ := exists_compact_between hKbdry (freeBand_open O i) (hKb_W.trans fun _ h => h.1)
  have hdis_l2 : Disjoint K1_lock2 K2_lock2 := hdis12.mono
    (fun x hx => hK1oU (interior_subset (hK1io (interior_subset (hK1l_sub (interior_subset (hK1l2_sub hx))).2))))
    (fun x hx => hK2oU (interior_subset (hK2io (interior_subset (hK2l_sub (interior_subset (hK2l2_sub hx))).2))))
  let T (x : W U) : Set (TangentSpace nativeModel x) :=
    if x ∈ K1_lock2 then {bevelVertField B1 true x}
    else if x ∈ K2_lock2 then {V2 x}
    else if x ∈ Kbdry then {v | mvfderiv nativeModel h x v = -1}
    else if x ∈ interior Cfree then univ
    else {0}
  have hconv (x : W U) : Convex ℝ (T x) := by
    by_cases h1 : x ∈ K1_lock2; · simp [T,h1]
    by_cases h2 : x ∈ K2_lock2; · simp [T,h1,h2]
    by_cases h3 : x ∈ Kbdry
    · simp only [T,h1,h2,h3,ite_false,ite_true]
      exact (convex_singleton (-1 : ℝ)).linear_preimage (mvfderiv nativeModel h x).toLinearMap
    by_cases h4 : x ∈ interior Cfree; · simp [T,h1,h2,h3,h4,convex_univ]
    · simp [T,h1,h2,h3,h4]
  have hloc_V (x : W U) : ∃ J ∈ 𝓝 x, ∃ L : NativeField U,
      ContMDiffOn nativeModel nativeModel.tangent ∞ (fun y => (⟨y,L y⟩ : TangentBundle nativeModel (W U))) J ∧
      ∀ y ∈ J, L y ∈ T y := by
    by_cases h1 : x ∈ K1_lock2
    · refine ⟨interior K1_lock ∩ K2_lock2ᶜ ∩ interior Cfree,
        inter_mem (inter_mem (isOpen_interior.mem_nhds (hK1l2_sub h1)) (hK2l2.isClosed.isOpen_compl.mem_nhds (disjoint_left.1 hdis_l2 h1)))
          (isOpen_interior.mem_nhds (hKb_Cf (interior_subset (hBK_Kb (Or.inl (Or.inr h1)))))),
        bevelVertField B1 true,(bevelVertField_smooth B1 true).contMDiffOn,fun y hy => ?_⟩
      by_cases hy1 : y ∈ K1_lock2; · simp [T,hy1]
      have hy2 : y ∉ K2_lock2 := hy.1.2
      by_cases hy3 : y ∈ Kbdry; · simp [T,hy1,hy2,hy3,hV1_rate y hy.1.1]
      · simp [T,hy1,hy2,hy3,hy.2]
    by_cases h2 : x ∈ K2_lock2
    · refine ⟨interior K2_lock ∩ K1_lock2ᶜ ∩ interior Cfree,
        inter_mem (inter_mem (isOpen_interior.mem_nhds (hK2l2_sub h2)) (hK1l2.isClosed.isOpen_compl.mem_nhds (disjoint_right.1 hdis_l2 h2)))
          (isOpen_interior.mem_nhds (hKb_Cf (interior_subset (hBK_Kb (Or.inr h2))))),
        V2,hV2_sm.contMDiffOn,fun y hy => ?_⟩
      have hy1 : y ∉ K1_lock2 := hy.1.2
      by_cases hy2 : y ∈ K2_lock2; · simp [T,hy1,hy2]
      by_cases hy3 : y ∈ Kbdry; · simp [T,hy1,hy2,hy3,hV2_rate y hy.1.1]
      · simp [T,hy1,hy2,hy3,hy.2]
    by_cases h3 : x ∈ Kbdry
    · obtain ⟨_,Wx,hWx,Lx,hLx,hLr⟩ := hKb_W h3
      refine ⟨Wx ∩ (K1_lock2 ∪ K2_lock2)ᶜ ∩ interior Cfree,
        inter_mem (inter_mem hWx ((hK1l2.isClosed.union hK2l2.isClosed).isOpen_compl.mem_nhds (fun h => h.elim h1 h2)))
          (isOpen_interior.mem_nhds (hKb_Cf h3)),Lx,hLx.mono (inter_subset_left.trans inter_subset_left),fun y hy => ?_⟩
      have hy1 : y ∉ K1_lock2 := fun h => hy.1.2 (Or.inl h)
      have hy2 : y ∉ K2_lock2 := fun h => hy.1.2 (Or.inr h)
      by_cases hy3 : y ∈ Kbdry; · simp [T,hy1,hy2,hy3,hLr y hy.1.1]
      · simp [T,hy1,hy2,hy3,hy.2]
    · refine ⟨Kbdryᶜ,hKbdry.isClosed.isOpen_compl.mem_nhds h3,fun _ => 0,
        (contMDiff_zeroSection ℝ (TangentSpace nativeModel)).contMDiffOn,fun y hy => ?_⟩
      have hy1 : y ∉ K1_lock2 := fun h => hy (interior_subset (hBK_Kb (Or.inl (Or.inr h))))
      have hy2 : y ∉ K2_lock2 := fun h => hy (interior_subset (hBK_Kb (Or.inr h)))
      by_cases hy4 : y ∈ interior Cfree <;> simp [T,hy1,hy2,show y ∉ Kbdry from hy,hy4]
  obtain ⟨sV,hsV⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (I := nativeModel) (n := (⊤ : ℕ∞)) (F_fiber := ShellE) (TangentSpace nativeModel) T hconv hloc_V
  let Vnat : NativeField U := fun x => sV x
  have hV_zero : ∀ x ∉ interior Cfree, Vnat x = 0 := fun x hx => by
    have hnx : x ∉ Kbdry := fun h => hx (hKb_Cf h)
    have h1 : x ∉ K1_lock2 := fun h => hnx (interior_subset (hBK_Kb (Or.inl (Or.inr h))))
    have h2 : x ∉ K2_lock2 := fun h => hnx (interior_subset (hBK_Kb (Or.inr h)))
    simpa [Vnat,T,h1,h2,hnx,hx] using hsV x
  have hV_supp : tsupport Vnat ⊆ Cfree := closure_minimal (fun x hx => by
    by_contra hxc; exact hx (hV_zero x (fun hi => hxc (interior_subset hi)))) hCfree.isClosed
  have hV_comp : IsCompact (tsupport Vnat) := hCfree.of_isClosed_subset isClosed_closure hV_supp
  have hV_away : Disjoint (tsupport Vnat) (cylinderBoundary U) := disjoint_left.2 fun x hx hb =>
    mark_free_off_physical O i (hCf_free (hV_supp hx)) hb
  obtain ⟨Φ⟩ := nativeFlowFamily_exists Vnat sV.contMDiff hV_comp hV_away
  have hV_on1 : ∀ x ∈ K1_lock2, Vnat x = bevelVertField B1 true x := fun x hx => by simpa [Vnat,T,hx] using hsV x
  have hV_on2 : ∀ x ∈ K2_lock2, Vnat x = V2 x := fun x hx => by
    have hn1 : x ∉ K1_lock2 := disjoint_right.1 hdis_l2 hx
    simpa [Vnat,T,hn1,hx] using hsV x
  have hV_unit : ∀ x ∈ Kbdry, mvfderiv nativeModel h x (Vnat x) = -1 := fun x hx => by
    by_cases h1 : x ∈ K1_lock2; · rw [hV_on1 x h1]; exact hV1_rate x (hK1l2_sub h1)
    by_cases h2 : x ∈ K2_lock2; · rw [hV_on2 x h2]; exact hV2_rate x (hK2l2_sub h2)
    · simpa [Vnat,T,h1,h2,hx] using hsV x
  -- Tangent curve condition for A3ProductGerm
  have htan : ∀ x ∈ M.side \ (M.lower ∪ M.upper),
      ∃ c : ℝ → W U, ContMDiff 𝓘(ℝ) fiveModel ∞ c ∧ c 0 = x ∧
        (∃ ε : ℝ, 0 < ε ∧ ∀ t, |t| < ε → c t ∈ M.side) ∧ mfderiv 𝓘(ℝ) fiveModel c 0 1 = toFiveField Vnat x := by
    rintro x ⟨hxS,hxLU⟩
    refine ⟨fun t => Φ.flow (t,x),contMDiff_native_to_five (nativeFlow_curve_smooth Φ x),Φ.zero x,?_,?_⟩
    · have h01 : h x ∈ Ioo (0:ℝ) 1 := by
        have hr := hh_rng x (M.side_in hxS)
        exact ⟨lt_of_le_of_ne hr.1 (Ne.symm fun h0 => hxLU (Or.inl ((hh_low_iff x (M.side_in hxS)).1 h0))),
          lt_of_le_of_ne hr.2 (fun h1 => hxLU (Or.inr ((hh_high_iff x (M.side_in hxS)).1 h1)))⟩
      have hcont_c : Continuous (fun t => Φ.flow (t,x)) := (nativeFlow_curve_smooth Φ x).continuous
      rcases (hside_dec.2.2.2 ▸ hxS : x ∈ S1 ∪ S2) with h1 | h2
      · obtain ⟨ε0,hε0,hstay⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hcont_c) 0 (by simpa [Φ.zero] using hS1_l2 h1)
        let ε := min ε0 (min (h x) (1 - h x))
        have hε : 0 < ε := lt_min hε0 (lt_min h01.1 (by linarith [h01.2]))
        refine ⟨ε,hε,fun t ht => ?_⟩
        have hstay_Icc : ∀ s ∈ Icc (min 0 t) (max 0 t), Φ.flow (s,x) ∈ K1_lock2 := fun s hs => interior_subset (hstay (by
          change |s - 0| < ε0; rw [sub_zero]
          have : |s| ≤ |t| := by
            rcases le_total 0 t with ht0 | ht0
            · rw [min_eq_left ht0,max_eq_right ht0] at hs; rw [abs_le,abs_of_nonneg ht0]; constructor <;> linarith [hs.1,hs.2]
            · rw [min_eq_right ht0,max_eq_left ht0] at hs; rw [abs_le,abs_of_nonpos ht0]; constructor <;> linarith [hs.1,hs.2]
          exact this.trans_lt (ht.trans_le (min_le_left _ _))))
        have hsum_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ (fun w => ridgeDepth O i j1.1 w - B1.depths.cut w) := hd1L_sm.sub B1.depths.smooth
        have hsum_d : ∀ y ∈ K1_lock2, mvfderiv nativeModel (fun w => ridgeDepth O i j1.1 w - B1.depths.cut w) y (Vnat y) = 0 := fun y hy => by
          rw [hV_on1 y hy]
          have hbox := hK1oU (interior_subset (hK1io (interior_subset (hK1l_sub (interior_subset (hK1l2_sub hy))).2)))
          have hpos : 0 < ρL y + ρU y := hDMU (interior_subset (hKMD (interior_subset (hK1l_sub (interior_subset (hK1l2_sub hy))).1)))
          have hSp : bevelHeightSum true (B1.depths.cut y,ridgeDepth O i j1.1 y) ≠ 0 := by
            rw [hρL_1 y (interior_subset (hK1l_sub (interior_subset (hK1l2_sub hy))).2),
              hρU_1 y (interior_subset (hK1l_sub (interior_subset (hK1l2_sub hy))).2)] at hpos
            simp only [bevelHeightSum,ite_true,ite_false,d1L,d1U] at hpos ⊢; linarith
          exact (bevelVertField_derivs B1 true (actualRidgeBox_region_sub B1 hbox) hSp).1
        have h0in : (0 : ℝ) ∈ Icc (min 0 t) (max 0 t) := ⟨min_le_left _ _,le_max_left _ _⟩
        have htin : t ∈ Icc (min 0 t) (max 0 t) := ⟨min_le_right _ _,le_max_right _ _⟩
        have hsum_t := nativeFlow_deriv_const Φ hsum_sm hsum_d h0in hstay_Icc t htin
        have hh_t := nativeFlow_deriv_const Φ hh_sm (fun y hy => hV_unit y (interior_subset (hBK_Kb (Or.inl (Or.inr hy))))) h0in hstay_Icc t htin
        have hbox_t : Φ.flow (t,x) ∈ B1.localBox.region := hK1oU (interior_subset (hK1io (interior_subset (hK1l_sub (interior_subset (hK1l2_sub (hstay_Icc t htin)))).2)))
        have hsum_x : ridgeDepth O i j1.1 x - B1.depths.cut x = B1.radius := ((hlow_f x (hside_dec.1 h1)).2.1.1 hxS).2
        have hsum_eq : ridgeDepth O i j1.1 (Φ.flow (t,x)) - B1.depths.cut (Φ.flow (t,x)) = B1.radius := by linarith
        have hh_eq : h (Φ.flow (t,x)) = ridgeDepth O i j1.1 (Φ.flow (t,x)) / B1.radius := by
          rw [hK1_on_h _ (interior_subset (hK1l2_sub (hstay_Icc t htin)))]; simp only [bevelHeight,bevelHeightSum,ite_true,ite_false]; rw [hsum_eq]
        have hh_rng_t : h (Φ.flow (t,x)) ∈ Icc (0:ℝ) 1 := by
          have habs := abs_lt.1 ht; have hle1 := min_le_right ε0 (min (h x) (1 - h x))
          have hle2 := min_le_left (h x) (1 - h x); have hle3 := min_le_right (h x) (1 - h x)
          constructor <;> linarith
        have hg_nn : 0 ≤ ridgeDepth O i j1.1 (Φ.flow (t,x)) := by
          have := mul_nonneg hh_rng_t.1 B1.radius_pos.le; rw [hh_eq,div_mul_cancel₀ _ B1.radius_pos.ne'] at this; exact this
        have hf_np : B1.depths.cut (Φ.flow (t,x)) ≤ 0 := by
          have := mul_le_mul_of_nonneg_right hh_rng_t.2 B1.radius_pos.le; rw [hh_eq,div_mul_cancel₀ _ B1.radius_pos.ne',one_mul] at this; linarith
        exact (hlow_f _ hbox_t).2.1.2 ⟨(hlow_f _ hbox_t).1.2 ⟨hg_nn,hf_np,hsum_eq.ge⟩,hsum_eq⟩
      · by_cases hnL : 0 < cutIndex O i S.lowerCut
        · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
          have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
          obtain ⟨ε0,hε0,hstay⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hcont_c) 0 (by simpa [Φ.zero] using hS2_l2 h2)
          let ε := min ε0 (min (h x) (1 - h x))
          have hε : 0 < ε := lt_min hε0 (lt_min h01.1 (by linarith [h01.2]))
          refine ⟨ε,hε,fun t ht => ?_⟩
          have hstay_Icc : ∀ s ∈ Icc (min 0 t) (max 0 t), Φ.flow (s,x) ∈ K2_lock2 := fun s hs => interior_subset (hstay (by
            change |s - 0| < ε0; rw [sub_zero]
            have : |s| ≤ |t| := by
              rcases le_total 0 t with ht0 | ht0
              · rw [min_eq_left ht0,max_eq_right ht0] at hs; rw [abs_le,abs_of_nonneg ht0]; constructor <;> linarith [hs.1,hs.2]
              · rw [min_eq_right ht0,max_eq_left ht0] at hs; rw [abs_le,abs_of_nonpos ht0]; constructor <;> linarith [hs.1,hs.2]
            exact this.trans_lt (ht.trans_le (min_le_left _ _))))
          have hsum_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ (fun w => ridgeDepth O i (!S.lowerEnd) w + B2.depths.cut w) := hd2U_sm.add B2.depths.smooth
          have hsum_d : ∀ y ∈ K2_lock2, mvfderiv nativeModel (fun w => ridgeDepth O i (!S.lowerEnd) w + B2.depths.cut w) y (Vnat y) = 0 := fun y hy => by
            rw [hV_on2 y hy]; have hV2e : V2 y = bevelVertField B2 false y := by dsimp only [V2]; rw [dif_pos hnL]
            rw [hV2e]
            have hbox : y ∈ B2.localBox.region := by
              have hu := hK2oU (interior_subset (hK2io (interior_subset (hK2l_sub (interior_subset (hK2l2_sub hy))).2)))
              simpa only [U2,dif_pos hnL] using hu
            have hpos : 0 < ρL y + ρU y := hDMU (interior_subset (hKMD (interior_subset (hK2l_sub (interior_subset (hK2l2_sub hy))).1)))
            have hSp : bevelHeightSum false (B2.depths.cut y,ridgeDepth O i (!S.lowerEnd) y) ≠ 0 := by
              rw [hρL_2 y (interior_subset (hK2l_sub (interior_subset (hK2l2_sub hy))).2),
                hρU_2 y (interior_subset (hK2l_sub (interior_subset (hK2l2_sub hy))).2)] at hpos
              have hd2e : d2L y = B2.depths.cut y := by dsimp only [d2L]; rw [dif_pos hnL]
              rw [hd2e] at hpos; simp only [bevelHeightSum,Bool.false_eq_true,ite_false,d2U] at hpos ⊢; linarith
            exact (bevelVertField_derivs B2 false (actualRidgeBox_region_sub B2 hbox) hSp).1
          have h0in : (0 : ℝ) ∈ Icc (min 0 t) (max 0 t) := ⟨min_le_left _ _,le_max_left _ _⟩
          have htin : t ∈ Icc (min 0 t) (max 0 t) := ⟨min_le_right _ _,le_max_right _ _⟩
          have hsum_t := nativeFlow_deriv_const Φ hsum_sm hsum_d h0in hstay_Icc t htin
          have hh_t := nativeFlow_deriv_const Φ hh_sm (fun y hy => hV_unit y (interior_subset (hBK_Kb (Or.inr hy)))) h0in hstay_Icc t htin
          have hbox_t : Φ.flow (t,x) ∈ B2.localBox.region := by
            have hu := hK2oU (interior_subset (hK2io (interior_subset (hK2l_sub (interior_subset (hK2l2_sub (hstay_Icc t htin)))).2)))
            simpa only [U2,dif_pos hnL] using hu
          have hsum_x : ridgeDepth O i (!S.lowerEnd) x + B2.depths.cut x = B2.radius := ((hhf x (hside_dec.2.1 hnL h2)).2.1.1 hxS).2
          have hsum_eq : ridgeDepth O i (!S.lowerEnd) (Φ.flow (t,x)) + B2.depths.cut (Φ.flow (t,x)) = B2.radius := by linarith
          have hh_eq : h (Φ.flow (t,x)) = B2.depths.cut (Φ.flow (t,x)) / B2.radius := by
            rw [hK2_on_h hnL _ (interior_subset (hK2l2_sub (hstay_Icc t htin)))]; simp only [bevelHeight,bevelHeightSum,Bool.false_eq_true,ite_false]; rw [hsum_eq]
          have hh_rng_t : h (Φ.flow (t,x)) ∈ Icc (0:ℝ) 1 := by
            have habs := abs_lt.1 ht; have hle1 := min_le_right ε0 (min (h x) (1 - h x))
            have hle2 := min_le_left (h x) (1 - h x); have hle3 := min_le_right (h x) (1 - h x)
            constructor <;> linarith
          have hf_nn : 0 ≤ B2.depths.cut (Φ.flow (t,x)) := by
            have := mul_nonneg hh_rng_t.1 B2.radius_pos.le; rw [hh_eq,div_mul_cancel₀ _ B2.radius_pos.ne'] at this; exact this
          have hg_nn : 0 ≤ ridgeDepth O i (!S.lowerEnd) (Φ.flow (t,x)) := by
            have := mul_le_mul_of_nonneg_right hh_rng_t.2 B2.radius_pos.le; rw [hh_eq,div_mul_cancel₀ _ B2.radius_pos.ne',one_mul] at this; linarith
          exact (hhf _ hbox_t).2.1.2 ⟨(hhf _ hbox_t).1.2 ⟨hg_nn,hf_nn,hsum_eq.ge⟩,hsum_eq⟩
        · change x ∈ (rawMotionAt O i).finish '' S.highBand.mark.side at h2
          rw [hside_dec.2.2.1 hnL] at h2; exact h2.elim
    · have hmd := ((nativeFlow_curve_smooth Φ x) 0).mdifferentiableAt (by simp)
      have hv0 : mfderiv 𝓘(ℝ) nativeModel (fun t => Φ.flow (t,x)) 0 1 = Vnat (Φ.flow (0,x)) := by
        rw [(Φ.integral x 0).mfderiv]; change (1 : ℝ) • Vnat (Φ.flow (0,x)) = Vnat (Φ.flow (0,x)); exact one_smul ℝ _
      have h5 := mfderiv_toFiveField hmd hv0
      rwa [Φ.zero] at h5
  refine ⟨⟨⟨h,hh_sm,hh_rng,fun x hx => (hh_low_iff x (M.lower_in hx)).2 hx,fun x hx => (hh_high_iff x (M.upper_in hx)).2 hx,
    hh_side,toFiveField Vnat,toFiveField_smooth Vnat sV.contMDiff,htan⟩,
    Vnat,rfl,sV.contMDiff,hV_comp,hV_supp.trans hCf_free,Φ,Kbdry,hKbdry,
    fun x hx => hBK_Kb (Or.inl (Or.inl hx)),hKb_W.trans fun _ h => h.1,hV_unit,hh_low_iff,hh_high_iff,hh_low_germ,hh_high_germ,
    K1_lock2,hK1l2,hS1_l2,fun x hx => hK1oU (interior_subset (hK1io (interior_subset (hK1l_sub (interior_subset (hK1l2_sub hx))).2))),
    fun x hx => interior_subset (hBK_Kb (Or.inl (Or.inr hx))),fun x hx => hK1_on_h x (interior_subset (hK1l2_sub hx)),hV_on1,
    K2_lock2,hK2l2,fun x hx => interior_subset (hBK_Kb (Or.inr hx)),hdis_l2,
    fun hnl => by
      have hU2e : U2 = ∅ := dif_neg hnl
      exact subset_empty_iff.1 fun x hx => hU2e ▸ hK2oU (interior_subset (hK2io (interior_subset (hK2l_sub (interior_subset (hK2l2_sub hx))).2))),
    fun hnL => ⟨hS2_l2,fun x hx => by
        have hu := hK2oU (interior_subset (hK2io (interior_subset (hK2l_sub (interior_subset (hK2l2_sub hx))).2)))
        simpa only [U2,dif_pos hnL] using hu,
      fun x hx => hK2_on_h hnL x (interior_subset (hK2l2_sub hx)),
      fun x hx => by rw [hV_on2 x hx]; dsimp only [V2]; rw [dif_pos hnL]⟩⟩⟩

theorem yChamber_flowData (O : AnchoredOutput seed) (i : ℕ) :
    Nonempty (ChamberFlowData O i (ySpec O i) (ySpec_upperCut_pos O i)) :=
  chamberFlowData_exists O i (ySpec O i) (ySpec_upperCut_pos O i) ((canonical_selection O).1.2.2.1 i).1
    (ySpec_bevel_cross O i).1 (fun _ => (ySpec_bevel_cross O i).2) (yChamber_in_freeBand O i)
    (fun y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).1)
    (fun _ y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).1)
    (yChamber_local_face O i).1 (yChamber_local_face O i).2

theorem qChamber_flowData (O : AnchoredOutput seed) (i : ℕ) :
    Nonempty (ChamberFlowData O i (qSpec O i) (qSpec_upperCut_pos O i)) :=
  chamberFlowData_exists O i (qSpec O i) (qSpec_upperCut_pos O i) ((canonical_selection O).1.2.2.1 i).2.1
    (qSpec_bevel_cross O i).1 (fun _ => (qSpec_bevel_cross O i).2) (qChamber_in_freeBand O i)
    (fun y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).2.1)
    (fun _ y hy => (rawYQZ_read _ (chosenClearance_spec O i _).2.2 hy).2.1)
    (qChamber_local_face O i).1 (qChamber_local_face O i).2

end Poincare4D.H2N
