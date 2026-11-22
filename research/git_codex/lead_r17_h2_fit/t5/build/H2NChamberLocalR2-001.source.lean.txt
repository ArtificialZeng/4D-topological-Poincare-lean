import H2NChamberFacesR2

/-! T2 (layer 3b): exact box-local reads for `S.highBand`, side-box decomposition,
and local regular defining functions at every off-side face point of `yChamber` and `qChamber`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Exact box-local face & side-height read for `S.highBand` (`capLower = false`). -/
theorem chamber_highBand_faces (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hn : 0 < cutIndex O i S.lowerCut) (hcross : sameMark O i (!S.lowerEnd,S.lowerCut) = false)
    (hraw : ∀ y ∈ chosenClearance O i (!S.lowerEnd,S.lowerCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i (!S.lowerEnd) y ∧ 0 ≤ (chosenBox O i (!S.lowerEnd,S.lowerCut) hn).depths.cut y) :
    let j := (!S.lowerEnd,S.lowerCut)
    let B := chosenBox O i j hn
    let M := markImage (rawMotionAt O i) S.rawMarking
    ∀ x ∈ B.localBox.region,
      (x ∈ M.carrier ↔ 0 ≤ ridgeDepth O i j.1 x ∧ 0 ≤ B.depths.cut x ∧ B.radius ≤ ridgeDepth O i j.1 x + B.depths.cut x) ∧
      (x ∈ M.side ↔ x ∈ M.carrier ∧ ridgeDepth O i j.1 x + B.depths.cut x = B.radius) ∧
      (x ∈ M.lower ↔ x ∈ M.carrier ∧ B.depths.cut x = 0) ∧
      (x ∈ M.upper ↔ x ∈ M.carrier ∧ ridgeDepth O i j.1 x = 0) ∧
      (∀ hx : x ∈ M.side, bevelHeight false (B.depths.cut x,ridgeDepth O i j.1 x) = ((M.side_chart ⟨x,hx⟩).2 : ℝ)) := by
  dsimp only; let j := (!S.lowerEnd,S.lowerCut); let B := chosenBox O i j hn
  let M := markImage (rawMotionAt O i) S.rawMarking; let hC := (chosenClearance_spec O i j).2.2
  intro x hx
  obtain ⟨y,hy,hxy,hfx,hg_iff,hg0_iff⟩ := chamber_bevelBox_pre O i j hn hcross hx
  have hcar : x ∈ M.carrier ↔ 0 ≤ ridgeDepth O i j.1 x ∧ 0 ≤ B.depths.cut x ∧ B.radius ≤ ridgeDepth O i j.1 x + B.depths.cut x := by
    have h1 : x ∈ M.carrier ↔ y ∈ S.carrier :=
      ⟨fun ⟨z,hz,he⟩ => (rawMotionAt O i).injective 1 (he.trans hxy.symm) ▸ hz,fun hyS => ⟨y,hyS,hxy⟩⟩
    rw [h1,hraw y (B.source_within hy),hg_iff,← hfx]
    constructor
    · rintro ⟨hg,hf⟩; rw [bevelRise,abs_of_nonneg hf,max_le_iff] at hg; exact ⟨hg.1,hf,by linarith [hg.2]⟩
    · rintro ⟨hg,hf,hs⟩; refine ⟨?_,hf⟩; rw [bevelRise,abs_of_nonneg hf,max_le_iff]; exact ⟨hg,by linarith⟩
  have hhigh_band : S.highBand = sideBandOfBox B hC false (fun _ hz hg hf => S.readLower _ hC hz hg hf) := by
    dsimp only [ChamberSpec.highBand]; rw [dite_eq_left hn]
  have hhigh_side_iff : y ∈ S.highBand.mark.side ↔
      ridgeDepth O i j.1 y = 0 ∧ 0 ≤ B.depths.cut y ∧ B.depths.cut y ≤ B.radius := by
    rw [hhigh_band]; dsimp only [sideBandOfBox,productMarking]
    let K := ridgeAt O i j; let : CompactSpace K := isCompact_iff_compactSpace.mp (ridgeAt_compact O i j)
    let l := bevelLine false B.radius
    have hl : ∀ t, l t ∈ depthBox B.scale := bevelLine_inBox false B.radius_pos (by linarith [B.radius_pos,B.radius_small])
    constructor
    · rintro ⟨⟨k,t⟩,hkt⟩; have hrd := stripParam_read B.localBox l hl (k,t); rw [hkt] at hrd
      have h1 : B.depths.cut y = B.radius * (t : ℝ) := by simpa [l,bevelLine] using congrArg Prod.fst hrd
      have h2 : ridgeDepth O i j.1 y = 0 := by simpa [l,bevelLine] using congrArg Prod.snd hrd
      exact ⟨h2,by nlinarith [B.radius_pos,t.property.1],by nlinarith [B.radius_pos,t.property.2]⟩
    · rintro ⟨hg0,hf1,hf2⟩
      let t : unitInterval := ⟨B.depths.cut y / B.radius,
        ⟨div_nonneg hf1 B.radius_pos.le, (div_le_one B.radius_pos).2 hf2⟩⟩
      let E := B.localBox.prodChart
      have hEy : E y = ((E y).1,l t) := Prod.ext rfl (Prod.ext (by
        change B.depths.cut y = (bevelLine false B.radius t).1
        dsimp [bevelLine,t]; field_simp [B.radius_pos.ne']; ring) (by
        change ridgeDepth O i j.1 y = (bevelLine false B.radius t).2; simpa [bevelLine] using hg0))
      exact ⟨((E y).1,t),by change E.symm ((E y).1,l t) = y; rw [← hEy,E.left_inv hy]⟩
  have hncap : y ∉ capAt O i S.lowerEnd S.carrier := by
    have h := capAt_off_ridgeRegion O i (!S.lowerEnd) (S := S.carrier) (hC (B.source_within hy)).1
    rwa [Bool.not_not] at h
  have hnot_low : y ∉ S.lowBand.mark.side := fun hh => hncap (S.lowBand.carrier_in (S.lowBand.side_eq ▸ hh))
  have hside : x ∈ M.side ↔ x ∈ M.carrier ∧ ridgeDepth O i j.1 x + B.depths.cut x = B.radius := by
    have h1 : x ∈ M.side ↔ y ∈ S.highBand.mark.side :=
      (⟨fun ⟨z,hz,he⟩ => (rawMotionAt O i).injective 1 (he.trans hxy.symm) ▸ hz,fun hyS => ⟨y,hyS,hxy⟩⟩ :
        x ∈ M.side ↔ y ∈ S.lowBand.mark.side ∪ S.highBand.mark.side).trans (or_iff_right hnot_low)
    rw [h1,hhigh_side_iff,hcar,hg0_iff,← hfx]
    constructor
    · rintro ⟨hge,hf1,hf2⟩; rw [bevelRise,abs_of_nonneg hf1,max_eq_right (by linarith)] at hge
      exact ⟨⟨by linarith,hf1,by linarith⟩,by linarith⟩
    · rintro ⟨⟨hg,hf,hs⟩,heq⟩; rw [bevelRise,abs_of_nonneg hf,max_eq_right (by linarith)]
      exact ⟨by linarith,hf,by linarith⟩
  have hlow : x ∈ M.lower ↔ x ∈ M.carrier ∧ B.depths.cut x = 0 := by
    have h1 : x ∈ M.lower ↔ y ∈ S.lowerFace :=
      ⟨fun ⟨z,hz,he⟩ => (rawMotionAt O i).injective 1 (he.trans hxy.symm) ▸ hz,fun hyL => ⟨y,hyL,hxy⟩⟩
    rw [h1,ChamberSpec.lowerFace,mem_union,or_iff_left fun h => hncap h.1,rawCut_box_iff O i j hn hy,hg_iff,hcar,← hfx]
    constructor
    · rintro ⟨hg,hf0⟩; rw [hf0,bevelRise,abs_zero,sub_zero,max_eq_right B.radius_pos.le] at hg
      exact ⟨⟨by linarith [B.radius_pos],hf0.ge,by linarith⟩,hf0⟩
    · rintro ⟨⟨hg,_,hs⟩,hf0⟩; refine ⟨?_,hf0⟩
      rw [hf0,bevelRise,abs_zero,sub_zero,max_eq_right B.radius_pos.le]; linarith
  have hupp : x ∈ M.upper ↔ x ∈ M.carrier ∧ ridgeDepth O i j.1 x = 0 := by
    have h1 : x ∈ M.upper ↔ y ∈ S.upperFace :=
      ⟨fun ⟨z,hz,he⟩ => (rawMotionAt O i).injective 1 (he.trans hxy.symm) ▸ hz,fun hyU => ⟨y,hyU,hxy⟩⟩
    have hncut : y ∉ rawCut O i S.upperCut := otherCut_off_germ O i S.cut_ne.symm (hC (B.source_within hy))
    rw [h1,ChamberSpec.upperFace,mem_union,or_iff_right hncut,hhigh_band]; dsimp only [sideBandOfBox]
    change (y ∈ capAt O i (!S.lowerEnd) S.carrier ∧ ¬ (y ∈ B.localBox.region ∧ B.depths.cut y ∈ Ioo (-B.radius) B.radius)) ↔ _
    rw [hcar,capAt,mem_inter_iff,mem_preimage,mem_singleton_iff,hraw y (B.source_within hy),hg0_iff,← hfx]
    have hyB : y ∈ B.localBox.region := hy
    simp only [hyB,true_and,mem_Ioo,not_and_or,not_lt]
    constructor
    · rintro ⟨⟨⟨_,hf⟩,hge⟩,hcr⟩
      have hf' : B.radius ≤ B.depths.cut x := hcr.resolve_left (by linarith [B.radius_pos])
      rw [bevelRise,abs_of_nonneg hf,max_eq_left (by linarith)] at hge; exact ⟨⟨hge.ge,hf,by linarith⟩,hge⟩
    · rintro ⟨⟨_,hf,hs⟩,hg0⟩
      have hf' : B.radius ≤ B.depths.cut x := by linarith
      have hg0y : ridgeDepth O i j.1 y = 0 := hg0_iff.2 (by
        rw [← hfx,bevelRise,abs_of_nonneg hf,max_eq_left (by linarith)]; exact hg0)
      rw [bevelRise,abs_of_nonneg hf,max_eq_left (by linarith)]
      exact ⟨⟨⟨hg0y.ge,hf⟩,hg0⟩,Or.inr hf'⟩
  refine ⟨hcar,hside,hlow,hupp,fun hxS => ?_⟩
  have hyS : y ∈ S.highBand.mark.side := by
    obtain ⟨z,hz,he⟩ := hxS; have hzy : z = y := (rawMotionAt O i).injective 1 (he.trans hxy.symm)
    subst hzy; exact hz.resolve_left hnot_low
  have hmb := rawMotionAt_sideBand_read O i j hn hcross false (fun _ hz hg hf => S.readLower _ hC hz hg hf) (hhigh_band ▸ hyS)
  rw [hxy] at hmb
  obtain ⟨hxS',hch1'⟩ := markImage_side_read (rawMotionAt O i) S.rawMarking ⟨y,Or.inr hyS⟩
  have hch2 : ((S.rawMarking.side_chart ⟨y,Or.inr hyS⟩).2 : ℝ) = ((S.highBand.mark.side_chart ⟨y,hyS⟩).2 : ℝ) := by
    change ((sumSide S.lowBand.mark S.highBand.mark S.bands_disjoint ⟨y,Or.inr hyS⟩).2 : ℝ) = _
    dsimp only [sumSide]; rw [Homeomorph.trans_apply,Homeomorph.trans_apply,Homeomorph.trans_apply]
    have hsym : (unionHomeo S.lowBand.mark.side_compact S.highBand.mark.side_compact
        (S.bands_disjoint.mono S.lowBand.mark.side_in S.highBand.mark.side_in)).symm ⟨y,Or.inr hyS⟩ =
        Sum.inr ⟨y,hyS⟩ := (unionHomeo _ _ _).symm_apply_apply (Sum.inr ⟨y,hyS⟩)
    rw [hsym]; rfl
  have hch3 : ∀ (b1 b2 : RawSideBand O i j false S.carrier) (hb : b1 = b2) (h1 : y ∈ b1.mark.side),
      ((b1.mark.side_chart ⟨y,h1⟩).2 : ℝ) = ((b2.mark.side_chart ⟨y,hb ▸ h1⟩).2 : ℝ) := by
    rintro _ _ rfl _; rfl
  rw [hmb.2.2,← hch3 _ _ hhigh_band hyS,← hch2,← hch1']
  exact congrArg (fun p : M.side => ((M.side_chart p).2 : ℝ)) (Subtype.ext hxy)

theorem ySpec_upperCut_pos (O : AnchoredOutput seed) (i : ℕ) :
    0 < cutIndex O i (ySpec O i).upperCut :=
  Nat.zero_lt_of_lt ((canonical_selection O).1.2.2.1 i).1

theorem qSpec_lowerCut_pos (O : AnchoredOutput seed) (i : ℕ) :
    0 < cutIndex O i (qSpec O i).lowerCut :=
  Nat.zero_lt_of_lt ((canonical_selection O).1.2.2.1 i).1

theorem qSpec_upperCut_pos (O : AnchoredOutput seed) (i : ℕ) :
    0 < cutIndex O i (qSpec O i).upperCut :=
  Nat.zero_lt_of_lt ((canonical_selection O).1.2.2.1 i).2.1

theorem chamber_side_in_boxes (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) (hcrossU : sameMark O i (S.lowerEnd,S.upperCut) = false)
    (hcrossL : ∀ hnL : 0 < cutIndex O i S.lowerCut, sameMark O i (!S.lowerEnd,S.lowerCut) = false) :
    let M := markImage (rawMotionAt O i) S.rawMarking
    (rawMotionAt O i).finish '' S.lowBand.mark.side ⊆ (chosenBox O i (S.lowerEnd,S.upperCut) hnU).localBox.region ∧
    (∀ hnL : 0 < cutIndex O i S.lowerCut,
      (rawMotionAt O i).finish '' S.highBand.mark.side ⊆ (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).localBox.region) ∧
    (¬ 0 < cutIndex O i S.lowerCut → (rawMotionAt O i).finish '' S.highBand.mark.side = ∅) ∧
    M.side = (rawMotionAt O i).finish '' S.lowBand.mark.side ∪ (rawMotionAt O i).finish '' S.highBand.mark.side := by
  dsimp only; refine ⟨?_,?_,?_,image_union _ _ _⟩
  · rintro _ ⟨y,hy,rfl⟩
    have hb : S.lowBand = sideBandOfBox (chosenBox O i _ hnU) (chosenClearance_spec O i _).2.2 true
        (fun _ hz hg hf => S.readUpper _ (chosenClearance_spec O i _).2.2 hz hg hf) := by
      dsimp only [ChamberSpec.lowBand]; rw [dite_eq_left hnU]
    exact (rawMotionAt_sideBand_read O i _ hnU hcrossU true _ (hb ▸ hy)).1
  · intro hnL; rintro _ ⟨y,hy,rfl⟩
    have hb : S.highBand = sideBandOfBox (chosenBox O i _ hnL) (chosenClearance_spec O i _).2.2 false
        (fun _ hz hg hf => S.readLower _ (chosenClearance_spec O i _).2.2 hz hg hf) := by
      dsimp only [ChamberSpec.highBand]; rw [dite_eq_left hnL]
    exact (rawMotionAt_sideBand_read O i _ hnL (hcrossL hnL) false _ (hb ▸ hy)).1
  · intro hnl; apply eq_empty_iff_forall_notMem.2; rintro _ ⟨y,hy,rfl⟩
    have hb : S.highBand = emptySideBand O i _ false S.carrier := by
      dsimp only [ChamberSpec.highBand]; rw [dite_eq_right hnl]
    rw [hb] at hy; exact hy

/-- Local smooth regular defining function of a closed face `F ⊆ frontier S`. -/
structure LocalRegularFace (S F : Set (W U)) (x : W U) where
  openSet : Set (W U)
  isOpen : IsOpen openSet
  mem : x ∈ openSet
  fn : W U → ℝ
  smooth : ContMDiffOn nativeModel 𝓘(ℝ) ∞ fn openSet
  surj : ∀ y ∈ openSet, Surjective (mfderiv nativeModel 𝓘(ℝ) fn y)
  carrier_iff : ∀ y ∈ openSet, y ∈ S ↔ 0 ≤ fn y
  face_iff : ∀ y ∈ openSet, y ∈ F ↔ y ∈ S ∧ fn y = 0

theorem localRegularFace_of_germ (O : AnchoredOutput seed) (i : ℕ) {S F U0 : Set (W U)}
    {f : W U → ℝ} {x : W U} (hS : IsClosed S) (hU0 : IsOpen U0) (hxU0 : x ∈ U0)
    (hfree : U0 ⊆ freeBand O i) (hF_fr : F ⊆ frontier S)
    (hfr_cov : ∀ y ∈ U0, y ∈ frontier S → y ∈ F)
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt nativeModel 𝓘(ℝ) ∞ f y)
    (hsurj : Surjective (mfderiv nativeModel 𝓘(ℝ) f x))
    (hcar : ∀ᶠ y in 𝓝 x, y ∈ S ↔ 0 ≤ f y) :
    Nonempty (LocalRegularFace S F x) := by
  let e := extChartAt nativeModel x
  have hnb : x ∉ cylinderBoundary U := mark_free_off_physical O i (hfree hxU0)
  obtain ⟨V,hV,hread⟩ := mark_chart_neighborhood hnb (inter_mem (hU0.mem_nhds hxU0) (inter_mem hf hcar))
  have hF : ContDiffOn ℝ ∞ (f ∘ e.symm) V := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (show ContMDiffOn nativeModel _ ∞ f {y | ContMDiffAt nativeModel _ ∞ f y}
      from fun _ hy => ContMDiffAt.contMDiffWithinAt hy).comp
      ((contMDiffOn_extChartAt_symm _).mono fun z hz => (hread z hz).1)
      (fun z hz => (hread z hz).2.2.1)
  have hrf : Surjective (fderiv ℝ (f ∘ e.symm) (e x)) := by
    rw [mark_chart_derivative x ((hF.contDiffAt (V.isOpen.mem_nhds hV)).differentiableAt (by simp))]
    exact hsurj
  obtain ⟨v0,hv0⟩ := hrf (1 : ℝ)
  have hcont_fd : ContinuousOn (fun z => fderiv ℝ (f ∘ e.symm) z v0) V :=
    (ContinuousLinearMap.apply ℝ ℝ v0).continuous.comp_continuousOn
      (hF.continuousOn_fderiv_of_isOpen V.isOpen (by simp))
  let V' : Set ShellE := (V : Set ShellE) ∩ (fun z => fderiv ℝ (f ∘ e.symm) z v0) ⁻¹' {0}ᶜ
  have hV'_open : IsOpen V' := hcont_fd.isOpen_inter_preimage V.isOpen isOpen_ne
  have hxV' : e x ∈ V' := ⟨hV,by change fderiv ℝ (f ∘ e.symm) (e x) v0 ≠ 0; rw [hv0]; exact one_ne_zero⟩
  let U' : Set (W U) := e.source ∩ e ⁻¹' V'
  have hU'_open : IsOpen U' := (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) hV'_open
  have hxU' : x ∈ U' := ⟨mem_extChartAt_source x,hxV'⟩
  have hU'_sub (y : W U) (hy : y ∈ U') : y ∈ U0 ∧ ContMDiffAt nativeModel 𝓘(ℝ) ∞ f y ∧ (y ∈ S ↔ 0 ≤ f y) := by
    have h := (hread (e y) hy.2.1).2; rwa [e.left_inv hy.1] at h
  have hsurj_all (y : W U) (hy : y ∈ U') : Surjective (mfderiv nativeModel 𝓘(ℝ) f y) := by
    have hsm_e : ContMDiffAt shellEuclidean nativeModel ∞ e.symm (e y) :=
      (contMDiffOn_extChartAt_symm x).contMDiffAt
        (Filter.mem_of_superset (V.isOpen.mem_nhds hy.2.1) fun z hz => (hread z hz).1)
    have hfy : ContMDiffAt nativeModel 𝓘(ℝ) ∞ f (e.symm (e y)) := by rw [e.left_inv hy.1]; exact (hU'_sub y hy).2.1
    have hcomp := mvfderiv_comp (e y) (hfy.mdifferentiableAt (by simp)) (hsm_e.mdifferentiableAt (by simp))
    rw [e.left_inv hy.1,mvfderiv_eq_fderiv] at hcomp
    let w : TangentSpace nativeModel y := mfderiv shellEuclidean nativeModel e.symm (e y) v0
    have hne : mvfderiv nativeModel f y w ≠ 0 := by
      have h1 : fderiv ℝ (f ∘ e.symm) (e y) v0 = mvfderiv nativeModel f y w := congrArg (fun L => L v0) hcomp
      rw [← h1]; exact hy.2.2
    change Surjective (mvfderiv nativeModel f y); intro r
    exact ⟨(r / mvfderiv nativeModel f y w) • w,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hne]⟩
  refine ⟨⟨U',hU'_open,hxU',f,fun y hy => (hU'_sub y hy).2.1.contMDiffWithinAt,hsurj_all,
    fun y hy => (hU'_sub y hy).2.2,fun y hy => ?_⟩⟩
  constructor
  · intro hyF
    have hfr := hF_fr hyF; have hyS : y ∈ S := hS.frontier_subset hfr
    refine ⟨hyS,le_antisymm ?_ ((hU'_sub y hy).2.2.1 hyS)⟩
    by_contra hpos; push_neg at hpos
    have hcont_f : ContinuousOn f U' := fun w hw => (hU'_sub w hw).2.1.continuousAt.continuousWithinAt
    have hpo : IsOpen (U' ∩ f ⁻¹' Ioi 0) := hcont_f.isOpen_inter_preimage hU'_open isOpen_Ioi
    have hsub : U' ∩ f ⁻¹' Ioi 0 ⊆ S := fun w hw => (hU'_sub w hw.1).2.2.2 hw.2.le
    exact hfr.2 ((interior_maximal hsub hpo) ⟨hy,hpos⟩)
  · rintro ⟨hyS,hf0⟩
    have hni : y ∉ interior S := not_mem_interior_of_zero_surj (mark_free_off_physical O i (hfree (hU'_sub y hy).1))
      (hU'_sub y hy).2.1 hf0 (Filter.mem_of_superset (hU'_open.mem_nhds hy) fun w hw hws => (hU'_sub w hw).2.2.1 hws)
      (hsurj_all y hy)
    exact hfr_cov y (hU'_sub y hy).1 ⟨subset_closure hyS,hni⟩

/-- Unified off-side regular local defining function for any point on a chamber face. -/
private theorem chamber_off_side_germ (O : AnchoredOutput seed) (i : ℕ) (isY : Bool)
    {x : W U}
    (hx_car : x ∈ (if isY then yChamber O i else qChamber O i).carrier)
    (hx_fr : x ∈ frontier (if isY then yChamber O i else qChamber O i).carrier)
    (hx_ns : x ∉ (if isY then yChamber O i else qChamber O i).side) :
    let M := if isY then yChamber O i else qChamber O i
    ∃ f : W U → ℝ, (∀ᶠ y in 𝓝 x, ContMDiffAt nativeModel 𝓘(ℝ) ∞ f y) ∧
      Surjective (mfderiv nativeModel 𝓘(ℝ) f x) ∧
      (∀ᶠ y in 𝓝 x, y ∈ M.carrier ↔ 0 ≤ f y) := by
  dsimp only; let M := if isY then yChamber O i else qChamber O i
  let B0 : ℕ → RelTriad U := fun _ => emptyMarking
  have hM_free : M.carrier ⊆ freeBand O i := by cases isY <;> [exact qChamber_in_freeBand O i; exact yChamber_in_freeBand O i]
  have hM_eq_joint (y : W U) (hy : y ∈ freeBand O i) :
      y ∈ M.carrier ↔ y ∈ (if isY then (jointLayout O B0 B0).Yplus i else (jointLayout O B0 B0).Qplus i).carrier := by
    have hns : y ∉ (Yslabs O i).carrier ∪ (Qslabs O i).carrier := fun h => disjoint_left.1 (freeBand_off_slabs O i) hy h
    cases isY
    · exact (or_iff_left fun h => hns (Or.inr h)).symm
    · exact (or_iff_left fun h => hns (Or.inl h)).symm
  by_cases hh : ∃ j : Bool × CutRole, ∃ hn : 0 < cutIndex O i j.2, x ∈ (chosenBox O i j hn).localBox.region
  · obtain ⟨j,hn,hxB⟩ := hh
    let J := chosenBox O i j hn
    let d := fun y : W U => (J.depths.cut y,ridgeDepth O i j.1 y)
    have hd : ContMDiff nativeModel 𝓘(ℝ,MarkPlane) ∞ d := by
      rw [modelWithCornersSelf_prod,← chartedSpaceSelf_prod]
      exact J.depths.smooth.prodMk (ridgeDepth_smooth O i j.1)
    have hR : Surjective (mfderiv nativeModel 𝓘(ℝ,MarkPlane) d x) := by
      rw [modelWithCornersSelf_prod,← chartedSpaceSelf_prod]
      exact joint_ridge_rank O i j hn x hxB
    have hbox_free : J.localBox.region ⊆ freeBand O i := fun y hy =>
      (germRegion_clear O i j ((chosenClearance_spec O i j).2.2 (J.source_within hy))).1
    have hmod (y : W U) (hy : y ∈ J.localBox.region) :
        y ∈ M.carrier ↔ d y ∈ (if isY then markYModel J.radius_pos (sameMark O i j) j.2
          else markQModel J.radius_pos (sameMark O i j) j.2) := by
      rw [hM_eq_joint y (hbox_free hy)]
      cases isY
      · exact (joint_ridge_models O B0 B0 i j hn y hy).2
      · exact (joint_ridge_models O B0 B0 i j hn y hy).1
    have hdx := (hmod x hxB).1 hx_car
    have fromPlanar {T : Set MarkPlane} (hT : ∀ y ∈ J.localBox.region, y ∈ M.carrier ↔ d y ∈ T)
        (D : MarkPlanarFace T (d x)) :
        ∃ f : W U → ℝ, (∀ᶠ y in 𝓝 x, ContMDiffAt nativeModel 𝓘(ℝ) ∞ f y) ∧
          Surjective (mfderiv nativeModel 𝓘(ℝ) f x) ∧ (∀ᶠ y in 𝓝 x, y ∈ M.carrier ↔ 0 ≤ f y) := by
      refine ⟨D.depth ∘ d,(hd.continuous.continuousAt.eventually D.smooth).mono fun y h => h.contMDiffAt.comp y (hd y),?_,?_⟩
      · change Surjective (mvfderiv nativeModel (D.depth ∘ d) x)
        rw [mvfderiv_comp x ((D.smooth.self_of_nhds.differentiableAt (by simp)).mdifferentiableAt)
          ((hd x).mdifferentiableAt (by simp)),mvfderiv_eq_fderiv]
        exact D.rank.comp hR
      · filter_upwards [J.localBox.region_open.mem_nhds hxB,hd.continuous.continuousAt.eventually D.read] with y hyB hyR
        exact (hT y hyB).trans hyR
    have fromBevel {s : Bool} (hT : ∀ y ∈ J.localBox.region, y ∈ M.carrier ↔ d y ∈ markBevel J.radius s)
        (hs_ne : (d x).2 + markCutInward s (d x) ≠ J.radius) :
        ∃ f : W U → ℝ, (∀ᶠ y in 𝓝 x, ContMDiffAt nativeModel 𝓘(ℝ) ∞ f y) ∧
          Surjective (mfderiv nativeModel 𝓘(ℝ) f x) ∧ (∀ᶠ y in 𝓝 x, y ∈ M.carrier ↔ 0 ≤ f y) := by
      have hp : d x ∈ markBevel J.radius s := (hT x hxB).1 hx_car
      have hgt : J.radius < (d x).2 + markCutInward s (d x) := lt_of_le_of_ne hp.2.2 (Ne.symm hs_ne)
      have hcut_sm : ContDiff ℝ ∞ (markCutInward s) := by cases s <;> [exact contDiff_fst.neg; exact contDiff_fst]
      have hsum_cont : Continuous (fun q : MarkPlane => q.2 + markCutInward s q) := continuous_snd.add hcut_sm.continuous
      by_cases hg0 : (d x).2 = 0
      · have hc_pos : 0 < markCutInward s (d x) := by linarith [J.radius_pos]
        refine fromPlanar hT ⟨Prod.snd,Eventually.of_forall fun _ => contDiffAt_snd,
          mark_rank_on_line (v := (0,1)) differentiableAt_snd (fun t => by simp [Prod.smul_mk]),?_⟩
        filter_upwards [(isOpen_lt continuous_const hcut_sm.continuous).mem_nhds hc_pos,
          (isOpen_lt continuous_const hsum_cont).mem_nhds hgt] with q hq1 hq2
        exact ⟨fun h => h.1,fun h => ⟨h,hq1.le,hq2.le⟩⟩
      · have hg_pos : 0 < (d x).2 := lt_of_le_of_ne hp.1 (Ne.symm hg0)
        refine fromPlanar hT ⟨markCutInward s,Eventually.of_forall fun _ => hcut_sm.contDiffAt,
          mark_rank_on_line (v := (if s then 1 else -1,0)) (hcut_sm.differentiable (by simp) _)
            (fun t => by cases s <;> simp [markCutInward,Prod.smul_mk] <;> ring),?_⟩
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hg_pos,
          (isOpen_lt continuous_const hsum_cont).mem_nhds hgt] with q hq1 hq2
        exact ⟨fun h => h.2.1,fun h => ⟨hq1.le,h,hq2.le⟩⟩
    have sameMark_uniq {b1 b2 : Bool} {k : CutRole}
        (h1 : sameMark O i (b1,k) = false) (h2 : sameMark O i (b2,k) = false) : b1 = b2 := by
      cases hs : lowerSide (canonicalWindows O) i <;> cases b1 <;> cases b2 <;> cases k <;>
        simp [sameMark,endSide,hs] at h1 h2 ⊢
    cases isY
    · dsimp only [M] at hmod hdx hx_ns fromPlanar fromBevel ⊢
      rcases j with ⟨b,k⟩; cases k
      · exact hdx.elim
      · cases hsm : sameMark O i (b,.middle)
        · have hb_eq : b = !(qSpec O i).lowerEnd := sameMark_uniq hsm (qSpec_bevel_cross O i).2
          subst hb_eq
          have hfaces := chamber_highBand_faces O i (qSpec O i) hn hsm
            (fun y hy => (rawYQZ_read (chosenBox O i _ hn).depths (chosenClearance_spec O i _).2.2 hy).2.1) x hxB
          have hne : ridgeDepth O i (!(qSpec O i).lowerEnd) x + J.depths.cut x ≠ J.radius :=
            fun heq => hx_ns (hfaces.2.1.2 ⟨hx_car,heq⟩)
          exact fromBevel (s := true) (by simpa [markQModel,hsm] using hmod) hne
        · obtain ⟨D⟩ := markSlit_regular J.radius_pos true (by simpa [markQModel,hsm] using hdx)
          exact fromPlanar (by simpa [markQModel,hsm] using hmod) D
      · cases hsm : sameMark O i (b,.finish)
        · have hb_eq : b = (qSpec O i).lowerEnd := sameMark_uniq hsm (qSpec_bevel_cross O i).1
          subst hb_eq
          have hfaces := chamber_lowBand_faces O i (qSpec O i) hn hsm
            (fun y hy => (rawYQZ_read (chosenBox O i _ hn).depths (chosenClearance_spec O i _).2.2 hy).2.1) x hxB
          have hne : ridgeDepth O i (qSpec O i).lowerEnd x + (-J.depths.cut x) ≠ J.radius :=
            fun heq => hx_ns (hfaces.2.1.2 ⟨hx_car,by change ridgeDepth O i (qSpec O i).lowerEnd x - J.depths.cut x = J.radius; rw [sub_eq_add_neg]; exact heq⟩)
          exact fromBevel (s := false) (by simpa [markQModel,hsm] using hmod) hne
        · exact fromPlanar (by simpa [markQModel,hsm] using hmod) (markChamfer_regular J.radius_pos false (d x))
    · dsimp only [M] at hmod hdx hx_ns fromPlanar fromBevel ⊢
      rcases j with ⟨b,k⟩; cases k
      · cases hsm : sameMark O i (b,.first)
        · have hb_eq : b = !(ySpec O i).lowerEnd := sameMark_uniq hsm (ySpec_bevel_cross O i).2
          subst hb_eq
          have hfaces := chamber_highBand_faces O i (ySpec O i) hn hsm
            (fun y hy => (rawYQZ_read (chosenBox O i _ hn).depths (chosenClearance_spec O i _).2.2 hy).1) x hxB
          have hne : ridgeDepth O i (!(ySpec O i).lowerEnd) x + J.depths.cut x ≠ J.radius :=
            fun heq => hx_ns (hfaces.2.1.2 ⟨hx_car,heq⟩)
          exact fromBevel (s := true) (by simpa [markYModel,hsm] using hmod) hne
        · exact fromPlanar (by simpa [markYModel,hsm] using hmod) (markChamfer_regular J.radius_pos true (d x))
      · cases hsm : sameMark O i (b,.middle)
        · have hb_eq : b = (ySpec O i).lowerEnd := sameMark_uniq hsm (ySpec_bevel_cross O i).1
          subst hb_eq
          have hfaces := chamber_lowBand_faces O i (ySpec O i) hn hsm
            (fun y hy => (rawYQZ_read (chosenBox O i _ hn).depths (chosenClearance_spec O i _).2.2 hy).1) x hxB
          have hne : ridgeDepth O i (ySpec O i).lowerEnd x + (-J.depths.cut x) ≠ J.radius :=
            fun heq => hx_ns (hfaces.2.1.2 ⟨hx_car,by change ridgeDepth O i (ySpec O i).lowerEnd x - J.depths.cut x = J.radius; rw [sub_eq_add_neg]; exact heq⟩)
          exact fromBevel (s := false) (by simpa [markYModel,hsm] using hmod) hne
        · obtain ⟨D⟩ := markSlit_regular J.radius_pos false (by simpa [markYModel,hsm] using hdx)
          exact fromPlanar (by simpa [markYModel,hsm] using hmod) D
      · exact hdx.elim
  · have hbox : ∀ l : Bool × CutRole, ∀ hn : 0 < cutIndex O i l.2, x ∉ (chosenBox O i l hn).localBox.region :=
      fun l hn h => hh ⟨l,hn,h⟩
    have hnos : x ∉ markSupport O i := fun h => by obtain ⟨l,hn,hl⟩ := markSupport_boxes O i h; exact hbox l hn hl
    have offRaw (j k : CutRole) (hjk : cutIndex O i j < cutIndex O i k)
        (hS : O.ends.raw.tail (cutIndex O i j) \ interior (O.ends.raw.tail (cutIndex O i k)) ⊆ whole O i)
        (hMeq : M.carrier = (rawMotionAt O i).finish '' smoothImage O i hS) :
        ∃ f : W U → ℝ, (∀ᶠ y in 𝓝 x, ContMDiffAt nativeModel 𝓘(ℝ) ∞ f y) ∧
          Surjective (mfderiv nativeModel 𝓘(ℝ) f x) ∧ (∀ᶠ y in 𝓝 x, y ∈ M.carrier ↔ 0 ≤ f y) := by
      have hT : ∀ᶠ y in 𝓝 x, y ∈ M.carrier ↔ y ∈ smoothImage O i hS := by
        rw [hMeq]; exact markMotion_image_germ O i _ hnos
      obtain ⟨z,hz⟩ := hT.self_of_nhds.1 hx_car
      have hb := squeezeScale_pos O i; have hl := squeezeScale_le O i; have h₄ : squeezeScale O i ≤ 1/4 := hl.trans (by norm_num)
      have hlevel : level U x = smoothSqueeze (squeezeScale O i) (level U z.val) := by rw [← hz,smoothTrack_finish_level]
      have hbase : x.val.1 = z.val.val.1 := by rw [← hz]; rfl
      by_cases h0 : level U z.val = 0
      · let p := z.val.val.1
        have hZ : z.val = bottom (U : Set P) p := Subtype.ext (Prod.ext rfl (Subtype.ext h0))
        have hx : x = bottomSlice U hb h₄ p := Subtype.ext (Prod.ext hbase (Subtype.ext (by
          change level U x = level U (bottomSlice U hb h₄ p); rw [hlevel,h0,(smoothSqueeze_endpoints hb hl).1,bottomSlice_level])))
        have hn (l : CutRole) : z.val ∉ frontier (O.ends.raw.tail (cutIndex O i l)) := fun hm =>
          hbox (false,l) (e1a_lower_frontier_pos O hm) ((chosenBox O i (false,l) (e1a_lower_frontier_pos O hm)).localBox.K_in
            ⟨p,by change bottom (U : Set P) p ∈ frontier _; rwa [← hZ],hx.symm⟩)
        have hg := mark_raw_bottom_germ O i hS p (hZ ▸ e1a_shell_interior_of_off_frontiers O z.property (hn j) (hn k))
        dsimp only at hg; rw [← hx] at hg
        exact ⟨ridgeDepth O i false,Eventually.of_forall (ridgeDepth_smooth O i false),mark_end_depth_rank O i false x,
          (hT.and hg).mono fun _ h => h.1.trans h.2⟩
      by_cases h1 : level U z.val = 1
      · let p : U := ⟨z.val.val.1,z.val.property.resolve_left fun h => (not_lt_of_ge h1.ge) h⟩
        have hZ : z.val = top (U : Set P) p := Subtype.ext (Prod.ext rfl (Subtype.ext h1))
        have hx : x = topSlice U hb h₄ p := Subtype.ext (Prod.ext hbase (Subtype.ext (by
          change level U x = level U (topSlice U hb h₄ p); rw [hlevel,h1,(smoothSqueeze_endpoints hb hl).2,topSlice_level])))
        have hn (l : CutRole) : z.val ∉ frontier (O.ends.raw.tail (cutIndex O i l)) := fun hm =>
          hbox (true,l) (e1a_lower_frontier_pos O hm) ((chosenBox O i (true,l) (e1a_lower_frontier_pos O hm)).localBox.K_in
            ⟨p,by change top (U : Set P) p ∈ frontier _; rwa [← hZ],hx.symm⟩)
        have hg := mark_raw_top_germ O i hS p (hZ ▸ e1a_shell_interior_of_off_frontiers O z.property (hn j) (hn k))
        dsimp only at hg; rw [← hx] at hg
        exact ⟨ridgeDepth O i true,Eventually.of_forall (ridgeDepth_smooth O i true),mark_end_depth_rank O i true x,
          (hT.and hg).mono fun _ h => h.1.trans h.2⟩
      · have hlz : level U z.val ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne z.val.val.2.property.1 (Ne.symm h0),lt_of_le_of_ne z.val.val.2.property.2 h1⟩
        have hM' : x ∈ markBetweenCaps O i := ⟨by rw [hlevel,← (smoothSqueeze_endpoints hb hl).1]; exact smoothSqueeze_strict hb hlz.1,
          by rw [hlevel,← (smoothSqueeze_endpoints hb hl).2]; exact smoothSqueeze_strict hb hlz.2⟩
        let e := squeezeIso hb; let R : W U → W U := markRelevel (inverseLevel O i)
        let D := a3ShellDepth O (cutIndex O i j) (cutIndex O i k) ∘ R
        have hS' : ∀ᶠ y in 𝓝 x, y ∈ M.carrier ↔ 0 ≤ D y := by
          filter_upwards [hT,(markBetweenCaps_open O i).mem_nhds hM'] with y hy hm
          exact hy.trans ((mark_inverse_read O i hS hm).trans (a3ShellDepth_mem O hjk _))
        have hDsm : ∀ᶠ y in 𝓝 x, ContMDiffAt nativeModel 𝓘(ℝ) ∞ D y := by
          filter_upwards [(markBetweenCaps_open O i).mem_nhds hM'] with y hy
          exact (a3ShellDepth_smooth O _ _).contMDiffAt.comp y
            (markRelevel_smoothAt (inverseLevel_smooth O i) (mark_inverse_inside O i hy))
        have hD0 : D x = 0 := by
          have hnn := hS'.self_of_nhds.1 hx_car
          refine le_antisymm ?_ hnn
          by_contra hpos; push_neg at hpos
          have hEv : ∀ᶠ y in 𝓝 x, y ∈ M.carrier :=
            (hS'.and (hDsm.self_of_nhds.continuousAt.eventually (lt_mem_nhds hpos))).mono fun _ h => h.1.2 h.2.le
          exact hx_fr.2 (mem_interior_iff_mem_nhds.2 hEv)
        have hR : Surjective (mfderiv nativeModel nativeModel R x) :=
          markRelevel_surjective_derivative (inverseLevel_smooth O i) (smoothSqueeze_smooth _)
            e.symm_apply_apply e.apply_symm_apply ⟨by linarith [hM'.1],by linarith [hM'.2]⟩ (mark_inverse_inside O i hM')
        refine ⟨D,hDsm,?_,hS'⟩
        change Surjective (mvfderiv nativeModel (a3ShellDepth O _ _ ∘ R) x)
        rw [mvfderiv_comp x ((a3ShellDepth_smooth O _ _).mdifferentiableAt (by simp))
          ((markRelevel_smoothAt (inverseLevel_smooth O i) (mark_inverse_inside O i hM')).mdifferentiableAt (by simp))]
        exact (mark_noncritical_surjective _ _ (a3ShellDepth_regular O hjk (R x) hD0)).comp hR
    cases isY
    · exact offRaw .middle .finish ((canonical_selection O).1.2.2.1 i).2.1
        (forward_Q_in_whole i ((canonical_selection O).1.2.2.1 i).1.le) rfl
    · exact offRaw .first .middle ((canonical_selection O).1.2.2.1 i).1
        (forward_Y_in_whole i ((canonical_selection O).1.2.2.1 i).2.1.le) rfl

theorem yChamber_local_face (O : AnchoredOutput seed) (i : ℕ) :
    (∀ x ∈ (yChamber O i).lower \ (yChamber O i).side, Nonempty (LocalRegularFace (yChamber O i).carrier (yChamber O i).lower x)) ∧
    (∀ x ∈ (yChamber O i).upper \ (yChamber O i).side, Nonempty (LocalRegularFace (yChamber O i).carrier (yChamber O i).upper x)) := by
  have hfr := yChamber_faces_sub_frontier O i
  have hdis := chamber_lower_upper_disjoint O i (ySpec O i) ((canonical_selection O).1.2.2.1 i).1
  refine ⟨fun x hx => ?_,fun x hx => ?_⟩
  · obtain ⟨f,hsm,hsurj,hcar⟩ := chamber_off_side_germ O i true ((yChamber O i).lower_in hx.1) (hfr.1 hx.1) hx.2
    let U0 := freeBand O i ∩ ((yChamber O i).upper ∪ (yChamber O i).side)ᶜ
    have hU0 : IsOpen U0 := (freeBand_open O i).inter ((yChamber O i).upper_compact.union (yChamber O i).side_compact).isClosed.isOpen_compl
    exact localRegularFace_of_germ O i (yChamber O i).compact.isClosed hU0
      ⟨yChamber_in_freeBand O i ((yChamber O i).lower_in hx.1),by rintro (hu | hs); exact disjoint_left.1 hdis hx.1 hu; exact hx.2 hs⟩
      inter_subset_left hfr.1 (fun y hy hfy => by
        have hb := yChamber_frontier O i hfy; rw [(yChamber O i).boundary_eq] at hb
        rcases hb with (hl | hs) | hu
        · exact hl
        · exact (hy.2 (Or.inr hs)).elim
        · exact (hy.2 (Or.inl hu)).elim) hsm hsurj hcar
  · obtain ⟨f,hsm,hsurj,hcar⟩ := chamber_off_side_germ O i true ((yChamber O i).upper_in hx.1) (hfr.2 hx.1) hx.2
    let U0 := freeBand O i ∩ ((yChamber O i).lower ∪ (yChamber O i).side)ᶜ
    have hU0 : IsOpen U0 := (freeBand_open O i).inter ((yChamber O i).lower_compact.union (yChamber O i).side_compact).isClosed.isOpen_compl
    exact localRegularFace_of_germ O i (yChamber O i).compact.isClosed hU0
      ⟨yChamber_in_freeBand O i ((yChamber O i).upper_in hx.1),by rintro (hl | hs); exact disjoint_left.1 hdis hl hx.1; exact hx.2 hs⟩
      inter_subset_left hfr.2 (fun y hy hfy => by
        have hb := yChamber_frontier O i hfy; rw [(yChamber O i).boundary_eq] at hb
        rcases hb with (hl | hs) | hu
        · exact (hy.2 (Or.inl hl)).elim
        · exact (hy.2 (Or.inr hs)).elim
        · exact hu) hsm hsurj hcar

theorem qChamber_local_face (O : AnchoredOutput seed) (i : ℕ) :
    (∀ x ∈ (qChamber O i).lower \ (qChamber O i).side, Nonempty (LocalRegularFace (qChamber O i).carrier (qChamber O i).lower x)) ∧
    (∀ x ∈ (qChamber O i).upper \ (qChamber O i).side, Nonempty (LocalRegularFace (qChamber O i).carrier (qChamber O i).upper x)) := by
  have hfr := qChamber_faces_sub_frontier O i
  have hdis := chamber_lower_upper_disjoint O i (qSpec O i) ((canonical_selection O).1.2.2.1 i).2.1
  refine ⟨fun x hx => ?_,fun x hx => ?_⟩
  · obtain ⟨f,hsm,hsurj,hcar⟩ := chamber_off_side_germ O i false ((qChamber O i).lower_in hx.1) (hfr.1 hx.1) hx.2
    let U0 := freeBand O i ∩ ((qChamber O i).upper ∪ (qChamber O i).side)ᶜ
    have hU0 : IsOpen U0 := (freeBand_open O i).inter ((qChamber O i).upper_compact.union (qChamber O i).side_compact).isClosed.isOpen_compl
    exact localRegularFace_of_germ O i (qChamber O i).compact.isClosed hU0
      ⟨qChamber_in_freeBand O i ((qChamber O i).lower_in hx.1),by rintro (hu | hs); exact disjoint_left.1 hdis hx.1 hu; exact hx.2 hs⟩
      inter_subset_left hfr.1 (fun y hy hfy => by
        have hb := qChamber_frontier O i hfy; rw [(qChamber O i).boundary_eq] at hb
        rcases hb with (hl | hs) | hu
        · exact hl
        · exact (hy.2 (Or.inr hs)).elim
        · exact (hy.2 (Or.inl hu)).elim) hsm hsurj hcar
  · obtain ⟨f,hsm,hsurj,hcar⟩ := chamber_off_side_germ O i false ((qChamber O i).upper_in hx.1) (hfr.2 hx.1) hx.2
    let U0 := freeBand O i ∩ ((qChamber O i).lower ∪ (qChamber O i).side)ᶜ
    have hU0 : IsOpen U0 := (freeBand_open O i).inter ((qChamber O i).lower_compact.union (qChamber O i).side_compact).isClosed.isOpen_compl
    exact localRegularFace_of_germ O i (qChamber O i).compact.isClosed hU0
      ⟨qChamber_in_freeBand O i ((qChamber O i).upper_in hx.1),by rintro (hl | hs); exact disjoint_left.1 hdis hl hx.1; exact hx.2 hs⟩
      inter_subset_left hfr.2 (fun y hy hfy => by
        have hb := qChamber_frontier O i hfy; rw [(qChamber O i).boundary_eq] at hb
        rcases hb with (hl | hs) | hu
        · exact (hy.2 (Or.inl hl)).elim
        · exact (hy.2 (Or.inr hs)).elim
        · exact hu) hsm hsurj hcar

end Poincare4D.H2N
