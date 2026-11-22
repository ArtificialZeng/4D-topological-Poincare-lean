import H2NFlowCollar
import H2NChamberGermR2

/-! T2 (layer 7a): 4D `FaceLocalChart` atlases on `lower`, `upper`, and `side` faces of
`yChamber` and `qChamber`, `ShellLocalChart` atlases on their carriers, `nativeFlow_reverse`,
and face non-emptiness witnesses for every `i : ℕ`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K DifferentialGeometry.Topology
open CompactTriadInterface (Corner5 triadModel)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Time-reversal of a complete native flow. -/
def nativeFlow_reverse {V : NativeField U} (F : NativeFlowFamily V) :
    NativeFlowFamily (fun x => -V x) where
  flow p := F.flow (-p.1,p.2)
  zero x := by simp [F.zero]
  add s t x := by change F.flow (-(s + t),x) = F.flow (-s,F.flow (-t,x)); rw [← F.add,show -(s + t) = -s + -t by ring]
  integral x t := by
    have h1 := F.integral x (-t)
    have hneg : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => -s) t (ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ)) :=
      (hasDerivAt_neg t).hasFDerivAt.hasMFDerivAt
    have hc := h1.comp t hneg
    refine hc.congr_mfderiv ?_
    apply ContinuousLinearMap.ext; intro (r : ℝ)
    change (r * (-1 : ℝ)) • V (F.flow (-t,x)) = r • (-V (F.flow (-t,x)))
    rw [mul_neg_one,neg_smul,smul_neg]
  fixed x hx t := by
    apply F.fixed x
    intro hmem; apply hx
    refine closure_mono (fun y (hy : V y ≠ 0) => ?_) hmem
    change -V y ≠ 0; exact neg_ne_zero.2 hy
  smooth_near_zero x := by
    obtain ⟨G,hG,h0,hsm⟩ := F.smooth_near_zero x
    let sw : ℝ × W U → ℝ × W U := fun p => (-p.1,p.2)
    have hsw : ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) (𝓘(ℝ,ℝ).prod nativeModel) ∞ sw :=
      contMDiff_fst.neg.prodMk contMDiff_snd
    refine ⟨sw ⁻¹' G,hG.preimage hsw.continuous,by simpa [sw] using h0,hsm.comp hsw.contMDiffOn fun _ h => h⟩

/-- Restrict a `ShellLocalChart` from a disjoint union `S ∪ T` to `S`. -/
def restrictShellChartR2 {S T C : Set (W U)} (hT : IsClosed T) (hd : Disjoint S T)
    (x : S) (A : ShellLocalChart C (⟨x.val,Or.inl x.property⟩ : (S ∪ T : Set (W U)))) :
    ShellLocalChart C x := by
  classical
  let Uopen : Set (S ∪ T : Set (W U)) := {y | y.val ∉ T}
  have hU_open : IsOpen Uopen := hT.isOpen_compl.preimage continuous_subtype_val
  let e : S ≃ₜ Uopen :=
    { toFun := fun y => ⟨⟨y.val,Or.inl y.property⟩,fun h => disjoint_left.1 hd y.property h⟩
      invFun := fun y => ⟨y.val.val,y.val.property.resolve_right y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let c0 := A.chart.restrOpen Uopen hU_open
  let inc : S → (S ∪ T : Set (W U)) := fun y => (e y).val
  have hinc_cont : Continuous inc := continuous_subtype_val.comp e.continuous
  let c : OpenPartialHomeomorph S Corner5 :=
    { toFun := fun y => c0 (inc y)
      invFun := fun z => if h : z ∈ c0.target then e.symm ⟨c0.symm z,(c0.map_target h).2⟩ else x
      source := inc ⁻¹' c0.source
      target := c0.target
      map_source' := fun y hy => c0.map_source hy
      map_target' := fun z hz => by
        change inc (if h : z ∈ c0.target then e.symm ⟨c0.symm z,(c0.map_target h).2⟩ else x) ∈ c0.source
        rw [dite_eq_left hz]; change (e (e.symm ⟨c0.symm z,(c0.map_target hz).2⟩)).val ∈ c0.source
        rw [e.apply_symm_apply]; exact c0.map_target hz
      left_inv' := fun y hy => by
        have ht : c0 (inc y) ∈ c0.target := c0.map_source hy
        change (if h : c0 (inc y) ∈ c0.target then e.symm ⟨c0.symm (c0 (inc y)),(c0.map_target h).2⟩ else x) = y
        rw [dite_eq_left ht]
        have h1 : (⟨c0.symm (c0 (inc y)),(c0.map_target ht).2⟩ : Uopen) = e y := Subtype.ext (c0.left_inv hy)
        rw [h1,e.symm_apply_apply]
      right_inv' := fun z hz => by
        change c0 (inc (if h : z ∈ c0.target then e.symm ⟨c0.symm z,(c0.map_target h).2⟩ else x)) = z
        rw [dite_eq_left hz]; change c0 (e (e.symm ⟨c0.symm z,(c0.map_target hz).2⟩)).val = z
        rw [e.apply_symm_apply]; exact c0.right_inv hz
      open_source := c0.open_source.preimage hinc_cont
      open_target := c0.open_target
      continuousOn_toFun := c0.continuousOn.comp hinc_cont.continuousOn fun _ h => h
      continuousOn_invFun := by
        refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
        exact (continuous_subtype_val.comp_continuousOn c0.continuousOn_symm).congr fun z hz => by
          change (if h : z ∈ c0.target then e.symm ⟨c0.symm z,(c0.map_target h).2⟩ else x).val = (c0.symm z).val
          rw [dite_eq_left hz]; rfl }
  refine ⟨c,⟨A.center,fun h => disjoint_left.1 hd x.property h⟩,A.domain,A.forward,A.forward_smooth,
    fun y hy => A.source_in (inc y) hy.1,fun y hy => A.forward_eq (inc y) hy.1,?_,A.corner⟩
  exact (A.inverse_smooth.mono (fun _ hz => hz.1)).congr fun z hz => by
    change (if h : z ∈ c0.target then e.symm ⟨c0.symm z,(c0.map_target h).2⟩ else x).val = (A.chart.symm z).val
    rw [dite_eq_left hz]; rfl

theorem yChamber_hasMarkChart (O : AnchoredOutput seed) (i : ℕ) (x : (yChamber O i).carrier) :
    HasMarkChart x := by
  let B0 : ℕ → RelTriad U := fun _ => emptyMarking
  let hd := (image_off_slabsOf (designedFitR2 O) i (smoothImage_free O i
    (forward_Y_in_whole i ((canonical_selection O).1.2.2.1 i).2.1.le))).mono_right subset_union_left
  obtain ⟨C,⟨A⟩⟩ := joint_y_chamber_chartOf (designedFitR2 O) B0 B0 i ⟨x.val,Or.inl x.property⟩ x.property
  exact ⟨C,⟨restrictShellChartR2 (ySlabMarksOf (designedFitR2 O) i).compact.isClosed hd x A⟩⟩

theorem qChamber_hasMarkChart (O : AnchoredOutput seed) (i : ℕ) (x : (qChamber O i).carrier) :
    HasMarkChart x := by
  let B0 : ℕ → RelTriad U := fun _ => emptyMarking
  let hd := (image_off_slabsOf (designedFitR2 O) i (smoothImage_free O i
    (forward_Q_in_whole i ((canonical_selection O).1.2.2.1 i).1.le))).mono_right subset_union_right
  obtain ⟨C,⟨A⟩⟩ := joint_q_chamber_chartOf (designedFitR2 O) B0 B0 i ⟨x.val,Or.inl x.property⟩ x.property
  exact ⟨C,⟨restrictShellChartR2 (qSlabMarksOf (designedFitR2 O) i).compact.isClosed hd x A⟩⟩

/-- Convert a pointwise `HasMarkChart` family into a uniform `ShellLocalChart K` family. -/
def uniformShellCharts {S : Set (W U)} (h : ∀ x : S, HasMarkChart x) :
    Σ K : Set (W U), ∀ x : S, ShellLocalChart K x := by
  classical
  let C (x : S) : Set (W U) := Classical.choose (h x)
  let D (x : S) : ShellLocalChart (C x) x := Classical.choice (Classical.choose_spec (h x))
  let K : Set (W U) := {y | ∃ x : S, x.val = y ∧ x.val ∈ C x}
  refine ⟨K,fun x => ⟨(D x).chart,(D x).center,(D x).domain,(D x).forward,(D x).forward_smooth,
    (D x).source_in,(D x).forward_eq,(D x).inverse_smooth,(D x).corner.trans ⟨fun hx => ⟨x,rfl,hx⟩,
      fun ⟨z,hz,hzx⟩ => (Subtype.ext hz : z = x) ▸ hzx⟩⟩⟩

/-- Helper: affine `ℝ × ℝ` chart from `joint_ridge_rank` inside a bevel box. -/
private theorem faceChart_of_bevel_affine (O : AnchoredOutput seed) (i : ℕ)
    {j : Bool × CutRole} (hn : 0 < cutIndex O i j.2) {F : Set (W U)} (a : F)
    (ha : a.val ∈ (chosenBox O i j hn).localBox.region)
    (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (c : ℝ × ℝ)
    (hF : ∀ᶠ y in 𝓝 a.val, y ∈ F ↔
      0 ≤ (L ((chosenBox O i j hn).depths.cut y,ridgeDepth O i j.1 y) + c).1 ∧
      (L ((chosenBox O i j hn).depths.cut y,ridgeDepth O i j.1 y) + c).2 = 0) :
    Nonempty (FaceLocalChart F a) := by
  let B := chosenBox O i j hn
  let d : W U → ℝ × ℝ := fun y => (B.depths.cut y,ridgeDepth O i j.1 y)
  have hd : ContMDiff nativeModel 𝓘(ℝ,ℝ × ℝ) ∞ d := by
    rw [modelWithCornersSelf_prod,← chartedSpaceSelf_prod]
    exact B.depths.smooth.prodMk (ridgeDepth_smooth O i j.1)
  have hR : Surjective (mfderiv nativeModel 𝓘(ℝ,ℝ × ℝ) d a.val) := by
    rw [modelWithCornersSelf_prod,← chartedSpaceSelf_prod]
    exact joint_ridge_rank O i j hn a.val ha
  have hb : a.val ∉ cylinderBoundary U := mark_free_off_physical O i
    (germRegion_clear O i j ((chosenClearance_spec O i j).2.2 (B.source_within ha))).1
  let aff : ℝ × ℝ → ℝ × ℝ := fun q => L q + c
  have haff_sm : ContDiff ℝ ∞ aff := L.contDiff.add contDiff_const
  refine faceLocalChart_of_pair a hb (aff ∘ d) (Eventually.of_forall fun y => (haff_sm.contDiffAt.contMDiffAt).comp y (hd y)) ?_ hF
  change Surjective (mvfderiv nativeModel (aff ∘ d) a.val)
  rw [mvfderiv_comp a.val ((haff_sm.differentiable (by simp) _).mdifferentiableAt) ((hd a.val).mdifferentiableAt (by simp)),
    mvfderiv_eq_fderiv]
  have hf : fderiv ℝ aff (d a.val) = L.toContinuousLinearMap := (L.toContinuousLinearMap.hasFDerivAt.add_const c).fderiv
  rw [hf]; exact L.surjective.comp hR

/-- Build `FaceLocalChart` atlases on `lower`, `upper`, and `side` of any chamber with `ChamberFlowData`. -/
theorem chamber_faceCharts (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) (C : ChamberFlowData O i S hnU)
    (hcrossU : sameMark O i (S.lowerEnd,S.upperCut) = false)
    (hcrossL : ∀ _ : 0 < cutIndex O i S.lowerCut, sameMark O i (!S.lowerEnd,S.lowerCut) = false)
    (hrawU : ∀ y ∈ chosenClearance O i (S.lowerEnd,S.upperCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i S.lowerEnd y ∧ (chosenBox O i (S.lowerEnd,S.upperCut) hnU).depths.cut y ≤ 0)
    (hrawL : ∀ hnL : 0 < cutIndex O i S.lowerCut, ∀ y ∈ chosenClearance O i (!S.lowerEnd,S.lowerCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i (!S.lowerEnd) y ∧ 0 ≤ (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut y) :
    let M := markImage (rawMotionAt O i) S.rawMarking
    (∀ a : M.lower, Nonempty (FaceLocalChart M.lower a)) ∧
    (∀ a : M.upper, Nonempty (FaceLocalChart M.upper a)) ∧
    (∀ a : M.side, Nonempty (FaceLocalChart M.side a)) := by
  dsimp only
  let M := markImage (rawMotionAt O i) S.rawMarking
  let j1 := (S.lowerEnd,S.upperCut); let B1 := chosenBox O i j1 hnU
  let S1 := (rawMotionAt O i).finish '' S.lowBand.mark.side
  let S2 := (rawMotionAt O i).finish '' S.highBand.mark.side
  have hdec := chamber_side_in_boxes O i S hnU hcrossU hcrossL
  have hlow_f := chamber_lowBand_faces O i S hnU hcrossU hrawU
  let L_negF_G : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  let L_G_F : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  let L_F_G : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)
  let L_negF_diff : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun q => (-q.1,q.2 - q.1)
      invFun := fun q => (-q.1,q.2 - q.1)
      left_inv := fun q => Prod.ext (by simp) (by ring)
      right_inv := fun q => Prod.ext (by simp) (by ring)
      map_add' := fun a b => Prod.ext (by simp [Prod.fst_add]; ring) (by simp [Prod.fst_add,Prod.snd_add]; ring)
      map_smul' := fun r a => Prod.ext (by simp) (by simp [mul_sub])
      continuous_toFun := continuous_fst.neg.prodMk (continuous_snd.sub continuous_fst)
      continuous_invFun := continuous_fst.neg.prodMk (continuous_snd.sub continuous_fst) }
  let L_G_diff : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun q => (q.2,q.2 - q.1)
      invFun := fun q => (q.1 - q.2,q.1)
      left_inv := fun q => Prod.ext (by ring) rfl
      right_inv := fun q => Prod.ext rfl (by ring)
      map_add' := fun a b => Prod.ext rfl (by simp [Prod.fst_add,Prod.snd_add]; ring)
      map_smul' := fun r a => Prod.ext rfl (by simp [mul_sub])
      continuous_toFun := continuous_snd.prodMk (continuous_snd.sub continuous_fst)
      continuous_invFun := (continuous_fst.sub continuous_snd).prodMk continuous_fst }
  let L_F_sum : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun q => (q.1,q.2 + q.1)
      invFun := fun q => (q.1,q.2 - q.1)
      left_inv := fun q => Prod.ext rfl (by ring)
      right_inv := fun q => Prod.ext rfl (by ring)
      map_add' := fun a b => Prod.ext rfl (by simp [Prod.fst_add,Prod.snd_add]; ring)
      map_smul' := fun r a => Prod.ext rfl (by simp [mul_add])
      continuous_toFun := continuous_fst.prodMk (continuous_snd.add continuous_fst)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_fst) }
  let L_G_sum : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun q => (q.2,q.2 + q.1)
      invFun := fun q => (q.2 - q.1,q.1)
      left_inv := fun q => Prod.ext (by ring) rfl
      right_inv := fun q => Prod.ext rfl (by ring)
      map_add' := fun a b => Prod.ext rfl (by simp [Prod.fst_add,Prod.snd_add]; ring)
      map_smul' := fun r a => Prod.ext rfl (by simp [mul_add])
      continuous_toFun := continuous_snd.prodMk (continuous_snd.add continuous_fst)
      continuous_invFun := (continuous_snd.sub continuous_fst).prodMk continuous_fst }
  refine ⟨fun a => ?_,fun a => ?_,fun a => ?_⟩
  · by_cases hs : a.val ∈ M.side
    · rcases (hdec.2.2.2 ▸ hs : a.val ∈ S1 ∪ S2) with h1 | h2
      · refine faceChart_of_bevel_affine O i hnU a (hdec.1 h1) L_negF_G (-B1.radius,0) ?_
        filter_upwards [B1.localBox.region_open.mem_nhds (hdec.1 h1)] with y hy
        rw [(hlow_f y hy).2.2.1,(hlow_f y hy).1]
        change (_ ∧ _) ↔ 0 ≤ -B1.depths.cut y + -B1.radius ∧ ridgeDepth O i j1.1 y + 0 = 0
        constructor
        · rintro ⟨⟨_,_,hs'⟩,hg0⟩; exact ⟨by linarith,by linarith⟩
        · rintro ⟨hf',hg0⟩; exact ⟨⟨by linarith,by linarith [B1.radius_pos],by linarith⟩,by linarith⟩
      · by_cases hnL : 0 < cutIndex O i S.lowerCut
        · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
          have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
          refine faceChart_of_bevel_affine O i hnL a (hdec.2.1 hnL h2) L_G_F (-B2.radius,0) ?_
          filter_upwards [B2.localBox.region_open.mem_nhds (hdec.2.1 hnL h2)] with y hy
          rw [(hhf y hy).2.2.1,(hhf y hy).1]
          change (_ ∧ _) ↔ 0 ≤ ridgeDepth O i (!S.lowerEnd) y + -B2.radius ∧ B2.depths.cut y + 0 = 0
          constructor
          · rintro ⟨⟨_,_,hs'⟩,hf0⟩; exact ⟨by linarith,by linarith⟩
          · rintro ⟨hg',hf0⟩; exact ⟨⟨by linarith [B2.radius_pos],by linarith,by linarith⟩,by linarith⟩
        · rw [hdec.2.2.1 hnL] at h2; exact h2.elim
    · have hnb : a.val ∉ cylinderBoundary U := mark_free_off_physical O i (C.K_bdry_free (interior_subset (C.bdry_in_K (M.boundary_eq ▸ Or.inl (Or.inl a.property)))))
      obtain ⟨hcar,hsurj⟩ := C.hlow_germ a.val ⟨a.property,hs⟩
      refine faceLocalChart_of_scalar a hnb C.germ.height (Eventually.of_forall C.germ.smooth) hsurj ?_
      filter_upwards [hcar] with y hy
      exact ⟨fun hL => C.germ.height_low y hL,fun h0 => (C.hlow_iff y (hy.2 h0.ge)).1 h0⟩
  · by_cases hs : a.val ∈ M.side
    · rcases (hdec.2.2.2 ▸ hs : a.val ∈ S1 ∪ S2) with h1 | h2
      · refine faceChart_of_bevel_affine O i hnU a (hdec.1 h1) L_G_F (-B1.radius,0) ?_
        filter_upwards [B1.localBox.region_open.mem_nhds (hdec.1 h1)] with y hy
        rw [(hlow_f y hy).2.2.2.1,(hlow_f y hy).1]
        change (_ ∧ _) ↔ 0 ≤ ridgeDepth O i j1.1 y + -B1.radius ∧ B1.depths.cut y + 0 = 0
        constructor
        · rintro ⟨⟨_,_,hs'⟩,hf0⟩; exact ⟨by linarith,by linarith⟩
        · rintro ⟨hg',hf0⟩; exact ⟨⟨by linarith [B1.radius_pos],by linarith,by linarith⟩,by linarith⟩
      · by_cases hnL : 0 < cutIndex O i S.lowerCut
        · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
          have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
          refine faceChart_of_bevel_affine O i hnL a (hdec.2.1 hnL h2) L_F_G (-B2.radius,0) ?_
          filter_upwards [B2.localBox.region_open.mem_nhds (hdec.2.1 hnL h2)] with y hy
          rw [(hhf y hy).2.2.2.1,(hhf y hy).1]
          change (_ ∧ _) ↔ 0 ≤ B2.depths.cut y + -B2.radius ∧ ridgeDepth O i (!S.lowerEnd) y + 0 = 0
          constructor
          · rintro ⟨⟨_,_,hs'⟩,hg0⟩; exact ⟨by linarith,by linarith⟩
          · rintro ⟨hf',hg0⟩; exact ⟨⟨by linarith,by linarith [B2.radius_pos],by linarith⟩,by linarith⟩
        · rw [hdec.2.2.1 hnL] at h2; exact h2.elim
    · have hnb : a.val ∉ cylinderBoundary U := mark_free_off_physical O i (C.K_bdry_free (interior_subset (C.bdry_in_K (M.boundary_eq ▸ Or.inr a.property))))
      obtain ⟨hcar,hsurj⟩ := C.hhigh_germ a.val ⟨a.property,hs⟩
      have hsurj' : Surjective (mfderiv nativeModel 𝓘(ℝ) (fun y => 1 - C.germ.height y) a.val) := by
        change Surjective (mvfderiv nativeModel (fun y => 1 - C.germ.height y) a.val)
        intro r; obtain ⟨v,hv⟩ := hsurj (-r); refine ⟨v,?_⟩
        have hsub : mvfderiv nativeModel (fun y => 1 - C.germ.height y) a.val = -mvfderiv nativeModel C.germ.height a.val := by
          apply ContinuousLinearMap.ext; intro w
          have h := congrArg (fun L => L w) ((hasMFDerivAt_const (I := nativeModel) (I' := 𝓘(ℝ)) (1:ℝ) a.val).sub
            ((C.germ.smooth a.val).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
          change mfderiv nativeModel 𝓘(ℝ) ((fun _ => 1) - C.germ.height) a.val w = -mvfderiv nativeModel C.germ.height a.val w
          rw [h]; change 0 - mvfderiv nativeModel C.germ.height a.val w = _; ring
        rw [hsub]; change -(mvfderiv nativeModel C.germ.height a.val v) = r
        rw [show mvfderiv nativeModel C.germ.height a.val v = -r from hv,neg_neg]
      refine faceLocalChart_of_scalar a hnb (fun y => 1 - C.germ.height y)
        (Eventually.of_forall (contMDiff_const.sub C.germ.smooth)) hsurj' ?_
      filter_upwards [hcar] with y hy
      exact ⟨fun hU => by rw [C.germ.height_high y hU,sub_self],fun h0 => (C.hhigh_iff y (hy.2 (by linarith))).1 (by linarith)⟩
  · rcases (hdec.2.2.2 ▸ a.property : a.val ∈ S1 ∪ S2) with h1 | h2
    · have ha1 := hlow_f a.val (hdec.1 h1)
      have hcar := ha1.1.1 (M.side_in a.property); have hsum := (ha1.2.1.1 a.property).2
      by_cases hg0 : 0 < ridgeDepth O i j1.1 a.val
      · refine faceChart_of_bevel_affine O i hnU a (hdec.1 h1) L_negF_diff (0,-B1.radius) ?_
        filter_upwards [B1.localBox.region_open.mem_nhds (hdec.1 h1),
          (isOpen_Ioi.preimage (ridgeDepth_smooth O i j1.1).continuous).mem_nhds hg0] with y hy hyg
        rw [(hlow_f y hy).2.1,(hlow_f y hy).1]
        change (_ ∧ _) ↔ 0 ≤ -B1.depths.cut y + 0 ∧ (ridgeDepth O i j1.1 y - B1.depths.cut y) + -B1.radius = 0
        constructor
        · rintro ⟨⟨_,hf,_⟩,hs'⟩; exact ⟨by linarith,by linarith⟩
        · rintro ⟨hf,hs'⟩; exact ⟨⟨hyg.le,by linarith,by linarith⟩,by linarith⟩
      · have hflt : B1.depths.cut a.val < 0 := by linarith [hcar.1,B1.radius_pos]
        refine faceChart_of_bevel_affine O i hnU a (hdec.1 h1) L_G_diff (0,-B1.radius) ?_
        filter_upwards [B1.localBox.region_open.mem_nhds (hdec.1 h1),
          (isOpen_Iio.preimage B1.depths.smooth.continuous).mem_nhds hflt] with y hy hyf
        rw [(hlow_f y hy).2.1,(hlow_f y hy).1]
        change (_ ∧ _) ↔ 0 ≤ ridgeDepth O i j1.1 y + 0 ∧ (ridgeDepth O i j1.1 y - B1.depths.cut y) + -B1.radius = 0
        constructor
        · rintro ⟨⟨hg,_,_⟩,hs'⟩; exact ⟨by linarith,by linarith⟩
        · rintro ⟨hg,hs'⟩; exact ⟨⟨by linarith,hyf.le,by linarith⟩,by linarith⟩
    · by_cases hnL : 0 < cutIndex O i S.lowerCut
      · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
        have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
        have ha2 := hhf a.val (hdec.2.1 hnL h2)
        have hcar := ha2.1.1 (M.side_in a.property); have hsum := (ha2.2.1.1 a.property).2
        by_cases hg0 : 0 < ridgeDepth O i (!S.lowerEnd) a.val
        · refine faceChart_of_bevel_affine O i hnL a (hdec.2.1 hnL h2) L_F_sum (0,-B2.radius) ?_
          filter_upwards [B2.localBox.region_open.mem_nhds (hdec.2.1 hnL h2),
            (isOpen_Ioi.preimage (ridgeDepth_smooth O i (!S.lowerEnd)).continuous).mem_nhds hg0] with y hy hyg
          rw [(hhf y hy).2.1,(hhf y hy).1]
          change (_ ∧ _) ↔ 0 ≤ B2.depths.cut y + 0 ∧ (ridgeDepth O i (!S.lowerEnd) y + B2.depths.cut y) + -B2.radius = 0
          constructor
          · rintro ⟨⟨_,hf,_⟩,hs'⟩; exact ⟨by linarith,by linarith⟩
          · rintro ⟨hf,hs'⟩; exact ⟨⟨hyg.le,by linarith,by linarith⟩,by linarith⟩
        · have hflt : 0 < B2.depths.cut a.val := by linarith [hcar.1,B2.radius_pos]
          refine faceChart_of_bevel_affine O i hnL a (hdec.2.1 hnL h2) L_G_sum (0,-B2.radius) ?_
          filter_upwards [B2.localBox.region_open.mem_nhds (hdec.2.1 hnL h2),
            (isOpen_Ioi.preimage B2.depths.smooth.continuous).mem_nhds hflt] with y hy hyf
          rw [(hhf y hy).2.1,(hhf y hy).1]
          change (_ ∧ _) ↔ 0 ≤ ridgeDepth O i (!S.lowerEnd) y + 0 ∧ (ridgeDepth O i (!S.lowerEnd) y + B2.depths.cut y) + -B2.radius = 0
          constructor
          · rintro ⟨⟨hg,_,_⟩,hs'⟩; exact ⟨by linarith,by linarith⟩
          · rintro ⟨hg,hs'⟩; exact ⟨⟨by linarith,hyf.le,by linarith⟩,by linarith⟩
      · rw [hdec.2.2.1 hnL] at h2; exact h2.elim

theorem chamber_side_nonempty (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) :
    (markImage (rawMotionAt O i) S.rawMarking).side.Nonempty := by
  let j := (S.lowerEnd,S.upperCut); let B := chosenBox O i j hnU
  have hlow_band : S.lowBand = sideBandOfBox B (chosenClearance_spec O i j).2.2 true
      (fun _ hz hg hf => S.readUpper _ (chosenClearance_spec O i j).2.2 hz hg hf) := by
    dsimp only [ChamberSpec.lowBand]; rw [dite_eq_left hnU]
  obtain ⟨k0,hk0⟩ := ridgeAt_nonempty O i j hnU
  let K := ridgeAt O i j; let : CompactSpace K := isCompact_iff_compactSpace.mp (ridgeAt_compact O i j)
  let l := bevelLine true B.radius
  have hl : ∀ t, l t ∈ depthBox B.scale := bevelLine_inBox true B.radius_pos (by linarith [B.radius_pos,B.radius_small])
  let y := stripParam B.localBox l hl ((⟨k0,hk0⟩ : K),(0 : Icc (0:ℝ) 1))
  have hy : y ∈ S.lowBand.mark.side := by rw [hlow_band]; exact mem_range_self ((⟨k0,hk0⟩ : K),(0 : Icc (0:ℝ) 1))
  exact ⟨(rawMotionAt O i).finish y,mem_image_of_mem _ (Or.inl hy)⟩

end Poincare4D.H2N
