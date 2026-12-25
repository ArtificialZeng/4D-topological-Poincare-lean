import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_AssignedPoleTransition4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact closed-collar clearance radii for the retained base, including the
dependence on the width of the normal disk in the assigned donor chart. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private chordBox compact_chordBox from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedReceivingCollar4D
open private halfScale_mem_full_04B0 from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04B0_DonorNormalExpandAndPoleMatch4D
open private last_contact from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_AssignedPoleTransition4D

/-- Closed chord collar with inner angular radius b and full normal disks of width w. -/
def cdxAstra25_closedChordCollar (b w : ℝ) : Set Euc4 :=
  {z | b ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1/4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ w}

private theorem maximal_contact_frontier {M : Type} [MetricSpace M] {Z : Set M} (hZ : IsClosed Z)
    {H : Euc4 → M} (hH : ContinuousOn H chordBox)
    (clear : ∀ z ∈ cdxUltra25_literalDonorRimDom, H z ∉ Z)
    {w : unitInterval} {z : Euc4} {r : ℝ} (hr : 0 < r) (hr' : r < 1/4)
    (hnorm : ‖(euc4ToEuc2Prod z).1‖ = r) (hd : ‖(euc4ToEuc2Prod z).2‖ ≤ w)
    (hIn : H z ∈ Z)
    (maximal : ∀ y ∈ chordBox, ‖(euc4ToEuc2Prod y).2‖ ≤ w → H y ∈ Z →
      ‖(euc4ToEuc2Prod y).1‖ ≤ r) : H z ∈ frontier Z := by
  let ξ := r⁻¹ • (euc4ToEuc2Prod z).1
  let n := (euc4ToEuc2Prod z).2
  have hξ : ‖ξ‖ = 1 := by
    dsimp only [ξ]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),hnorm,inv_mul_cancel₀ hr.ne']
  let ray (s : ℝ) := euc2ProdToEuc4 (s • ξ,n)
  have hnorm' (s : ℝ) (hs : 0 ≤ s) : ‖(euc4ToEuc2Prod (ray s)).1‖ = s := by
    simp only [ray,euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_of_nonneg hs,hξ,mul_one]
  have hn (s : ℝ) : (euc4ToEuc2Prod (ray s)).2 = n := by simp only [ray,euc4ToEuc2Prod_euc2ProdToEuc4]
  have hmem (s : ℝ) (hs : s ∈ Icc 0 (1/4:ℝ)) : ray s ∈ chordBox := by
    exact ⟨(hnorm' s hs.1).symm ▸ hs.2,(hn s).symm ▸ hd.trans w.property.2⟩
  have hRz : ray r = z := by
    dsimp only [ray,ξ,n]
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,euc2ProdToEuc4_euc4ToEuc2Prod]
  have hRay : Continuous ray := contDiff_euc2ProdToEuc4.continuous.comp
    ((continuous_id.smul continuous_const).prodMk continuous_const)
  have hstart : H (ray r) ∈ Z := by rwa [hRz]
  have hend : H (ray (1/4)) ∉ Z := clear _ ⟨hnorm' _ (by norm_num),(hn _).symm ▸ hd.trans w.property.2⟩
  obtain ⟨t,ht,hfr,_⟩ := last_contact (f := fun s => H (ray s)) hZ hr.le hr'.le
    (hH.comp hRay.continuousOn hmem) hstart hend
  have ht0 : 0 ≤ t := hr.le.trans ht.1
  have htmax := maximal (ray t) (hmem t ⟨ht0,ht.2.le⟩) ((hn t).symm ▸ hd) (hZ.closure_eq ▸ hfr.1)
  rw [hnorm' t ht0] at htmax
  rwa [htmax.antisymm ht.1,hRz] at hfr

private theorem contact_threshold {M : Type} [MetricSpace M] {Z : Set M} (hZ : IsClosed Z)
    {H : Euc4 → M} (hH : ContinuousOn H chordBox)
    (clear : ∀ z ∈ cdxUltra25_literalDonorRimDom, H z ∉ Z)
    (seed : ∃ u : Euc 2, 0 < ‖u‖ ∧ ‖u‖ ≤ 1/4 ∧ H (euc2ProdToEuc4 (u,0)) ∈ Z) :
    ∃ R : unitInterval → ℝ, Monotone R ∧ ∀ w,
      0 < R w ∧ R w < 1/4 ∧
      (∃ z ∈ cdxAstra25_closedChordCollar (R w) w, ‖(euc4ToEuc2Prod z).1‖ = R w ∧ H z ∈ frontier Z) ∧
      ∀ b : ℝ, Disjoint (H '' cdxAstra25_closedChordCollar b w) Z ↔ R w < b := by
  classical
  let _ : CompactSpace chordBox := isCompact_iff_compactSpace.mp compact_chordBox
  let ang (z : chordBox) := ‖(euc4ToEuc2Prod z.val).1‖
  let dep (z : chordBox) := ‖(euc4ToEuc2Prod z.val).2‖
  have ha : Continuous ang := euc4FstCLM.continuous.norm.comp continuous_subtype_val
  have hd : Continuous dep := euc4SndCLM.continuous.norm.comp continuous_subtype_val
  have one (w : unitInterval) : ∃ b, 0 < b ∧ b < 1/4 ∧
      (∃ z ∈ cdxAstra25_closedChordCollar b w, ‖(euc4ToEuc2Prod z).1‖ = b ∧ H z ∈ frontier Z) ∧
      ∀ j : ℝ, Disjoint (H '' cdxAstra25_closedChordCollar j w) Z ↔ b < j := by
    let B : Set chordBox := (fun z : chordBox => H z.val) ⁻¹' Z ∩ {z | dep z ≤ w.val}
    have comp : IsCompact B := ((hZ.preimage
      (continuousOn_iff_continuous_domRestrict.mp hH)).inter (isClosed_le hd continuous_const)).isCompact
    obtain ⟨u,hu,huc,hit⟩ := seed
    let v : chordBox := ⟨euc2ProdToEuc4 (u,0),by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).1‖ ≤ 1/4 ∧ _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨huc,by simp⟩⟩
    have sv : v ∈ B := ⟨hit,by simpa [v,dep,euc4ToEuc2Prod_euc2ProdToEuc4] using w.property.1⟩
    obtain ⟨z,hz,hm⟩ := comp.exists_isMaxOn ⟨v,sv⟩ ha.continuousOn
    have hpos : 0 < ang v := by simpa [ang,v,euc4ToEuc2Prod_euc2ProdToEuc4] using hu
    have hR : 0 < ang z := hpos.trans_le (hm sv)
    have hR' : ang z < 1/4 := lt_of_le_of_ne z.property.1 (fun he => clear z.val ⟨he,z.property.2⟩ hz.1)
    have maximal (y : Euc4) (hy : y ∈ chordBox) (hdw : ‖(euc4ToEuc2Prod y).2‖ ≤ w) (h : H y ∈ Z) :
        ‖(euc4ToEuc2Prod y).1‖ ≤ ang z := by
      change ang (⟨y,hy⟩ : chordBox) ≤ ang z
      exact (isMaxOn_iff.mp hm) ⟨y,hy⟩ ⟨h,hdw⟩
    have hc : z.val ∈ cdxAstra25_closedChordCollar (ang z) w := ⟨le_rfl,z.property.1,hz.2⟩
    refine ⟨ang z,hR,hR',⟨z.val,hc,rfl,maximal_contact_frontier (w := w) (z := z.val)
      hZ hH clear hR hR' rfl hz.2 hz.1 maximal⟩,?_⟩
    intro b
    constructor
    · intro hdj
      by_contra! hle
      exact disjoint_left.mp hdj ⟨z.val,⟨hle,hc.2⟩,rfl⟩ hz.1
    · intro hb
      apply disjoint_left.mpr
      rintro _ ⟨y,hy,rfl⟩ h
      exact hb.not_ge (hy.1.trans (maximal y ⟨hy.2.1,hy.2.2.trans w.property.2⟩ hy.2.2 h))
  choose R hpos hb witness classify using one
  refine ⟨R,?_,fun w => ⟨hpos w,hb w,witness w,classify w⟩⟩
  intro w v huv
  by_contra! hR
  obtain ⟨x,hx,hn,hfr⟩ := witness w
  have hs : x ∈ cdxAstra25_closedChordCollar (R w) v := ⟨hx.1,hx.2.1,hx.2.2.trans huv⟩
  exact disjoint_left.mp ((classify v _).mpr hR) ⟨x,hs,rfl⟩ (hZ.closure_eq ▸ hfr.1)

private theorem width_room {M : Type} [MetricSpace M] {Z : Set M} (hZ : IsClosed Z)
    {H : Euc4 → M} (hH : ContinuousOn H chordBox) {b : ℝ}
    (avoid : Disjoint (H '' cdxAstra25_closedChordCollar b 0) Z) :
    ∃ w : unitInterval, 0 < w.val ∧ Disjoint (H '' cdxAstra25_closedChordCollar b w) Z := by
  let _ : CompactSpace chordBox := isCompact_iff_compactSpace.mp compact_chordBox
  let B : Set chordBox := (fun z : chordBox => H z.val) ⁻¹' Z ∩
    {z | b ≤ ‖(euc4ToEuc2Prod z.val).1‖}
  have compact : IsCompact B := ((hZ.preimage (continuousOn_iff_continuous_domRestrict.mp hH)).inter
    (isClosed_le continuous_const (euc4FstCLM.continuous.norm.comp continuous_subtype_val))).isCompact
  let dep (z : chordBox) := ‖(euc4ToEuc2Prod z.val).2‖
  have room (w : unitInterval) (h : ∀ z ∈ B, w.val < dep z) :
      Disjoint (H '' cdxAstra25_closedChordCollar b w) Z := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hit
    let z : chordBox := ⟨x,hx.2.1,hx.2.2.trans w.property.2⟩
    exact hx.2.2.not_gt (h z ⟨hit,hx.1⟩)
  by_cases hn : B.Nonempty
  · obtain ⟨x,hx,hm⟩ := compact.exists_isMinOn hn
      (show ContinuousOn dep B from (euc4SndCLM.continuous.norm.comp continuous_subtype_val).continuousOn)
    have pos : 0 < dep x := lt_of_not_ge fun h => disjoint_left.mp avoid
      ⟨x.val,⟨hx.2,x.property.1,h⟩,rfl⟩ hx.1
    let w : unitInterval := ⟨dep x/2,(half_pos pos).le,by linarith [show dep x ≤ 1 from x.property.2]⟩
    exact ⟨w,half_pos pos,room w fun z hz => (half_lt_self pos).trans_le (hm hz)⟩
  · exact ⟨1,by norm_num,room 1 fun x hx => (hn ⟨x,hx⟩).elim⟩

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η)) K ι}
  {Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P}
  {hL : SwarmCliffordModelLiftEq_v5 Q}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL} {oc : Sub24OutwardCaps Q hL}
  {sep : Extra05Round1SeparatedCapsV2 η Q hL oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Q S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- A sharp clearance threshold for every normal width, from the zero sheet
through the whole normal disk, on the same assigned capped donor. -/
theorem cdxAstra25_assigned_pole_collar_threshold (D : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (D b) p s))
    (i : Bool × S2BPuncIdx Sel) (hReceiver : CdxAstra25CappedReceiverAt D C i) :
    let T := (D i.1).torus i.2
    let H := T.torusMap ∘ torusNormalScale (1/2) ∘ torusChordMap
    let Z := S1.B.swarmRetainedBase S1.ρ (cdxAstra25_partnerBase Sel i.2)
    ∃ R : unitInterval → ℝ, Monotone R ∧ ∀ w,
      0 < R w ∧ R w < 1/4 ∧
      (∃ z ∈ cdxAstra25_closedChordCollar (R w) w, ‖(euc4ToEuc2Prod z).1‖ = R w ∧ H z ∈ frontier Z) ∧
      ∀ b : ℝ, Disjoint (H '' cdxAstra25_closedChordCollar b w) Z ↔ R w < b := by
  intro T H Z
  let k := cdxAstra25_partnerBase Sel i.2
  have hF := T.htor_cd.continuousOn.comp
    ((contDiffOn_torusNormalScale (1/2)).continuousOn.mono fun _ hx =>
      (swarmFullThickTorus4D_subset_openDom hx).1) fun _ hx => T.htor_dom_full (halfScale_mem_full_04B0 hx)
  apply contact_threshold (s2b_isCompact_swarmRetainedBase S1 k).isClosed
  · exact hF.comp (SwarmV5.contDiffOn_torusChordMap.continuousOn.mono fun x hx => by
      change ‖(euc4ToEuc2Prod x).1‖ < 2
      linarith [hx.1]) fun x hx => by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod x]
        exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (hx.1.trans (by norm_num)) hx.2
  · intro z hz hh
    have hZstage : Z ⊆ (S1.T k).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq]; exact subset_union_left
    have hz' := torusChordMap_mem_modelPuncturedTorus4D
      (show 1/4 ≤ ‖(euc4ToEuc2Prod z).1‖ from hz.1.ge) (hz.1.le.trans (by norm_num)) hz.2
    exact disjoint_left.mp ((D i.1).properties.2.2.1 i.2 k)
      ⟨_,torusNormalScale_mem_torus (by norm_num : (0:ℝ)<1/2) (by norm_num) hz',rfl⟩ (hZstage hh)
  · obtain ⟨c,a,_,ha,_,hc,_,_,last⟩ := cdxAstra25_assigned_donor_last_retained_contact D C i hReceiver
    let θ : BoundaryS1 := ⟨torusBaseE0,mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
    obtain ⟨t,ht,hz,_⟩ := last θ
    have ht0 := ha.trans_le ht.1
    have hn : ‖t • θ.val‖ = t := by
      rw [norm_smul,Real.norm_of_nonneg ht0.le,mem_sphere_zero_iff_norm.mp θ.property,mul_one]
    exact ⟨t • θ.val,hn.symm ▸ ht0,hn.symm ▸ (ht.2.trans hc).le,
      (s2b_isCompact_swarmRetainedBase S1 k).isClosed.closure_eq ▸ hz.1⟩

private theorem thin_annulus (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel)
    {b : ℝ} (hb : 0 < b) (hbc : b < 1/4) {d : unitInterval} (hd : 0 < d.val) :
    let T := D.torus p
    let H := T.torusMap ∘ torusNormalScale (1/2) ∘ torusChordMap
    ∃ A : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = H (euc2ProdToEuc4 (b • q.1.1.1,d.val • q.1.2.1))) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        H (euc2ProdToEuc4 ((1/4:ℝ) • q.1.1.1,d.val • q.1.2.1))) ∧
      A.F '' cdx25B_annulus ⊆ H '' cdxAstra25_closedChordCollar b d := by
  intro T H
  obtain ⟨A_euc,hIn,hOut,hRange⟩ := sub24Prot_04B0_normal_scale_annulus_euc hb hbc hd hd true true
  let U₀ := torusThickOpenDom ∩ torusNormalScale (1 / 2) ⁻¹' T.torusOpenDom
  obtain ⟨hU₀, hFcd, hFbij⟩ := cdx25B2_precomp_regular isOpen_torusThickOpenDom T.htor_open
    T.htor_cd T.htor_bij (contDiffOn_torusNormalScale (1 / 2))
    (fun _ hz => torusNormalScale_bijective_fderiv (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hz)
  let U₁ := chordDomA3 ∩ torusChordMap ⁻¹' U₀
  obtain ⟨hU₁, hHcd, hHbij⟩ := cdx25B2_precomp_regular isOpen_chordDomA3 hU₀
    hFcd hFbij chordMap_smooth_A3 chordMap_bijective_fderiv_A3
  have hmem_U₁ : ∀ w : Euc4, ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 → ‖(euc4ToEuc2Prod w).2‖ ≤ 1 →
      w ∈ U₁ ∧ torusChordMap w ∈ swarmFullThickTorus4D := fun w hq hv => by
    have hfull : torusChordMap w ∈ swarmFullThickTorus4D := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]
      exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D
        (by change ‖(euc4ToEuc2Prod w).1‖ ≤ 1; linarith) hv
    exact ⟨⟨⟨by change ‖(euc4ToEuc2Prod w).1‖ < 1; linarith,
      by change ‖(euc4ToEuc2Prod w).2‖ < 3 / 2; linarith⟩,
      ⟨(swarmFullThickTorus4D_subset_openDom hfull).1, T.htor_dom_full (halfScale_mem_full_04B0 hfull)⟩⟩,
      hfull⟩
  have hH_inj : Set.InjOn H {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hf1 := (hmem_U₁ w₁ hw₁.1 hw₁.2).2; have hf2 := (hmem_U₁ w₂ hw₂.1 hw₂.2).2
    have hts := T.htor_inj_full (halfScale_mem_full_04B0 hf1) (halfScale_mem_full_04B0 hf2) hEq
    have hcm := torusNormalScale_injOn (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (swarmFullThickTorus4D_subset_openDom hf1).1 (swarmFullThickTorus4D_subset_openDom hf2).1 hts
    have h1 := (SwarmV5.torusChordInv_torusChordMap (by linarith [hw₁.1]) (by linarith [hw₁.2])).2
    have h2 := (SwarmV5.torusChordInv_torusChordMap (by linarith [hw₂.1]) (by linarith [hw₂.2])).2
    rw [← h1, ← h2, hcm]
  have hSubU₁ : A_euc.F '' cdx25B_annulus ⊆ U₁ := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨_, hq, _, hv⟩ := hRange z hz
    rw [max_self] at hv
    exact (hmem_U₁ _ hq (hv.trans d.property.2)).1
  have hA_cd_euc : ContDiffOn ℝ ∞ A_euc.F A_euc.U := contMDiffOn_iff_contDiffOn.mp A_euc.hcd
  have hA_bij_euc : ∀ z ∈ A_euc.U, Bijective (fderiv ℝ A_euc.F z) := fun z hz => by
    simpa [chartAt, Function.comp_def] using A_euc.hbij z hz
  obtain ⟨hW_open, hW_cd, hW_bij⟩ :=
    cdx25B2_precomp_regular A_euc.hU hU₁ hHcd hHbij hA_cd_euc hA_bij_euc
  let A : Cdx25B2RegularAnnulus M := {
    U := A_euc.U ∩ A_euc.F ⁻¹' U₁
    F := H ∘ A_euc.F
    hU := hW_open
    hSub := fun z hz => ⟨A_euc.hSub hz, hSubU₁ ⟨z, hz, rfl⟩⟩
    hcd := hW_cd
    hbij := hW_bij
    hinj := fun z₁ hz₁ z₂ hz₂ hEq => by
      obtain ⟨_, hq1, _, hv1⟩ := hRange z₁ hz₁; rw [max_self] at hv1
      obtain ⟨_, hq2, _, hv2⟩ := hRange z₂ hz₂; rw [max_self] at hv2
      exact A_euc.hinj hz₁ hz₂ (hH_inj ⟨hq1, hv1.trans d.property.2⟩ ⟨hq2, hv2.trans d.property.2⟩ hEq) }
  have hid (v : Euc 2) : tgReflX2D true v = v := by ext k; fin_cases k <;> simp [tgReflX2D]
  simp only [hid] at hIn hOut
  refine ⟨A,fun q => congrArg H (hIn q),fun q => congrArg H (hOut q),?_⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨hl,hr,_,hn⟩ := hRange z hz
  exact ⟨A_euc.F z,⟨hl,hr,(show ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ ≤ d.val by simpa only [max_self] using hn)⟩,rfl⟩

/-- At every radius above the zero-sheet threshold a positive normal width
works, and the donor carries an embedded full-framed annulus at that width. -/
theorem cdxAstra25_regular_collar_above_zero_threshold (D : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (D b) p s))
    (i : Bool × S2BPuncIdx Sel) (hReceiver : CdxAstra25CappedReceiverAt D C i) :
    let T := (D i.1).torus i.2
    let H := T.torusMap ∘ torusNormalScale (1/2) ∘ torusChordMap
    let Z := S1.B.swarmRetainedBase S1.ρ (cdxAstra25_partnerBase Sel i.2)
    ∃ R : unitInterval → ℝ, Monotone R ∧ ContinuousAt R 0 ∧ (∀ (w : unitInterval) b, Disjoint (H '' cdxAstra25_closedChordCollar b w) Z ↔ R w < b) ∧
      (∀ b > R 0, ∃ w : unitInterval, 0 < w.val ∧ R w < b) ∧
      ∀ b ∈ Ioo (R 0) (1/4), ∃ (w : unitInterval) (A : Cdx25B2RegularAnnulus M),
        0 < w.val ∧ R w < b ∧
        (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = H (euc2ProdToEuc4 (b • q.1.1.1,w.val • q.1.2.1))) ∧
        (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
          H (euc2ProdToEuc4 ((1/4:ℝ) • q.1.1.1,w.val • q.1.2.1))) ∧
        Disjoint (A.F '' cdx25B_annulus) Z := by
  intro T H Z
  obtain ⟨R,hmon,hR⟩ := cdxAstra25_assigned_pole_collar_threshold D C i hReceiver
  have hF := T.htor_cd.continuousOn.comp
    ((contDiffOn_torusNormalScale (1/2)).continuousOn.mono fun _ hx =>
      (swarmFullThickTorus4D_subset_openDom hx).1) fun _ hx => T.htor_dom_full (halfScale_mem_full_04B0 hx)
  have hH : ContinuousOn H chordBox :=
    hF.comp (SwarmV5.contDiffOn_torusChordMap.continuousOn.mono fun x hx => by
      change ‖(euc4ToEuc2Prod x).1‖ < 2
      linarith [hx.1]) fun x hx => by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod x]
        exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (hx.1.trans (by norm_num)) hx.2
  have fit (b : ℝ) (hb : R 0 < b) : ∃ w : unitInterval, 0 < w.val ∧ R w < b := by
    obtain ⟨w,hw,ha⟩ := width_room (s2b_isCompact_swarmRetainedBase S1 _).isClosed hH
      (((hR 0).2.2.2 b).mpr hb)
    exact ⟨w,hw,((hR w).2.2.2 b).mp ha⟩
  have atZero : ContinuousAt R 0 := by
    apply Metric.continuousAt_iff.mpr
    intro e he
    obtain ⟨w,hw,hr⟩ := fit (R 0 + e) (by linarith)
    refine ⟨w.val,hw,?_⟩
    intro x hx
    change dist x.val (0:ℝ) < w.val at hx
    rw [Real.dist_eq,sub_zero,abs_of_nonneg x.property.1] at hx
    have hlow : R 0 ≤ R x := hmon (show (0:unitInterval) ≤ x from x.property.1)
    have hupper : R x ≤ R w := hmon (show x ≤ w from hx.le)
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hlow)]
    linarith
  refine ⟨R,hmon,atZero,fun w b => (hR w).2.2.2 b,fit,?_⟩
  intro b hb
  obtain ⟨w,hw,hwb⟩ := fit b hb.1
  obtain ⟨A,hi,ho,sub⟩ := thin_annulus (D i.1) i.2 ((hR 0).1.trans hb.1) hb.2 hw
  exact ⟨w,A,hw,hwb,hi,ho,(((hR w).2.2.2 b).mpr hwb).mono_left sub⟩

#print axioms cdxAstra25_regular_collar_above_zero_threshold
/-- Both assigned banks at a legal Euclidean B self-crossing have the sharp threshold. -/
theorem cdxAstra25_euclidean_B_pole_collar_threshold (η : ControlRadius) :
    let P := a4WitnessDETInput (p1aPieceInputRadius (stage4TwoRoundEta_v4 η))
    ∃ (Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P) (hL : SwarmCliffordModelLiftEq_v5 Q)
      (oc : Sub24OutwardCaps Q hL) (probe : Sub24ForeignBaseProbe Q hL)
      (ε : SwarmV5.SwarmV4CapLabel Q → ℝ) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL)
      (sep : Extra05Round1SeparatedCapsV2 η Q hL oc S1)
      (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Q S1) (s2bZcore sep))
      (Sel : Extra05EPunctureSelection G) (p : S2BPuncIdx Sel)
      (R : Bool → CdxAstraV3BDonorFamily Sel) (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s)),
      Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η) P Q hL ∧
      V0Stage1ClearV3_ClosedLoc ε
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Q) ∪
          cdxUltra25B_angularReserveUnion Q) S1 ∧
      p.1.2.1.isRight = true ∧ p.1 = (Sel.partner p.1 p.2).1 ∧ (s2bZcore sep p.1).Nonempty ∧
      (∀ b, CdxAstra25DonorCaps (R b) (C b)) ∧
      ∀ b : Bool,
        let T := (R b).torus p
        let H := T.torusMap ∘ torusNormalScale (1/2) ∘ torusChordMap
        let Z := S1.B.swarmRetainedBase S1.ρ (cdxAstra25_partnerBase Sel p)
        ∃ radius : unitInterval → ℝ, Monotone radius ∧ ∀ w,
          0 < radius w ∧ radius w < 1/4 ∧
          (∃ z ∈ cdxAstra25_closedChordCollar (radius w) w,
            ‖(euc4ToEuc2Prod z).1‖ = radius w ∧ H z ∈ frontier Z) ∧
          ∀ b : ℝ, Disjoint (H '' cdxAstra25_closedChordCollar b w) Z ↔ radius w < b := by
  intro P
  obtain ⟨Q,hL,oc,probe,ε,S1,sep,G,Sel,R,C,hEx,clear,_,_,marked,_,caps,_,_,receiver,_,_,_⟩ :=
    cdxAstra25_euclidean_occupied_capped_transfers η
  obtain ⟨_,_,_,p,_,_,_,_,_,_,_,right,_,selfHit,_,inh⟩ := marked
  exact ⟨Q,hL,oc,probe,ε,S1,sep,G,Sel,p,R,C,hEx,clear,right,selfHit,inh,caps,fun b =>
    cdxAstra25_assigned_pole_collar_threshold R C (b,p) (receiver (b,p))⟩

#print axioms cdxAstra25_euclidean_B_pole_collar_threshold
#print axioms cdxAstra25_assigned_pole_collar_threshold
end Poincare4DModern.Core
