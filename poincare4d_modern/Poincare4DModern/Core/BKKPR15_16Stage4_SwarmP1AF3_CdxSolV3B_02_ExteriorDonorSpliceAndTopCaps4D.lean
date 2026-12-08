import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02_TwoHitFingerPushAndExteriorDonor_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_41_CarrierOnlyV3Assembly4D

/-!
# Relative donor receiving collars

The receiving annuli of the two actual donor banks can be restricted
towards their exact **full framed** outer rims to miss any additional
closed obstacle cleared by the donor. This restriction introduces
neither a radius loss nor any new intersections. In particular the
construction is compatible with already assembled branch bodies.

The new inner interface is a smaller collar of the old receiving
annulus. The incoming source-to-receiver splice remains a separate
geometric operation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section RelativeAnnulus

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- Exact outer collar domain of a regular annulus. -/
def cdxSolV3B_outerRim : Set Euc4 :=
  {z | ‖(euc4ToEuc2Prod z).1‖ = 3/2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}

private theorem annulus_compact : IsCompact cdx25B_annulus := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
  · apply (Metric.isBounded_closedBall (x := (0:Euc4)) (r := 2)).subset
    intro z hz
    rw [mem_closedBall_zero_iff]
    have hs := v0_euc4_norm_sq_split z
    have h₁ : ‖euc4FstCLM z‖ ≤ 3/2 := hz.2.1
    have h₂ : ‖euc4SndCLM z‖ ≤ 1 := hz.2.2
    nlinarith [norm_nonneg z,norm_nonneg (euc4FstCLM z),norm_nonneg (euc4SndCLM z)]

/-- Uniform positive radial reserve at the outer rim. Compactness
is essential here: pointwise openness would not provide a single
width valid for the full closed normal disk. -/
theorem cdxSolV3B_outerRim_buffer (A : Cdx25B2RegularAnnulus M)
    {Z : Set M} (hZ : IsClosed Z)
    (hR : Disjoint (A.F '' cdxSolV3B_outerRim) Z) :
    ∃ c : ℝ, 1 < c ∧ c < 3/2 ∧
      ∀ z ∈ cdx25B_annulus, c ≤ ‖(euc4ToEuc2Prod z).1‖ → A.F z ∉ Z := by
  let Bad := cdx25B_annulus ∩ A.F ⁻¹' Z
  have hBad : IsCompact Bad := by
    let _ : CompactSpace cdx25B_annulus := isCompact_iff_compactSpace.mp annulus_compact
    have hcl : IsClosed ((A.F ∘ Subtype.val : cdx25B_annulus → M) ⁻¹' Z) :=
      hZ.preimage (continuousOn_iff_continuous_domRestrict.mp (A.hcd.continuousOn.mono A.hSub))
    have himg : Subtype.val '' ((A.F ∘ Subtype.val : cdx25B_annulus → M) ⁻¹' Z) = Bad := by
      ext x; constructor
      · rintro ⟨⟨y, hy⟩, hyZ, rfl⟩; exact ⟨hy, hyZ⟩
      · rintro ⟨hx, hxZ⟩; exact ⟨⟨x,hx⟩,hxZ,rfl⟩
    rw [← himg]
    exact hcl.isCompact.image continuous_subtype_val
  by_cases hn : Bad.Nonempty
  · obtain ⟨z,hz,hm⟩ := hBad.exists_isMaxOn hn euc4FstCLM.continuous.norm.continuousOn
    have hlt : ‖(euc4ToEuc2Prod z).1‖ < 3/2 := by
      by_contra! h
      exact disjoint_left.mp hR ⟨z,⟨le_antisymm hz.1.2.1 h,hz.1.2.2⟩,rfl⟩ hz.2
    let c := (‖(euc4ToEuc2Prod z).1‖ + 3/2) / 2
    refine ⟨c,by dsimp [c]; linarith [hz.1.1],by dsimp [c]; linarith,?_⟩
    intro w hw hc hZw
    have hh := hm (show w ∈ Bad from ⟨hw,hZw⟩)
    change ‖(euc4ToEuc2Prod w).1‖ ≤ ‖(euc4ToEuc2Prod z).1‖ at hh
    dsimp [c] at hc
    linarith
  · exact ⟨5/4,by norm_num,by norm_num,fun z hz _ h => hn ⟨z,⟨hz,h⟩⟩⟩

/-- Restrict any regular annulus to its obstacle-free receiving collar.
The outer boundary stays literally fixed, including the whole normal
disk; the new inner boundary is an exact radial section of the old
annulus. The open collar acquires no points from the old outer rim. -/
theorem cdxSolV3B_restrict_receiving_annulus (A : Cdx25B2RegularAnnulus M)
    {Z : Set M} (hZ : IsClosed Z)
    (hR : Disjoint (A.F '' cdxSolV3B_outerRim) Z) :
    ∃ (c : ℝ) (A' : Cdx25B2RegularAnnulus M),
      1 < c ∧ c < 3/2 ∧
      (∀ q : attachingRegion, A'.F (handleToEuc4 q.1) =
        A.F (euc2ProdToEuc4 (c • q.1.1.1,q.1.2.1))) ∧
      (∀ q : attachingRegion,
        A'.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1))) ∧
      A'.F '' cdx25B_annulus ⊆ A.F '' cdx25B_annulus ∧
      A'.F '' cdx25B_openAnnulus ⊆ A.F '' cdx25B_openAnnulus ∧
      A'.F '' cdxSolV3B_outerRim = A.F '' cdxSolV3B_outerRim ∧
      Disjoint (A'.F '' cdx25B_annulus) Z := by
  obtain ⟨c,hc,hc',hSafe⟩ := cdxSolV3B_outerRim_buffer A hZ hR
  let L : ℝ := 2*(3/2-c)/c
  have hc0 : 0 < c := by linarith
  have hL : 0 < L := div_pos (by linarith) hc0
  have hCL : c*L = 2*(3/2-c) := by
    dsimp [L]
    field_simp
  let J := cdx25B2_radAffine c L
  let V := cdx25B2_radAffineDom L
  obtain ⟨hJcd,hJbij,hJinj⟩ := cdx25B2_radAffine_regular hc0 hL
  obtain ⟨hU,hFcd,hFbij⟩ :=
    cdx25B2_precomp_regular (cdx25B2_radAffineDom_open L) A.hU A.hcd A.hbij hJcd hJbij
  have hData (z : Euc4) (hz : z ∈ cdx25B_annulus) :
      z ∈ V ∧ J z ∈ cdx25B_annulus ∧
      ‖(euc4ToEuc2Prod (J z)).1‖ =
        c + 2*(3/2-c)*(‖(euc4ToEuc2Prod z).1‖-1) := by
    have hDom : z ∈ V := by
      refine ⟨lt_of_lt_of_le zero_lt_one hz.1,?_⟩
      have h := mul_nonpos_of_nonneg_of_nonpos hL.le (sub_nonpos.mpr hz.1)
      linarith
    have hn := cdx25B2_radAffine_norm hc0 hDom
    change ‖(euc4ToEuc2Prod (J z)).1‖ = _ at hn
    have he : ‖(euc4ToEuc2Prod (J z)).1‖ =
        c + 2*(3/2-c)*(‖(euc4ToEuc2Prod z).1‖-1) := by
      rw [hn]
      calc
        _ = c+(c*L)*(‖(euc4ToEuc2Prod z).1‖-1) := by ring
        _ = _ := by rw [hCL]
    have hlo : c ≤ ‖(euc4ToEuc2Prod (J z)).1‖ := by
      rw [he]
      linarith [mul_nonneg (show 0 ≤ 2*(3/2-c) by linarith) (sub_nonneg.mpr hz.1)]
    have hhi : ‖(euc4ToEuc2Prod (J z)).1‖ ≤ 3/2 := by
      rw [he]
      nlinarith [mul_nonneg (show 0 ≤ 2*(3/2-c) by linarith)
        (show 0 ≤ 3/2-‖(euc4ToEuc2Prod z).1‖ by linarith [hz.2.1])]
    exact ⟨hDom,⟨hc.le.trans hlo,hhi,by rw [cdx25B2_radAffine_snd]; exact hz.2.2⟩,he⟩
  let A' : Cdx25B2RegularAnnulus M :=
    ⟨V ∩ J ⁻¹' A.U,A.F ∘ J,hU,
      fun z hz => ⟨(hData z hz).1,A.hSub (hData z hz).2.1⟩,hFcd,hFbij,
      fun z hz w hw he => hJinj (hData z hz).1 (hData w hw).1
        (A.hinj (hData z hz).2.1 (hData w hw).2.1 he)⟩
  have hIn (q : attachingRegion) :
      A'.F (handleToEuc4 q.1) =
        A.F (euc2ProdToEuc4 (c • q.1.1.1,q.1.2.1)) := by
    change A.F (J (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))) = _
    rw [show J = cdx25B2_radAffine c L from rfl,← one_smul ℝ q.1.1.1,
      cdx25B2_radAffine_boundary c L zero_lt_one]
    simp
  have hOut (q : attachingRegion) :
      A'.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) := by
    change A.F (J _) = _
    rw [show J = cdx25B2_radAffine c L from rfl,
      cdx25B2_radAffine_boundary c L (by norm_num : (0:ℝ)<3/2)]
    have he : c*(1-L*(1-3/2)) = 3/2 := by nlinarith [hCL]
    rw [he]
  refine ⟨c,A',hc,hc',hIn,hOut,?_,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨J z,(hData z hz).2.1,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    have hd := hData z ⟨hz.1,hz.2.1.le,hz.2.2⟩
    refine ⟨J z,⟨hd.2.1.1,?_,hd.2.1.2.2⟩,rfl⟩
    rw [hd.2.2]
    nlinarith [mul_pos (show 0 < 2*(3/2-c) by linarith)
      (show 0 < 3/2-‖(euc4ToEuc2Prod z).1‖ by linarith [hz.2.1])]
  · ext m
    constructor <;> rintro ⟨z,hz,rfl⟩
    · obtain ⟨q,rfl⟩ := cdx25B2_at_radius (3/2) (by norm_num) hz.1 hz.2
      exact ⟨_,hz,(hOut q).symm⟩
    · obtain ⟨q,rfl⟩ := cdx25B2_at_radius (3/2) (by norm_num) hz.1 hz.2
      exact ⟨_,hz,hOut q⟩
  · rw [disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ hm
    have hd := hData z hz
    apply hSafe (J z) hd.2.1 _ hm
    rw [hd.2.2]
    linarith [mul_nonneg (show 0 ≤ 2*(3/2-c) by linarith) (sub_nonneg.mpr hz.1)]

/-- Join an incoming annulus to a relative receiver without losing its
literal donor rim. The seam smoothing is confined to a supplied open
room. Exact clearance of the closed output and the open annulus
follows from the corresponding input clearances; there is no
untracked change of the normal width. -/
theorem cdxSolV3B_join_incoming_to_receiver
    (I A : Cdx25B2RegularAnnulus M) {V Z B : Set M}
    (hV : IsOpen V)
    (hSeam : ∀ q : attachingRegion,
      I.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) = A.F (handleToEuc4 q.1))
    (hDisj : Disjoint (I.F '' cdx25B_openAnnulus) (A.F '' cdx25B_annulus))
    (hRoom : ∀ q : attachingRegion, A.F (handleToEuc4 q.1) ∈ V)
    (hI_B : Disjoint (I.F '' cdx25B_annulus) B)
    (hV_B : Disjoint V B)
    (hA_B : A.F '' cdx25B_annulus ∩ B = A.F '' cdxSolV3B_outerRim)
    (hA_open : Disjoint (A.F '' cdx25B_openAnnulus) B)
    (hI_Z : Disjoint (I.F '' cdx25B_annulus) Z)
    (hA_Z : Disjoint (A.F '' cdx25B_annulus) Z)
    (hV_Z : Disjoint V Z) :
    ∃ C : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, C.F (handleToEuc4 q.1) = I.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion,
        C.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1))) ∧
      C.F '' cdx25B_annulus ∩ B = A.F '' cdxSolV3B_outerRim ∧
      Disjoint (C.F '' cdx25B_openAnnulus) B ∧
      Disjoint (C.F '' cdx25B_annulus) Z ∧
      C.F '' cdx25B_annulus ⊆ (I.F '' cdx25B_annulus ∪ V) ∪ A.F '' cdx25B_annulus := by
  obtain ⟨C,hIn,hOut,hSub,hSubo⟩ := cdx25B2_join_annuli I A hV hSeam hDisj hRoom
  have hRim : A.F '' cdxSolV3B_outerRim ⊆ C.F '' cdx25B_annulus := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨q,rfl⟩ := cdx25B2_at_radius (3/2) (by norm_num) hz.1 hz.2
    exact ⟨_,cdx25B2_param_mem (by norm_num) le_rfl q,hOut q⟩
  refine ⟨C,hIn,hOut,?_,((hI_B.union_left hV_B).union_left hA_open).mono_left hSubo,
    ((hI_Z.union_left hV_Z).union_left hA_Z).mono_left hSub,hSub⟩
  apply subset_antisymm
  · rintro m ⟨hm,hB⟩
    rcases hSub hm with (hI|hV')|hA
    · exact (disjoint_left.mp hI_B hI hB).elim
    · exact (disjoint_left.mp hV_B hV' hB).elim
    · rw [← hA_B]
      exact ⟨hA,hB⟩
  · exact subset_inter hRim (by rw [← hA_B]; exact inter_subset_right)


end RelativeAnnulus

section ActualDonor

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- A receiver collar for any actual reserved donor which also avoids
an arbitrary additional closed obstacle (e.g. the already assembled
bodies). The outer rim and all donor/diameter guarantees survive. -/
theorem cdxSolV3B_actual_donor_relative_collar
    (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel)
    {Z : Set M} (hZ : IsClosed Z)
    (hZD : Disjoint (((D.torus p).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D) Z) :
    let T := D.torus p
    let F := T.torusMap ∘ torusNormalScale (1/2)
    let B := F '' modelPuncturedTorus4D
    let H := F ∘ torusChordMap
    B ⊆ cdxUltra25B_angularReserveUnion Qv ∧
    ∃ A : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        H (euc2ProdToEuc4 ((1/4:ℝ) • q.1.1.1,q.1.2.1))) ∧
      A.F '' cdx25B_annulus ∩ B = H '' cdxUltra25_literalDonorRimDom ∧
      Disjoint (A.F '' cdx25B_openAnnulus) B ∧
      (∀ k, Disjoint (B ∪ A.F '' cdx25B_annulus) (S1.T k).stage.toThickened.thickening) ∧
      Disjoint (B ∪ A.F '' cdx25B_annulus) (v0AllCapBdy Qv ∪ Z) ∧
      HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill))
        (B ∪ A.F '' cdx25B_annulus) ∧
      B ∪ A.F '' cdx25B_annulus ⊆ T.torusMap '' swarmFullThickTorus4D := by
  intro T F B H
  obtain ⟨hRes,c,A,hc,hc',hIn,hOut,hInter,hOpen,hStage,hWall,hSmall,hFull⟩ :=
    cdxAstraV3B_donor_receiving_annulus D p
  have hRim : A.F '' cdxSolV3B_outerRim = H '' cdxUltra25_literalDonorRimDom := by
    ext m
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨q,rfl⟩ := cdx25B2_at_radius (3/2) (by norm_num) hz.1 hz.2
      rw [hOut q]
      refine ⟨_,⟨?_,?_⟩,rfl⟩
      · simp [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
          mem_sphere_zero_iff_norm.mp q.2]
      · simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp q.1.2.2
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨q,rfl⟩ := cdx25B2_at_radius (1/4) (by norm_num) hz.1 hz.2
      refine ⟨_,⟨?_,?_⟩,hOut q⟩
      · simp [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
          mem_sphere_zero_iff_norm.mp q.2]
      · simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp q.1.2.2
  have hRimSub : A.F '' cdxSolV3B_outerRim ⊆ B := by
    rw [hRim,← hInter]
    exact inter_subset_right
  obtain ⟨a,A',ha,ha',hIn',hOut',hSub,hSubo,hRim',hZ'⟩ :=
    cdxSolV3B_restrict_receiving_annulus A hZ (hZD.mono_left hRimSub)
  have hOuterSub : cdxSolV3B_outerRim ⊆ cdx25B_annulus := fun z hz =>
    ⟨by rw [hz.1]; norm_num,hz.1.le,hz.2⟩
  have hInt' : A'.F '' cdx25B_annulus ∩ B = H '' cdxUltra25_literalDonorRimDom := by
    apply subset_antisymm
    · rw [← hInter]
      exact inter_subset_inter_left _ hSub
    · rw [← hRim,← hRim']
      exact subset_inter (image_mono hOuterSub) (by rw [hRim']; exact hRimSub)
  have hUnion := union_subset_union_right B hSub
  exact ⟨hRes,A',fun q => (hOut' q).trans (hOut q),hInt',hOpen.mono_left hSubo,
    fun k => (hStage k).mono_left hUnion,
    (hWall.mono_left hUnion).union_right (hZD.union_left hZ'),
    hSmall.mono hUnion,hUnion.trans hFull⟩

/-- The whole receiving room, including the thinned donor, for each
actual selected puncture. -/
def cdxSolV3B_receiverRoom (D : CdxAstraV3BDonorFamily Sel)
    (A : S2BPuncIdx Sel → Cdx25B2RegularAnnulus M) (p : S2BPuncIdx Sel) : Set M :=
  ((D.torus p).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D ∪
    (A p).F '' cdx25B_annulus

/-- Every chosen two-bank family can be simultaneously fitted with
relative receiving collars without causing inter-bank or intra-bank
intersections, and with local finiteness inherited from the full tori.
The obstacle can be any closed set outside the angular reserve. -/
theorem cdxSolV3B_two_banks_with_relative_receivers
    (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Y Z : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Y ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    (hZ : IsClosed Z) (hResZ : Disjoint (cdxUltra25B_angularReserveUnion Qv) Z)
    (cut : Qv.Q.S.κ → ℝ) (hcut : ∀ k, 0 < cut k) :
    ∃ (D E : CdxAstraV3BDonorFamily Sel)
      (A C : S2BPuncIdx Sel → Cdx25B2RegularAnnulus M),
      (∀ p, D.num.offset p ≤ cut (cdxAstra25_partnerBase Sel p)) ∧
      (∀ p, E.num.offset p ≤ cut (cdxAstra25_partnerBase Sel p)) ∧
      (∀ p q, Disjoint (cdxSolV3B_receiverRoom D A p) (cdxSolV3B_receiverRoom E C q)) ∧
      Pairwise (Disjoint on cdxSolV3B_receiverRoom D A) ∧
      Pairwise (Disjoint on cdxSolV3B_receiverRoom E C) ∧
      LocallyFinite (cdxSolV3B_receiverRoom D A) ∧
      LocallyFinite (cdxSolV3B_receiverRoom E C) ∧
      (∀ (p : S2BPuncIdx Sel) k,
        Disjoint (cdxSolV3B_receiverRoom D A p) (S1.T k).stage.toThickened.thickening ∧
        Disjoint (cdxSolV3B_receiverRoom E C p) (S1.T k).stage.toThickened.thickening) ∧
      (∀ p,
        Disjoint (cdxSolV3B_receiverRoom D A p) (v0AllCapBdy Qv ∪ Z) ∧
        Disjoint (cdxSolV3B_receiverRoom E C p) (v0AllCapBdy Qv ∪ Z) ∧
        HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill))
          (cdxSolV3B_receiverRoom D A p) ∧
        HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill))
          (cdxSolV3B_receiverRoom E C p)) := by
  classical
  obtain ⟨D,E,hD,hE,hDE⟩ := cdxAstraV3B_two_donor_families Sel hFull hClear cut hcut
  have hBuild (R : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) :
      ∃ A : Cdx25B2RegularAnnulus M,
        let B := ((R.torus p).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D
        (∀ k, Disjoint (B ∪ A.F '' cdx25B_annulus) (S1.T k).stage.toThickened.thickening) ∧
        Disjoint (B ∪ A.F '' cdx25B_annulus) (v0AllCapBdy Qv ∪ Z) ∧
        HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill))
          (B ∪ A.F '' cdx25B_annulus) ∧
        B ∪ A.F '' cdx25B_annulus ⊆ (R.torus p).torusMap '' swarmFullThickTorus4D := by
    have hRes := (cdxAstraV3B_donor_receiving_annulus R p).1
    obtain ⟨_,A,_,_,_,hs,hw,hd,hsub⟩ :=
      cdxSolV3B_actual_donor_relative_collar R p hZ (hResZ.mono_left hRes)
    exact ⟨A,hs,hw,hd,hsub⟩
  choose A hAs hAw hAd hAin using hBuild D
  choose C hCs hCw hCd hCin using hBuild E
  exact ⟨D,E,A,C,hD,hE,
    fun p q => (hDE p q).mono (hAin p) (hCin q),
    fun p q hpq => (D.properties.1 hpq).mono (hAin p) (hAin q),
    fun p q hpq => (E.properties.1 hpq).mono (hCin p) (hCin q),
    D.properties.2.1.subset hAin,E.properties.2.1.subset hCin,
    fun p k => ⟨hAs p k,hCs p k⟩,
    fun p => ⟨hAw p,hCw p,hAd p,hCd p⟩⟩

end ActualDonor

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxSolV3B_outerRim_buffer
#print axioms Poincare4DModern.Core.cdxSolV3B_restrict_receiving_annulus
#print axioms Poincare4DModern.Core.cdxSolV3B_actual_donor_relative_collar

#print axioms Poincare4DModern.Core.cdxSolV3B_two_banks_with_relative_receivers

#print axioms Poincare4DModern.Core.cdxSolV3B_join_incoming_to_receiver
