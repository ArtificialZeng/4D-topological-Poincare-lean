import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_TransferReservedRim4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_TransferActualUpstreamDonor4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A regular, fully framed receiving annulus on the actual retained
transverse donor. In contrast to the deleted pole (which meets the
Stage-1 interior), both boundary frames and all intervening points
are legal exterior points. The outer boundary is exactly the
literal donor rim; its inner frame is ready for a relative tube.
No construction of the incoming tube is asserted. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {l : Qv.Q.S.κ} {sgn : Bool} {α w : ℝ}
  {ha : |α| ≤ 1/16} {hw : 0 < w} {hw' : w ≤ 1/32}

private lemma donorLevel_full67 (d : ℝ) : cdxUltra25_donorLevel d ⊆ swarmFullThickTorus4D := by
  rintro _ ⟨⟨p,v⟩,_,rfl⟩
  exact ⟨p.1.1,p.2.1,v.1,mem_sphere_zero_iff_norm.mp p.1.2,
    mem_sphere_zero_iff_norm.mp p.2.2,mem_closedBall_zero_iff.mp v.2,rfl⟩

private lemma halfScale_full67 {z : Euc4} (hz : z ∈ swarmFullThickTorus4D) :
    torusNormalScale (1/2) z ∈ swarmFullThickTorus4D := by
  obtain ⟨θ,φ,v,hθ,hφ,hv,rfl⟩ := hz
  rw [torusNormalScale_torusThickMap hθ hφ hv]
  refine ⟨θ,φ,(1/2:ℝ) • v,hθ,hφ,?_,rfl⟩
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  linarith

theorem cdxUltra25_actual_donor_regular_annulus
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α w ha hw hw')
    (hStage : ∀ k, Disjoint ((T.torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D)
      (S1.T k).stage.toThickened.thickening)
    (hWall : Disjoint ((T.torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D)
      (v0AllCapBdy Qv)) :
    let F := T.torusMap ∘ torusNormalScale (1/2)
    let B := F '' modelPuncturedTorus4D
    let H := F ∘ torusChordMap
    ∃ (c : ℝ) (A : Cdx25B2RegularAnnulus M),
      0 < c ∧ c < 1/4 ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
        H (euc2ProdToEuc4 (c • q.1.1.1,q.1.2.1))) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        H (euc2ProdToEuc4 ((1/4:ℝ) • q.1.1.1,q.1.2.1))) ∧
      A.F '' cdx25B_annulus ∩ B = H '' cdxUltra25_literalDonorRimDom ∧
      Disjoint (A.F '' cdx25B_openAnnulus) B ∧
      (∀ k, Disjoint (B ∪ A.F '' cdx25B_annulus) (S1.T k).stage.toThickened.thickening) ∧
      Disjoint (B ∪ A.F '' cdx25B_annulus) (v0AllCapBdy Qv) ∧
      HasControlDiameter r (stage4PieceRadius_A3 η) (B ∪ A.F '' cdx25B_annulus) ∧
      B ∪ A.F '' cdx25B_annulus ⊆ T.torusMap '' swarmFullThickTorus4D := by
  intro F B H
  obtain ⟨d,hd,hd',hHI,hRim,hD,hW,hSmall⟩ :=
    cdxUltra25_transfer_reserved_actual_rim T hStage hWall
  let c : ℝ := 3/16 + d
  have hc : 0 < c := by dsimp [c]; linarith
  have hc' : c < 1/4 := by dsimp [c]; linarith
  have hdc : d ≤ c^2 := by
    have h := mul_nonneg (show 0 ≤ 1/16-d by linarith) (show 0 ≤ 9/16-d by linarith)
    dsimp [c]
    nlinarith
  let L : ℝ := 2 * (1/4-c) / c
  have hL : 0 < L := div_pos (by linarith) hc
  have hcL : c * L = 2*(1/4-c) := by
    dsimp [L]
    field_simp
  let J := cdx25B2_radAffine c L
  let D := cdx25B2_radAffineDom L
  have hDopen := cdx25B2_radAffineDom_open L
  obtain ⟨hJcd,hJbij,hJinj⟩ := cdx25B2_radAffine_regular hc hL
  have hJdata (z : Euc4) (hz : z ∈ cdx25B_annulus) :
      z ∈ D ∧ J z ∈ cdxUltra25_literalDonorCollarDom d ∧
        ‖(euc4ToEuc2Prod (J z)).1‖ =
          c + 2*(1/4-c)*(‖(euc4ToEuc2Prod z).1‖-1) := by
    have hzD : z ∈ D := by
      refine ⟨lt_of_lt_of_le zero_lt_one hz.1,?_⟩
      have h := mul_nonpos_of_nonneg_of_nonpos hL.le (sub_nonpos.mpr hz.1)
      linarith
    have hn := cdx25B2_radAffine_norm hc hzD
    change ‖(euc4ToEuc2Prod (J z)).1‖ = _ at hn
    have hn' : ‖(euc4ToEuc2Prod (J z)).1‖ =
        c + 2*(1/4-c)*(‖(euc4ToEuc2Prod z).1‖-1) := by
      rw [hn]
      calc
        c * (1 - L * (1 - ‖(euc4ToEuc2Prod z).1‖)) =
          c + (c*L)*(‖(euc4ToEuc2Prod z).1‖-1) := by ring
        _ = _ := by rw [hcL]
    have hge : c ≤ ‖(euc4ToEuc2Prod (J z)).1‖ := by
      rw [hn']
      linarith [mul_nonneg (show 0 ≤ 2*(1/4-c) by linarith) (sub_nonneg.mpr hz.1)]
    have hle : ‖(euc4ToEuc2Prod (J z)).1‖ ≤ 1/4 := by
      rw [hn']
      have hh := mul_nonneg (show 0 ≤ 2*(1/4-c) by linarith)
        (show 0 ≤ 3/2-‖(euc4ToEuc2Prod z).1‖ by linarith [hz.2.1])
      nlinarith
    exact ⟨hzD,⟨hdc.trans (by nlinarith [norm_nonneg (euc4ToEuc2Prod (J z)).1]),
      hle,by rw [cdx25B2_radAffine_snd]; exact hz.2.2⟩,hn'⟩
  let U₀ := torusThickOpenDom ∩ torusNormalScale (1/2) ⁻¹' T.torusOpenDom
  obtain ⟨hU₀,hFcd,hFbij⟩ := cdx25B2_precomp_regular isOpen_torusThickOpenDom T.htor_open
    T.htor_cd T.htor_bij (contDiffOn_torusNormalScale (1/2))
    (fun _ hz => torusNormalScale_bijective_fderiv (by norm_num : (0:ℝ)<1/2) (by norm_num) hz)
  let U₁ := chordDomA3 ∩ torusChordMap ⁻¹' U₀
  obtain ⟨hU₁,hHcd,hHbij⟩ := cdx25B2_precomp_regular isOpen_chordDomA3 hU₀
    hFcd hFbij chordMap_smooth_A3 chordMap_bijective_fderiv_A3
  have hCollarU (z : Euc4) (hz : z ∈ cdxUltra25_literalDonorCollarDom d) : z ∈ U₁ := by
    have hp := (cdxUltra25_chordMap_mem_donorLevel d z (hz.2.1.trans (by norm_num)) hz.2.2).2 hz.1
    have hfull := donorLevel_full67 d hp
    exact ⟨⟨hz.2.1.trans_lt (by norm_num),hz.2.2.trans_lt (by norm_num)⟩,
      ⟨(swarmFullThickTorus4D_subset_openDom hfull).1,T.htor_dom_full (halfScale_full67 hfull)⟩⟩
  obtain ⟨hU,hAcd,hAbij⟩ := cdx25B2_precomp_regular hDopen hU₁ hHcd hHbij hJcd hJbij
  let U := D ∩ J ⁻¹' U₁
  let A : Cdx25B2RegularAnnulus M := ⟨U,H ∘ J,hU,
    fun z hz => ⟨(hJdata z hz).1,hCollarU _ (hJdata z hz).2.1⟩,hAcd,hAbij,
    fun z hz y hy he => hJinj (hJdata z hz).1 (hJdata y hy).1
      (hHI (hJdata z hz).2.1 (hJdata y hy).2.1 he)⟩
  have hAIn (q : attachingRegion) : A.F (handleToEuc4 q.1) =
      H (euc2ProdToEuc4 (c • q.1.1.1,q.1.2.1)) := by
    change H (J (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))) = _
    rw [show J = cdx25B2_radAffine c L from rfl,← one_smul ℝ q.1.1.1,
      cdx25B2_radAffine_boundary c L zero_lt_one]
    simp
  have hAOut (q : attachingRegion) :
      A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        H (euc2ProdToEuc4 ((1/4:ℝ) • q.1.1.1,q.1.2.1)) := by
    change H (J _) = _
    rw [show J = cdx25B2_radAffine c L from rfl,cdx25B2_radAffine_boundary c L (by norm_num : (0:ℝ)<3/2)]
    have he : c*(1-L*(1-3/2)) = 1/4 := by nlinarith [hcL]
    rw [he]
  have hASub : A.F '' cdx25B_annulus ⊆ H '' cdxUltra25_literalDonorCollarDom d := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨J z,(hJdata z hz).2.1,rfl⟩
  have hRimSub : H '' cdxUltra25_literalDonorRimDom ⊆ A.F '' cdx25B_annulus := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨q,rfl⟩ := cdx25B2_at_radius (1/4) (by norm_num) hz.1 hz.2
    exact ⟨_,cdx25B2_param_mem (by norm_num) le_rfl q,hAOut q⟩
  have hInter : A.F '' cdx25B_annulus ∩ B = H '' cdxUltra25_literalDonorRimDom := by
    apply le_antisymm
    · rw [← hRim]
      exact inter_subset_inter_left _ hASub
    · exact subset_inter hRimSub (by rw [← hRim]; exact inter_subset_right)
  have hOpen : Disjoint (A.F '' cdx25B_openAnnulus) B := by
    rw [Set.disjoint_left]
    rintro y ⟨z,hz,rfl⟩ hB
    have hzA : z ∈ cdx25B_annulus := ⟨hz.1,hz.2.1.le,hz.2.2⟩
    have hmem : A.F z ∈ H '' cdxUltra25_literalDonorRimDom := by
      rw [← hInter]; exact ⟨⟨z,hzA,rfl⟩,hB⟩
    obtain ⟨v,hv,he⟩ := hmem
    have hvC : v ∈ cdxUltra25_literalDonorCollarDom d :=
      ⟨by rw [hv.1]; norm_num; linarith,hv.1.le,hv.2⟩
    have hvJ : v = J z := hHI hvC (hJdata z hzA).2.1 he
    have hnorm := hv.1
    rw [hvJ,(hJdata z hzA).2.2] at hnorm
    have hlt := mul_pos (show 0 < 2*(1/4-c) by linarith)
      (show 0 < 3/2-‖(euc4ToEuc2Prod z).1‖ by linarith [hz.2.1])
    nlinarith
  have hUnion := union_subset_union_right B hASub
  have hTsub : B ∪ A.F '' cdx25B_annulus ⊆ T.torusMap '' swarmFullThickTorus4D := by
    apply union_subset
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨_,halfScale_full67 (modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz),rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      have hj := (hJdata z hz).2.1
      have hp := (cdxUltra25_chordMap_mem_donorLevel d (J z)
        (hj.2.1.trans (by norm_num)) hj.2.2).mpr hj.1
      exact ⟨_,halfScale_full67 (donorLevel_full67 d hp),rfl⟩
  exact ⟨c,A,hc,hc',hAIn,hAOut,hInter,hOpen,
    fun k => (hD k).mono_left hUnion,hW.mono_left hUnion,hSmall.mono hUnion,hTsub⟩

#print axioms cdxUltra25_actual_donor_regular_annulus

end Poincare4DModern.Core
