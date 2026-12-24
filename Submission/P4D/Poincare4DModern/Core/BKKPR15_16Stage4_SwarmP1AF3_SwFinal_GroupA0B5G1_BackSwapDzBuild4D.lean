/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B5G1B_CollarAndSwapHelper4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Group A0B5G1: Back-Arc Swap `D_cap → D_z → D_sw` Construction & Gate-Carrier Transfer -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section BackSwapDzBuild

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
  {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

/-- Constructs `D_z` (clearing `Z_back_col x` + `Z_out_env ∪ Z_obs x ∪ ⋃ x₂ ≠ x, K_ck x₂`) and pushes
it by `Φ_back_x x` to `D_sw`, returning `SwFinalA0B5G1BackSwapPack`. -/
theorem swFinalGroupA0B5G1_build_Dsw
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_out_env : Set M} (hZout_cl : IsClosed Z_out_env)
    (hZout_allCores : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint Z_out_env (Set.range (G.C y).disc.core))
    (hZout_parBdry : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint Z_out_env (Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map))
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {a k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ}
    {t_p lam c_tot : S2BPuncIdx Sel → ℝ}
    {W_cross : S2BPuncIdx Sel → Set M} {Φ_sub Φ_ch : S2BPuncIdx Sel → Euc4 → M} {Z_flank : Set M}
    {D_1 D_cap : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {τ_u σ_n : S2BPuncIdx Sel → Bool} {scale_1 : S2BPuncIdx Sel → ℝ}
    (B1 : SwFinalA0B5Stage1Bundle (sep := sep) (R := R) (CA_ext := CA_ext) (CB_ext := CB_ext)
      Z_out_env R_src a k_exp t_p lam c_tot W_cross Φ_sub Φ_ch Z_flank D_1 τ_u σ_n scale_1)
    (hCollar : SwFinalGroupA3CollarFields Sel R_src (swFinalGroupA3_germCenter Sel k_exp)
      (swFinalGroupA3_germRadius Sel k_exp) (swFinalGroupA3_eps Sel))
    (hD_inj : ∀ x, Set.InjOn (D_cap x).disc.extMap
      (handleToEuc4 '' {p_h : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x),
        swFinalGroupA3_germRadius Sel k_exp x j ≤ ‖(p_h.1 : Euc 2) - swFinalGroupA3_germCenter Sel k_exp x j‖}))
    (hD_col_fib : ∀ x (p_h : StandardHandle), G.r_col x.1 ≤ ‖p_h.1.1‖ →
      ∃ v' : ClosedD2, (D_cap x).disc.framing p_h = (G.C x.1).disc.framing (p_h.1, v'))
    (hD_core_out : ∀ x (u' : ClosedD2), (∀ i, k_exp x i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) →
      (D_cap x).disc.core u' = (D_1 x).disc.core u')
    (hPkeep : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (p_h : StandardHandle),
      p_h.1.1 ∈ Metric.closedBall (swFinalGroupA3_germCenter Sel k_exp x j)
        ((1 + swFinalGroupA3_eps Sel x j) * swFinalGroupA3_germRadius Sel k_exp x j) →
      swFinalGroupA3_germRadius Sel k_exp x j ≤ ‖p_h.1.1 - swFinalGroupA3_germCenter Sel k_exp x j‖ →
      let sl := swFinalGroupF_slot Sel x j
      ∃ w ∈ swFinalGroupA4Usub, (D_cap x).disc.framing p_h = Φ_sub sl.2 w ∧
        3 / 8 < |w 1| ∧ |w 1| < 5 / 8 ∧ (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖)
    (hCore_in_ch : ∀ x (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
      (∀ j, swFinalGroupA3_germRadius Sel k_exp x j ≤ ‖u'.1 - swFinalGroupA3_germCenter Sel k_exp x j‖) →
      ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ < k_exp x i * (3 / 80 : ℝ) →
      let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      ∃ w ∈ swFinalGroupA4Usub, (D_cap x).disc.core u' = Φ_ch p w ∧ (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ ∧
        Φ_ch p w ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core) :
    ∃ (Φ_back : S2BPuncIdx Sel → SmoothDiffeo4D M) (S_back : S2BPuncIdx Sel → Set M)
      (Z_flank_tight : Set M) (D_z D_sw : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)),
      SwFinalA0B5G1BackSwapPack (sep := sep) (R := R) (CA_ext := CA_ext) (CB_ext := CB_ext)
        Z_out_env Z_flank k_exp Φ_sub Φ_ch τ_u D_cap Φ_back S_back Z_flank_tight D_z D_sw := by
  classical
  let u := swFinalGroupA3_germCenter Sel k_exp
  let δ := swFinalGroupA3_germRadius Sel k_exp
  let ε_p := swFinalGroupA3_eps Sel
  let pOf (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) : S2BPuncIdx Sel :=
    ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
  have hpOf_inj (x : SwFinalGroupFPosIdx Sel) : Function.Injective (pOf x) := fun i j h =>
    (swFinalGroupF_puncEquiv Sel x).injective (by simpa [pOf] using h)
  have hown_eq (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) :
      swFinalGroupF_owner Sel (true, pOf x i) = x := Subtype.ext rfl
  have hΦch_pw : Pairwise (Disjoint on fun p : S2BPuncIdx Sel => Φ_ch p '' swFinalGroupA4Usub) := by
    intro p q hpq; change Disjoint (Φ_ch p '' swFinalGroupA4Usub) (Φ_ch q '' swFinalGroupA4Usub)
    rw [B1.hΦch_img p, B1.hΦch_img q]; exact B1.hpw hpq
  let K_ck := swA0B5G0Kck D_cap k_exp
  let Z_core : Set M := (⋃ x, K_ck x) ∪ stage3WhitneyObstacle P Qv.Q.S.F'
  obtain ⟨hKck_cl, hKck_in_Ubase, hKck_lf, hKck_classify, hKck_pw, hKck_disj_otherCoreBdry, hZcore_cl, hZcore_S1⟩ :=
    swA0B5G0_kck_zcore_props B1 hD_core_out hPkeep hCore_in_ch
  obtain ⟨Φ_back, S_back, Z_flank_tight, hZft_sub, hZft_cl, hZft_in, hS_cpt, hS_pw, hS_lf,
    hPhi_out, hPhi_maps, hPhi_false, hS_Ubase, hS_v6, hS_S1, hS_core, hS_dichot, hPhi_O17w, hPhi_swap⟩ :=
    swA0C7C_backSwap_diffeo_family hFull h04A hZout_cl B1 hZcore_cl hZcore_S1
  have hS_cleanK (p : S2BPuncIdx Sel) : Disjoint (S_back p) (stage3WhitneyObstacle P Qv.Q.S.F') := by
    rw [Set.disjoint_left]; intro y hyS hyW
    rcases hS_dichot p y hyS with ⟨hnotZ, _⟩ | ⟨w, hwU, rfl, _⟩
    · exact hnotZ (Or.inr hyW)
    · exact Set.disjoint_left.mp (B1.hΦch_cleanK p) (B1.hΦch_img p ▸ ⟨w, hwU, rfl⟩) hyW
  have hS_disj_otherKck (p : S2BPuncIdx Sel) (x₂ : SwFinalGroupFPosIdx Sel) (hne : x₂.1 ≠ p.1) :
      Disjoint (S_back p) (K_ck x₂) := by
    rw [Set.disjoint_left]; intro y hyS hy2
    rcases hS_dichot p y hyS with ⟨hnotZ, _⟩ | ⟨w, hwU, hyEq, _⟩
    · exact hnotZ (Or.inl (Set.mem_iUnion.mpr ⟨x₂, hy2⟩))
    · have hy_ch : y ∈ Φ_ch p '' swFinalGroupA4Usub := by rw [B1.hΦch_img p]; exact ⟨w, hwU, hyEq.symm⟩
      rcases hKck_classify x₂ y hy2 with ⟨i₂, w₂, hw₂, hy₂, _⟩ | hfar
      · exact Set.disjoint_left.mp (hΦch_pw fun h => hne (congrArg Sigma.fst h)) ⟨w₂, hw₂, hy₂.symm⟩ hy_ch
      · let x₁ : SwFinalGroupFPosIdx Sel := swFinalGroupF_owner Sel (true, p)
        let i₁ : Fin (swFinalGroupF_n Sel x₁) := (swFinalGroupF_puncEquiv Sel x₁).symm p.2
        have hpEq : ⟨x₁.1, swFinalGroupF_puncEquiv Sel x₁ i₁⟩ = p := Sigma.ext rfl (heq_of_eq ((swFinalGroupF_puncEquiv Sel x₁).apply_symm_apply p.2))
        have hy_ch' : y ∈ Φ_ch ⟨x₁.1, swFinalGroupF_puncEquiv Sel x₁ i₁⟩ '' swFinalGroupA4Usub := by rwa [hpEq]
        exact Set.disjoint_left.mp (B1.hD1_out_disj_otherDock x₂ x₁ (fun h => hne (congrArg Subtype.val h)) i₁) hfar hy_ch'
  have hDzEx := fun x => swA0B5G1B_collar_shrink_with_backCol hZout_cl hZout_allCores hZout_parBdry B1
    hCollar hD_inj hD_col_fib hD_core_out hCore_in_ch hKck_cl hKck_in_Ubase hKck_lf hKck_pw
    hKck_disj_otherCoreBdry hS_cpt hS_lf hS_S1 hS_core x
  choose D_z hDz_core hDz_keep hDz_rim hDz_inj hDz_col_fib hDz_col_Ubase hDz_col_notK hDz_col_notS using hDzEx
  let Φ_back_x (x : SwFinalGroupFPosIdx Sel) : SmoothDiffeo4D M :=
    swA0B5G_composeFin (swFinalGroupF_n Sel x) (fun i => Φ_back (pOf x i))
  have hS_pw_x (x : SwFinalGroupFPosIdx Sel) : Pairwise (Disjoint on fun i : Fin (swFinalGroupF_n Sel x) => S_back (pOf x i)) :=
    fun i j hij => hS_pw (fun h => hij (hpOf_inj x h))
  have hBx_id (x : SwFinalGroupFPosIdx Sel) {y : M} (hy : ∀ i, y ∉ S_back (pOf x i)) : Φ_back_x x y = y :=
    swA0B5G_composeFin_eq_id (S := fun i => S_back (pOf x i)) (fun i z hz => hPhi_out (pOf x i) z hz) hy
  have hBx_one (x : SwFinalGroupFPosIdx Sel) {i : Fin (swFinalGroupF_n Sel x)} {y : M} (hy : y ∈ S_back (pOf x i)) :
      Φ_back_x x y = Φ_back (pOf x i) y :=
    swA0B5G_composeFin_eq_single (hS_pw_x x) (fun k z hz => hPhi_out (pOf x k) z hz) (fun k => hPhi_maps (pOf x k)) hy
  have hDswEx : ∃ D_sw : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1),
      (∀ x (p_h : StandardHandle), (D_sw x).disc.framing p_h = Φ_back_x x ((D_z x).disc.framing p_h)) ∧
      (∀ x (u' : ClosedD2), (D_sw x).disc.core u' = Φ_back_x x ((D_z x).disc.core u')) ∧
      (∀ x (z : Euc4), (D_sw x).disc.extMap z = Φ_back_x x ((D_z x).disc.extMap z)) :=
    ⟨fun x => swA0B5G_pushSmoothCap (Φ_back_x x) (D_z x)
      (by
        rw [Set.disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hW
        by_cases hs : ∃ i, y ∈ S_back (pOf x i)
        · obtain ⟨i, hi⟩ := hs; rw [hBx_one x hi] at hW
          exact Set.disjoint_left.mp (hS_cleanK (pOf x i)) (hPhi_maps (pOf x i) hi) hW
        · push Not at hs; rw [hBx_id x hs] at hW; exact Set.disjoint_left.mp (D_z x).disc.disjoint_K hy hW)
      (fun q => hBx_id x fun i hS => Set.disjoint_left.mp (hS_S1 (pOf x i) x.1.1) hS
        (swA0B5G0_parBdry_sub_thickening (oc := oc) (sep := sep) x.1 ⟨q, rfl⟩)),
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨D_sw, hDsw_fr, hDsw_core, hDsw_ext⟩ := hDswEx
  have hGate_dz (x : SwFinalGroupFPosIdx Sel) :
      swFinalInstA01_baseGateCarrier Sel D_z u δ ε_p x =
        K_ck x ∪ ((D_z x).disc.framing '' {p_h : StandardHandle | G.r_col x.1 ≤ ‖p_h.1.1‖}) := by
    ext y; simp only [swFinalInstA01_baseGateCarrier, K_ck, swA0B5G0Kck, mem_union, mem_image, mem_iUnion]
    constructor
    · rintro ((⟨u', hu', rfl⟩ | ⟨j, p_h, hp, rfl⟩) | ⟨p_h, hrc, rfl⟩)
      · exact Or.inl (Or.inl ⟨u', hu', (hDz_core x u').symm⟩)
      · exact Or.inl (Or.inr ⟨j, p_h, hp, (hDz_keep x p_h ⟨j, hp.1⟩).symm⟩)
      · exact Or.inr ⟨p_h, hrc, rfl⟩
    · rintro ((⟨u', hu', rfl⟩ | ⟨j, p_h, hp, rfl⟩) | ⟨p_h, hrc, rfl⟩)
      · exact Or.inl (Or.inl ⟨u', hu', hDz_core x u'⟩)
      · exact Or.inl (Or.inr ⟨j, p_h, hp, hDz_keep x p_h ⟨j, hp.1⟩⟩)
      · exact Or.inr ⟨p_h, hrc, rfl⟩
  have hGate_dsw (x : SwFinalGroupFPosIdx Sel) :
      swFinalInstA01_baseGateCarrier Sel D_sw u δ ε_p x =
        Φ_back_x x '' swFinalInstA01_baseGateCarrier Sel D_z u δ ε_p x := by
    ext y; simp only [swFinalInstA01_baseGateCarrier, mem_union, mem_image, mem_iUnion]
    constructor
    · rintro ((⟨u', hu', rfl⟩ | ⟨j, p_h, hp, rfl⟩) | ⟨p_h, hrc, rfl⟩)
      · exact ⟨(D_z x).disc.core u', Or.inl (Or.inl ⟨u', hu', rfl⟩), (hDsw_core x u').symm⟩
      · exact ⟨(D_z x).disc.framing p_h, Or.inl (Or.inr ⟨j, p_h, hp, rfl⟩), (hDsw_fr x p_h).symm⟩
      · exact ⟨(D_z x).disc.framing p_h, Or.inr ⟨p_h, hrc, rfl⟩, (hDsw_fr x p_h).symm⟩
    · rintro ⟨_, ((⟨u', hu', rfl⟩ | ⟨j, p_h, hp, rfl⟩) | ⟨p_h, hrc, rfl⟩), rfl⟩
      · exact Or.inl (Or.inl ⟨u', hu', hDsw_core x u'⟩)
      · exact Or.inl (Or.inr ⟨j, p_h, hp, hDsw_fr x p_h⟩)
      · exact Or.inr ⟨p_h, hrc, hDsw_fr x p_h⟩
  have hDz_in_Ubase (x : SwFinalGroupFPosIdx Sel) :
      swFinalInstA01_baseGateCarrier Sel D_z u δ ε_p x ⊆ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env x := by
    rw [hGate_dz x]; rintro y (hK | ⟨p_h, hrc, rfl⟩)
    · exact hKck_in_Ubase x hK
    · exact hDz_col_Ubase x p_h hrc
  have hDz_pw : Pairwise (Disjoint on swFinalInstA01_baseGateCarrier Sel D_z u δ ε_p) := by
    intro x₁ x₂ hne; change Disjoint (swFinalInstA01_baseGateCarrier Sel D_z u δ ε_p x₁) (swFinalInstA01_baseGateCarrier Sel D_z u δ ε_p x₂)
    rw [hGate_dz x₁, hGate_dz x₂, Set.disjoint_left]; intro y hy₁ hy₂
    rcases hy₁ with h1 | ⟨p₁, hr₁, rfl⟩ <;> rcases hy₂ with h2 | ⟨p₂, hr₂, hEq⟩
    · exact Set.disjoint_left.mp (hKck_pw hne) h1 h2
    · exact hDz_col_notK x₂ p₂ hr₂ x₁ hne (hEq ▸ h1)
    · exact hDz_col_notK x₁ p₁ hr₁ x₂ hne.symm h2
    · obtain ⟨v₁, hv₁⟩ := hDz_col_fib x₁ p₁ hr₁; obtain ⟨v₂, hv₂⟩ := hDz_col_fib x₂ p₂ hr₂
      exact Set.disjoint_left.mp (B1.hCol_pw hne) ⟨(p₁.1, v₁), hr₁, hv₁.symm⟩ ⟨(p₂.1, v₂), hr₂, hv₂.symm.trans hEq⟩
  have hK_in_Ubase (x : SwFinalGroupFPosIdx Sel) :
      swFinalInstA01_baseGateCarrier Sel D_sw u δ ε_p x ⊆ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env x := by
    rw [hGate_dsw x]; rintro _ ⟨y, hy, rfl⟩
    by_cases hs : ∃ i, y ∈ S_back (pOf x i)
    · obtain ⟨i, hi⟩ := hs; rw [hBx_one x hi]; simpa only [hown_eq x i] using hS_Ubase (pOf x i) (hPhi_maps (pOf x i) hi)
    · push Not at hs; rw [hBx_id x hs]; exact hDz_in_Ubase x hy
  have hK_pw : Pairwise (Disjoint on swFinalInstA01_baseGateCarrier Sel D_sw u δ ε_p) := by
    intro x₁ x₂ hne
    change Disjoint (swFinalInstA01_baseGateCarrier Sel D_sw u δ ε_p x₁) (swFinalInstA01_baseGateCarrier Sel D_sw u δ ε_p x₂)
    rw [hGate_dsw x₁, hGate_dsw x₂, Set.disjoint_left]; rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
    by_cases hs₁ : ∃ i₁, y₁ ∈ S_back (pOf x₁ i₁) <;> by_cases hs₂ : ∃ i₂, y₂ ∈ S_back (pOf x₂ i₂)
    · obtain ⟨i₁, hi₁⟩ := hs₁; obtain ⟨i₂, hi₂⟩ := hs₂
      rw [hBx_one x₁ hi₁, hBx_one x₂ hi₂] at hEq
      exact Set.disjoint_left.mp (hS_pw (fun h => hne (Subtype.ext (congrArg Sigma.fst h))))
        (hPhi_maps (pOf x₁ i₁) hi₁) (hEq ▸ hPhi_maps (pOf x₂ i₂) hi₂)
    · obtain ⟨i₁, hi₁⟩ := hs₁; push Not at hs₂; rw [hBx_one x₁ hi₁, hBx_id x₂ hs₂] at hEq
      have hmS : y₂ ∈ S_back (pOf x₁ i₁) := hEq ▸ hPhi_maps (pOf x₁ i₁) hi₁
      rw [hGate_dz x₂] at hy₂; rcases hy₂ with hK2 | ⟨p₂, hr₂, rfl⟩
      · exact Set.disjoint_left.mp (hS_disj_otherKck (pOf x₁ i₁) x₂ (fun h => hne (Subtype.ext h.symm))) hmS hK2
      · exact hDz_col_notS x₂ p₂ hr₂ (pOf x₁ i₁) hmS
    · push Not at hs₁; obtain ⟨i₂, hi₂⟩ := hs₂; rw [hBx_id x₁ hs₁, hBx_one x₂ hi₂] at hEq
      have hmS : y₁ ∈ S_back (pOf x₂ i₂) := hEq.symm ▸ hPhi_maps (pOf x₂ i₂) hi₂
      rw [hGate_dz x₁] at hy₁; rcases hy₁ with hK1 | ⟨p₁, hr₁, rfl⟩
      · exact Set.disjoint_left.mp (hS_disj_otherKck (pOf x₂ i₂) x₁ (fun h => hne (Subtype.ext h))) hmS hK1
      · exact hDz_col_notS x₁ p₁ hr₁ (pOf x₂ i₂) hmS
    · push Not at hs₁ hs₂; rw [hBx_id x₁ hs₁, hBx_id x₂ hs₂] at hEq
      exact Set.disjoint_left.mp (hDz_pw hne) hy₁ (hEq ▸ hy₂)
  refine ⟨Φ_back, S_back, Z_flank_tight, D_z, D_sw,
    { hZft_sub := hZft_sub, hZft_cl := hZft_cl, hZft_in := hZft_in, hPhi_maps := hPhi_maps,
      hS_v6 := hS_v6, hS_S1 := hS_S1, hS_dichot := hS_dichot, hPhi_O17w := hPhi_O17w,
      hDz_core := hDz_core, hDz_keep := hDz_keep, hDz_rim := hDz_rim, hDz_col_fib := hDz_col_fib,
      hDz_col_notS := hDz_col_notS, hBx_id := hBx_id, hBx_one := hBx_one,
      hDsw_fr := hDsw_fr, hDsw_core := hDsw_core, hDsw_ext := hDsw_ext,
      hDsw_inj := fun x z₁ hz₁ z₂ hz₂ hEq => by
        rw [hDsw_ext x, hDsw_ext x] at hEq; exact hDz_inj x hz₁ hz₂ ((Φ_back_x x).injective hEq),
      hDsw_col_fib := fun x p_h hrc => by
        rw [hDsw_fr x p_h, hBx_id x fun i => hDz_col_notS x p_h hrc (pOf x i)]; exact hDz_col_fib x p_h hrc,
      hK_in_Ubase := hK_in_Ubase, hK_pw := hK_pw,
      hSwap_pt := fun x i b_pre s₁ t w₂ w₃ hs1 ht hlo hhi hZ =>
        swA0B5G1B_swap_pt B1.hinj B1.hpw hS_pw hPhi_out hPhi_maps hPhi_false
          (fun p y hyS hyZ => by
            rcases hS_dichot p y hyS with ⟨hnotZ, _⟩ | ⟨w, hwU, rfl, _⟩
            · exact False.elim (hnotZ hyZ)
            · exact ⟨w, hwU, rfl⟩)
          hPhi_swap x i b_pre s₁ t w₂ w₃ hs1 ht hlo hhi hZ }⟩

end BackSwapDzBuild

#print axioms Poincare4DModern.Core.swFinalGroupA0B5G1_build_Dsw

end Poincare4DModern.Core
