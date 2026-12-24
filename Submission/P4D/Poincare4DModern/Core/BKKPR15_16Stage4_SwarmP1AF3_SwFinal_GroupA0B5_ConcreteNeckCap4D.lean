/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B5G1_BackSwapDzBuild4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Group A0B5: Concrete Neck-Cap Post-Stage-1 (`τ_u` + Back-Arc Swap) → `SwFinalStep1BaseWallSpec` Closer -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ConcreteNeckCapMaster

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

/-- **Master Post-Stage-1 → `SwFinalStep1BaseWallSpec` Closer (`swFinalInstA_v3bBaseWall_of_stage1Bundle`)**:
Consumes `τ_u`-aware `SwFinalA0B5Stage1Bundle` + `hD1_away_disj_push` + `hD1_out_rampClear`, executes
`GroupA0B5F`, `GroupA0B5G1` (`GroupA0C7C` curved back-arc swap + `D_cap → D_z → D_sw`), and
`GroupA0B5C` (`D_sw → C'`), returning verbatim `SwFinalStep1BaseWallSpec` with
`σ_n' p := if τ_u p then !σ_n p else σ_n p` (`rfl`-aligned with `SwFinal_99B_Step1OfV3BBaseWall4D`). -/
theorem swFinalInstA_v3bBaseWall_of_stage1Bundle
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    {Z_out_env : Set M} (hZout_cl : IsClosed Z_out_env)
    (hZout_allCores : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint Z_out_env (Set.range (G.C y).disc.core))
    (hZout_parBdry : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint Z_out_env (Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map))
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {a k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ}
    {t_p lam c_tot : S2BPuncIdx Sel → ℝ}
    {W_cross : S2BPuncIdx Sel → Set M} {Φ_sub Φ_ch : S2BPuncIdx Sel → Euc4 → M} {Z_flank : Set M}
    {D_1 : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {τ_u σ_n : S2BPuncIdx Sel → Bool} {scale_1 : S2BPuncIdx Sel → ℝ}
    (B1 : SwFinalA0B5Stage1Bundle (sep := sep) (R := R) (CA_ext := CA_ext) (CB_ext := CB_ext)
      Z_out_env R_src a k_exp t_p lam c_tot W_cross Φ_sub Φ_ch Z_flank D_1 τ_u σ_n scale_1)
    (hD1_away_disj_push : ∀ (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
      let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      let c₁ : ℝ := swFinalGroupA4CenterZ1 Sel p
      (∀ j : Fin (swFinalGroupF_g Sel x),
        swFinalGroupA3_germRadius Sel k_exp x j ≤ ‖u'.1 - swFinalGroupA3_germCenter Sel k_exp x j‖) →
      k_exp x i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ →
      ∀ w ∈ swFinalGroupA4Usub, w 0 = 0 → |w 2| < 43 / 32 → (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ →
        ¬(w 1 = c₁ ∧ w 3 = 0 ∧ 1 ≤ w 2) → (w 2 < 19 / 16 ∨ ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ < 1 / 64) →
        (D_1 x).disc.core u' ≠ Φ_ch p w)
    (hD1_out_rampClear : ∀ (x : SwFinalGroupFPosIdx Sel) (u' : ClosedD2),
      (∀ i : Fin (swFinalGroupF_n Sel x), k_exp x i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) →
      ‖u'.1‖ ≤ G.r_col x.1 →
      ∀ (i : Fin (swFinalGroupF_n Sel x)) (w : Euc4), w ∈ swFinalGroupA4Usub →
        |w 0| ≤ 1 / 16 → 5 / 8 < |w 1| → |w 1| ≤ 21 / 32 →
        1 < ‖euc4SndCLM w‖ → ‖euc4SndCLM w‖ ≤ 17 / 16 →
        (D_1 x).disc.core u' ≠ Φ_sub ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ w) :
    ∃ (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
      (R_src' : SwFinalGroupFPosIdx Sel → ℝ) (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
      (δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
      (t_p' lam' c_tot' scale dv_fac : S2BPuncIdx Sel → ℝ) (σ_n' : S2BPuncIdx Sel → Bool)
      (W_cross' : S2BPuncIdx Sel → Set M) (Φ_sub' : S2BPuncIdx Sel → Euc4 → M),
      SwFinalStep1BaseWallSpec (sep := sep) (R := R) (CA_ext := CA_ext) (CB_ext := CB_ext)
        Z_out_env C R_src' u δ ε_p t_p' lam' c_tot' scale dv_fac σ_n' W_cross' Φ_sub' := by
  classical
  let u := swFinalGroupA3_germCenter Sel k_exp
  let δ := swFinalGroupA3_germRadius Sel k_exp
  let ε_p := swFinalGroupA3_eps Sel
  let pOf (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) : S2BPuncIdx Sel :=
    ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
  have hpOf_inj (x : SwFinalGroupFPosIdx Sel) : Function.Injective (pOf x) := fun i j h =>
    (swFinalGroupF_puncEquiv Sel x).injective (by simpa [pOf] using h)
  have hΦch_pw : Pairwise (Disjoint on fun p : S2BPuncIdx Sel => Φ_ch p '' swFinalGroupA4Usub) := by
    intro p q hpq; change Disjoint (Φ_ch p '' swFinalGroupA4Usub) (Φ_ch q '' swFinalGroupA4Usub)
    rw [B1.hΦch_img p, B1.hΦch_img q]; exact B1.hpw hpq
  obtain ⟨D_wall, D_cap, scale, hCollar, hscale_bd, hWall_ord, hD_inj, hD_col_fib, hD_core_out,
    hPkeep, hRim, hCore_in_ch, hPatch_gt, hCore_v6_Dcap, hBuildSpec_Dcap⟩ :=
    swFinalGroupA0B5F_stage2_corePush_and_helpers h04A hCorner_pw hKind B1 hD1_away_disj_push
  obtain ⟨Φ_back, S_back, Z_flank_tight, D_z, D_sw, Psw⟩ :=
    swFinalGroupA0B5G1_build_Dsw hFull h04A hZout_cl hZout_allCores hZout_parBdry B1 hCollar hD_inj hD_col_fib hD_core_out
      (fun x j p_h hp hge => by
        obtain ⟨w, hwU, hwE, _, _, h38, h58, hw17, _, _⟩ := hPkeep x j p_h hp hge
        exact ⟨w, hwU, hwE, h38, h58, hw17⟩)
      (fun x i u' hE hi => by
        obtain ⟨w, hwU, hwE, _, hw17, _, hnotC⟩ := hCore_in_ch x i u' hE hi
        exact ⟨w, hwU, hwE, hw17, hnotC⟩)
  -- Step 1: Closed `Z_strip_cl` (`Z_flank_tight ∩ (⋃ p, Φ_ch p '' swA0B5G1O17w)ᶜ`) and `S_strip ⊆ Z_strip_cl`.
  have hU_open : IsOpen swFinalGroupA4Usub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hO17w_open : IsOpen swA0B5G1O17w := hU_open.inter ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).union
    ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs).inter
      (isOpen_lt continuous_const euc4SndCLM.continuous.norm)))
  let Z_strip_cl : Set M := Z_flank_tight ∩ (⋃ p, Φ_ch p '' swA0B5G1O17w)ᶜ
  let S_strip : Set M := ⋃ p, Φ_sub p '' {w ∈ swFinalGroupA4Usub | 3 / 8 < |w 1| ∧ |w 1| < 5 / 8 ∧ 1 < ‖euc4SndCLM w‖ ∧ ‖euc4SndCLM w‖ < 17 / 16}
  have hZstrip_cl : IsClosed Z_strip_cl := Psw.hZft_cl.inter (isOpen_iUnion fun p =>
    swFinalGroupA0B5_isOpen_image_of_contMDiffOn_bij hU_open hO17w_open Set.inter_subset_left (B1.hΦch_cd p) (B1.hΦch_bij p)).isClosed_compl
  have hS_sub : S_strip ⊆ Z_strip_cl := by
    rintro _ ⟨_, ⟨p, rfl⟩, w, ⟨hwU, h38, h58, hgt1, hlt17⟩, rfl⟩
    refine ⟨Psw.hZft_in p w hwU h38 h58 hgt1 hlt17, fun hU => ?_⟩
    rcases Set.mem_iUnion.mp hU with ⟨q, z, ⟨hzU, hz17 | ⟨hz58, _⟩⟩, hEq⟩ <;>
    · rw [(B1.hΦch_eq p w hwU (Or.inr (Or.inl h38.le))).symm] at hEq
      have hpq : q = p := by_contra fun hne => Set.disjoint_left.mp (hΦch_pw hne) ⟨z, hzU, rfl⟩ ⟨w, hwU, hEq.symm⟩
      subst hpq; have hzw := B1.hΦch_inj q hzU hwU hEq; subst hzw; linarith
  -- Step 2: Patch preservation & `P_keep` swap on `D_sw`.
  have hDsw_patch_eq (x : SwFinalGroupFPosIdx Sel) (k : Fin (D_wall x).m) (u' : ClosedD2)
      (hu' : u'.1 ∈ closedBall ((D_wall x).w k) ((D_wall x).R_out k)) :
      (D_sw x).disc.core u' = (D_cap x).disc.core u' := by
    obtain ⟨huR, hE, p', w, hwU, hw2, _, hEq⟩ := hPatch_gt x k u' hu'
    rw [Psw.hDsw_core x u', Psw.hDz_core x u']
    refine Psw.hBx_id x fun i hS => ?_
    have hK : (D_cap x).disc.core u' ∈ swA0B5G0Kck D_cap k_exp x := Or.inl ⟨u', ⟨hE, (huR.trans (B1.hR x).2.1).le⟩, rfl⟩
    rcases Psw.hS_dichot (pOf x i) _ hS with ⟨hnotZ, _⟩ | ⟨w', hw'U, hEq', _, _, _, _, hlt145⟩
    · exact hnotZ (Or.inl (Set.mem_iUnion.mpr ⟨x, hK⟩))
    · rw [hEq] at hEq'
      have hpEq : p' = pOf x i := by_contra fun hne => Set.disjoint_left.mp (B1.hpw hne) ⟨w, hwU, rfl⟩ ⟨w', hw'U, hEq'.symm⟩
      subst hpEq; have hww' := B1.hinj _ hwU hw'U hEq'; subst hww'
      linarith [swA0B5F_snd_ge_z2 w]
  have hPkeep_sw (x : SwFinalGroupFPosIdx Sel) (j : Fin (swFinalGroupF_g Sel x)) (p_h : StandardHandle)
      (hp : p_h.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)) (hge : δ x j ≤ ‖p_h.1.1 - u x j‖)
      (hE : ∀ l, δ x l ≤ ‖p_h.1.1 - u x l‖) :
      let sl := swFinalGroupF_slot Sel x j
      ∃ w' ∈ swFinalGroupA4Usub, (D_sw x).disc.framing p_h = Φ_sub sl.2 w' ∧
        3 / 8 < |w' 1| ∧ |w' 1| < 5 / 8 ∧ (17 / 16 : ℝ) ≤ ‖euc4SndCLM w'‖ ∧
        (‖p_h.1.1 - u x j‖ = (1 + ε_p x j) * δ x j → ‖euc4SndCLM w'‖ = (1 + 1 / 512) * (17 / 16)) := by
    intro sl; let i := swFinalGroupF_parent Sel x j; let b_pre := xor sl.1 (τ_u sl.2)
    obtain ⟨w, hwU, hwE, hw0, hw1_off, _, _, hw17, hw17hi, hRimSnd⟩ := hPkeep x j p_h hp hge
    have hrc : ‖p_h.1.1‖ ≤ G.r_col x.1 := by
      have htri := norm_add_le (p_h.1.1 - u x j) (u x j); rw [sub_add_cancel] at htri
      rw [Metric.mem_closedBall, dist_eq_norm] at hp; linarith [hCollar.hu_col_in x j, (B1.hR x).2.1]
    have hZ : (D_cap x).disc.framing p_h ∈ ((⋃ x', swA0B5G0Kck D_cap k_exp x') ∪ stage3WhitneyObstacle P Qv.Q.S.F') :=
      Or.inl (Set.mem_iUnion.mpr ⟨x, Or.inr (Set.mem_iUnion.mpr ⟨j, p_h, ⟨hp, hE, hrc⟩, rfl⟩)⟩)
    let t := w 1 - (if b_pre then (1 / 2 : ℝ) else -(1 / 2))
    have hw_rep : w = WithLp.toLp 2 ![w 0, (if b_pre then (1 / 2 : ℝ) else -(1 / 2)) + t, w 2, w 3] := by
      ext k; fin_cases k <;> simp [t]
    have hsnd2 : ‖WithLp.toLp 2 ![w 2, w 3]‖ = ‖euc4SndCLM w‖ := by
      have h1 := s1bp_snd_norm_sq w
      have h2 : ‖WithLp.toLp 2 ![w 2, w 3]‖ ^ 2 = (w 2) ^ 2 + (w 3) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![w 2, w 3]), norm_nonneg (euc4SndCLM w)]
    let w' : Euc4 := WithLp.toLp 2 ![w 0, (if xor b_pre (τ_u sl.2) then (1 / 2 : ℝ) else -(1 / 2)) + t, w 2, w 3]
    have hsl2 : sl.2 = ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ := rfl
    have hSw := Psw.hSwap_pt x i b_pre (w 0) t (w 2) (w 3) hw0 hw1_off (by rw [hsnd2]; exact hw17) (by rw [hsnd2]; exact hw17hi)
      (by rw [← hsl2, ← hw_rep, ← hwE]; exact hZ)
    have hsnd_eq : ‖euc4SndCLM w'‖ = ‖euc4SndCLM w‖ := by
      have h1 := s1bp_snd_norm_sq w'; have h2 := s1bp_snd_norm_sq w
      change ‖euc4SndCLM w'‖ ^ 2 = (w 2) ^ 2 + (w 3) ^ 2 at h1
      nlinarith [norm_nonneg (euc4SndCLM w'), norm_nonneg (euc4SndCLM w)]
    have ht_le : |t| ≤ 1 / 256 := hw1_off
    have hw'1_bd : 3 / 8 < |w' 1| ∧ |w' 1| < 5 / 8 := by
      change 3 / 8 < |(if xor b_pre (τ_u sl.2) then (1 / 2 : ℝ) else -(1 / 2)) + t| ∧
        |(if xor b_pre (τ_u sl.2) then (1 / 2 : ℝ) else -(1 / 2)) + t| < 5 / 8
      cases xor b_pre (τ_u sl.2) <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [abs_of_neg (by linarith [(abs_le.mp ht_le).2])]; exact ⟨by linarith [(abs_le.mp ht_le).2], by linarith [(abs_le.mp ht_le).1]⟩
      · rw [abs_of_pos (by linarith [(abs_le.mp ht_le).1])]; exact ⟨by linarith [(abs_le.mp ht_le).1], by linarith [(abs_le.mp ht_le).2]⟩
    refine ⟨w', ⟨by simpa [w'] using hwU.1, hw'1_bd.2.trans (by norm_num), by rw [hsnd_eq]; exact hwU.2.2⟩, ?_,
      hw'1_bd.1, hw'1_bd.2, by rw [hsnd_eq]; exact hw17, fun heq => by rw [hsnd_eq]; exact hRimSnd heq⟩
    rw [Psw.hDsw_fr x p_h, Psw.hDz_keep x p_h ⟨j, hp⟩, hwE, hw_rep, hsl2]; exact hSw
  -- Step 3: Master `GroupA0B5C` dual-gate + strip-clear + wall-shrink + real-wall align closure on `D_sw`!
  obtain ⟨C', hWall98B, hInstA98B, _, hC'_rim, hC'_Zout, hC'_strip⟩ :=
    swFinalGroupA0B5C_postStage2_to_v3bBaseWall_instAPack_stripClear hFull h04A hZout_cl hZstrip_cl hS_sub
      D_sw hCollar Psw.hDsw_inj Psw.hDsw_col_fib Psw.hK_in_Ubase Psw.hK_pw
      (fun x u' hE hrc => by
        rw [Psw.hDsw_core x u', Psw.hDz_core x u']
        by_cases hs : ∃ i, (D_cap x).disc.core u' ∈ S_back (pOf x i)
        · obtain ⟨i, hi⟩ := hs; rw [Psw.hBx_one x hi]; exact Set.disjoint_left.mp (Psw.hS_S1 (pOf x i) x.1.1) (Psw.hPhi_maps _ hi)
        · push Not at hs; rw [Psw.hBx_id x hs]
          by_cases hnear : ∃ i, ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ < k_exp x i * (3 / 80 : ℝ)
          · obtain ⟨i, hi⟩ := hnear; obtain ⟨w, hwU, hwE, _, hw17, _, _⟩ := hCore_in_ch x i u' hE hi
            rw [hwE]; exact (B1.hΦch_ext (pOf x i) w hwU (by linarith)).1 x.1.1
          · push Not at hnear; rw [hD_core_out x u' hnear]; exact B1.hD1_out_S1 x u' hnear hrc)
      (fun x j p_h hp hE _ => by
        obtain ⟨w', hw'U, hw'E, _, _, hw'17, _⟩ := hPkeep_sw x j p_h hp (hE j) hE
        rw [hw'E]; exact (B1.hExt (swFinalGroupF_slot Sel x j).2 w' hw'U (by linarith)).1 x.1.1)
      (fun x j p_h hp hge hS => by
        have hE : ∀ l, δ x l ≤ ‖p_h.1.1 - u x l‖ := fun l => by
          by_cases hlj : l = j
          · subst hlj; exact hge
          · have hdist := hCollar.hu_col_disj x hlj; rw [Metric.mem_closedBall, dist_eq_norm] at hp
            have htri := norm_sub_le_norm_sub_add_norm_sub (u x l) p_h.1.1 (u x j)
            rw [norm_sub_rev (u x l) p_h.1.1] at htri; nlinarith [hCollar.hδ0 x l, hCollar.hε0 x l]
        obtain ⟨w', hw'U, hw'E, _, _, hw'17, _⟩ := hPkeep_sw x j p_h hp hge hE
        rcases Set.mem_iUnion.mp hS with ⟨q, z, ⟨hzU, _, _, _, hz17⟩, hEq⟩; rw [hw'E] at hEq
        have hpq : q = (swFinalGroupF_slot Sel x j).2 := by_contra fun hne =>
          Set.disjoint_left.mp (B1.hpw hne) ⟨z, hzU, rfl⟩ ⟨w', hw'U, hEq.symm⟩
        subst hpq; have hzw := B1.hinj _ hzU hw'U hEq; subst hzw; linarith)
      (fun x j p_h heq hZ => by
        have hp : p_h.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) := by rw [Metric.mem_closedBall, dist_eq_norm, heq]
        have hge : δ x j ≤ ‖p_h.1.1 - u x j‖ := by rw [heq]; nlinarith [hCollar.hδ0 x j, hCollar.hε0 x j]
        have hE : ∀ l, δ x l ≤ ‖p_h.1.1 - u x l‖ := fun l => by
          by_cases hlj : l = j
          · subst hlj; exact hge
          · have hdist := hCollar.hu_col_disj x hlj; have htri := norm_sub_le_norm_sub_add_norm_sub (u x l) p_h.1.1 (u x j)
            rw [norm_sub_rev (u x l) p_h.1.1] at htri; nlinarith [hCollar.hδ0 x l, hCollar.hε0 x l, heq]
        obtain ⟨w', hw'U, hw'E, h38, _, _, hsnd⟩ := hPkeep_sw x j p_h hp hge hE
        rw [hw'E, ← B1.hΦch_eq _ w' hw'U (Or.inr (Or.inl h38.le))] at hZ
        exact hZ.2 (Set.mem_iUnion.mpr ⟨_, w', ⟨hw'U, Or.inl (by rw [hsnd heq]; norm_num)⟩, rfl⟩))
      (fun x u' hfar hrc hZ => by
        rw [Psw.hDsw_core x u', Psw.hDz_core x u'] at hZ
        have hE : ∀ j, δ x j ≤ ‖u'.1 - u x j‖ := fun j => le_trans (by nlinarith [hCollar.hδ0 x j, hCollar.hε0 x j]) (hfar j)
        by_cases hs : ∃ i, (D_cap x).disc.core u' ∈ S_back (pOf x i)
        · obtain ⟨i, hi⟩ := hs; rw [Psw.hBx_one x hi] at hZ
          have hZc : (D_cap x).disc.core u' ∈ ((⋃ x', swA0B5G0Kck D_cap k_exp x') ∪ stage3WhitneyObstacle P Qv.Q.S.F') :=
            Or.inl (Set.mem_iUnion.mpr ⟨x, Or.inl ⟨u', ⟨hE, hrc⟩, rfl⟩⟩)
          refine Psw.hPhi_O17w (pOf x i) _ ⟨hi, hZc⟩ (fun w hwU hyw => ?_) hZ
          rcases Psw.hS_dichot (pOf x i) _ hi with ⟨hnotZ, _⟩ | ⟨w₀, hw₀U, hyw₀, hw₀0, hw₀15, hw₀21, hw₀1, _⟩
          · exact False.elim (hnotZ hZc)
          · have hww₀ : w = w₀ := B1.hinj (pOf x i) hwU hw₀U (hyw.symm.trans hyw₀); subst hww₀
            by_cases hnear : ∃ i', ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i').1.1‖ < k_exp x i' * (3 / 80 : ℝ)
            · obtain ⟨i', hi'⟩ := hnear; obtain ⟨w', hw'U, hw'E, _, _, hw'17s, _⟩ := hCore_in_ch x i' u' hE hi'
              rw [hw'E, ← B1.hΦch_eq (pOf x i) w hwU (Or.inr (Or.inl (by linarith)))] at hyw
              have hpEq : pOf x i' = pOf x i := by_contra fun hne => Set.disjoint_left.mp (hΦch_pw hne) ⟨w', hw'U, rfl⟩ ⟨w, hwU, hyw.symm⟩
              have hi'i : i' = i := hpOf_inj x hpEq; subst hi'i
              have hww' : w' = w := B1.hΦch_inj _ hw'U hwU hyw; subst hww'; exact hw'17s hfar
            · push Not at hnear; rw [hD_core_out x u' hnear] at hyw
              by_cases h58 : |w 1| ≤ 5 / 8
              · have hZf : (D_1 x).disc.core u' ∈ Z_flank := by rw [hyw]; exact B1.hZf.2.2.2 (pOf x i) w hwU (by linarith) h58 hw₀1.le
                have hIn : (D_1 x).disc.core u' ∈ ⋃ q, Φ_ch q '' {z ∈ swFinalGroupA4Usub | 17 / 16 < ‖euc4SndCLM z‖} := by
                  by_contra hnot; exact B1.hD1_out_Zstrip x u' hnear hrc ⟨hZf, hnot⟩
                rcases Set.mem_iUnion.mp hIn with ⟨q, z, ⟨hzU, hz17⟩, hEqz⟩
                rw [hyw, ← B1.hΦch_eq (pOf x i) w hwU (Or.inr (Or.inl (by linarith)))] at hEqz
                have hpq : q = pOf x i := by_contra fun hne => Set.disjoint_left.mp (hΦch_pw hne) ⟨z, hzU, rfl⟩ ⟨w, hwU, hEqz.symm⟩
                subst hpq; have hzw := B1.hΦch_inj _ hzU hwU hEqz; subst hzw; exact hz17
              · push Not at h58; by_contra hle; push Not at hle
                exact hD1_out_rampClear x u' hnear hrc i w hwU hw₀0 h58 hw₀21 hw₀1 hle hyw
        · push Not at hs; rw [Psw.hBx_id x hs] at hZ
          by_cases hnear : ∃ i, ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ < k_exp x i * (3 / 80 : ℝ)
          · obtain ⟨i, hi⟩ := hnear; obtain ⟨w, hwU, hwE, _, _, hw17s, _⟩ := hCore_in_ch x i u' hE hi
            rw [hwE] at hZ; exact hZ.2 (Set.mem_iUnion.mpr ⟨pOf x i, w, ⟨hwU, Or.inl (hw17s hfar)⟩, rfl⟩)
          · push Not at hnear; rw [hD_core_out x u' hnear] at hZ
            exact B1.hD1_out_Zstrip x u' hnear hrc ⟨Psw.hZft_sub hZ.1, fun hIn => by
              rcases Set.mem_iUnion.mp hIn with ⟨q, z, ⟨hzU, hz17⟩, hEq⟩
              exact hZ.2 (Set.mem_iUnion.mpr ⟨q, z, ⟨hzU, Or.inl hz17⟩, hEq⟩)⟩)
      (fun x p_h hrc hZ => by
        rw [Psw.hDsw_fr x p_h, Psw.hBx_id x fun i => Psw.hDz_col_notS x p_h hrc (pOf x i)] at hZ
        obtain ⟨v', hv'⟩ := Psw.hDz_col_fib x p_h hrc; rw [hv'] at hZ; exact B1.hZf.2.2.1 x.1 (p_h.1, v') hrc (Psw.hZft_sub hZ.1))
      D_wall hWall_ord
      (fun x k u' hu' hZ => by
        rw [hDsw_patch_eq x k u' hu'] at hZ
        obtain ⟨_, _, p, w, hwU, hw2, hw3, hEq⟩ := hPatch_gt x k u' hu'
        rw [hEq, ← B1.hΦch_eq p w hwU (Or.inr (Or.inr (by linarith)))] at hZ
        exact hZ.2 (Set.mem_iUnion.mpr ⟨p, w, ⟨hwU, Or.inl (lt_of_lt_of_le (by linarith) (swA0B5F_snd_ge_z2 w))⟩, rfl⟩))
      (fun x u' hu' hE hOut => by
        rw [Psw.hDsw_core x u', Psw.hDz_core x u']
        by_cases hs : ∃ i, (D_cap x).disc.core u' ∈ S_back (pOf x i)
        · obtain ⟨i, hi⟩ := hs; rw [Psw.hBx_one x hi]; exact Set.disjoint_left.mp (Psw.hS_v6 (pOf x i)) (Psw.hPhi_maps _ hi)
        · push Not at hs; rw [Psw.hBx_id x hs]; exact hCore_v6_Dcap x u' hu' hE hOut)
      (fun x j p_h hp hE => by
        obtain ⟨w', hw'U, hw'E, h38, h58, _, _⟩ := hPkeep_sw x j p_h hp (hE j) hE
        rw [hw'E]; exact B1.hWall _ w' hw'U (Or.inl ⟨h38.le, h58.le⟩))
      (fun C_shr hCshr_core hOut => hBuildSpec_Dcap C_shr
        (fun x k u' hu' => (hCshr_core x u').trans (hDsw_patch_eq x k u' hu')) hOut)
  let σ_n' (p : S2BPuncIdx Sel) : Bool := if τ_u p then !σ_n p else σ_n p
  refine ⟨C', R_src, u, δ, ε_p, t_p, lam, c_tot, scale, fun _ => 1 / 512, σ_n', W_cross, Φ_sub,
    { hWall98B := hWall98B, hInstA98B := hInstA98B, hBase_clear_Zout := hC'_Zout,
      hParams := fun p => ⟨(B1.hlam p).1, (B1.hlam p).2, (B1.hct p).1, (B1.hct p).2,
        (hscale_bd p).1, (hscale_bd p).2, by norm_num, by norm_num⟩,
      htp := fun p => by have h := B1.htp p; split_ifs at h ⊢; exact ⟨h.1, by linarith [h.2]⟩; exact h,
      hW_base := B1.hW_base, hΦW := B1.hΦW, hcd := B1.hcd, hbij := B1.hbij,
      hinj := B1.hinj, hpw := B1.hpw, hlf := B1.hlf,
      hFlankZero := fun p w hwU h38 h58 hgt1 _ => (B1.hFlankC p w hwU h38.le h58.le hgt1.le).2.1,
      hFlankSlot := B1.hFlankS, hMod := B1.hMod, hWall := B1.hWall, hEval := B1.hEval,
      hRim_A0B := fun x j q => by
        rw [hC'_rim x j q, Psw.hDsw_ext x, Psw.hDz_rim x j q, hRim x j q]
        let sl := swFinalGroupF_slot Sel x j; let i := swFinalGroupF_parent Sel x j
        let s_sig : ℝ := if σ_n sl.2 then 1 else -1; let δ_r : ℝ := (1 / 512 : ℝ) * (scale sl.2 / 9)
        let b_pre : Bool := xor sl.1 (τ_u sl.2)
        let t_off : ℝ := if b_pre then s_sig * δ_r * q.1.2.1 1 else -(s_sig * δ_r * q.1.2.1 1)
        let w₂ : ℝ := if sl.1 then (17 / 16 : ℝ) * q.1.1.1 0 else -((17 / 16 : ℝ) * q.1.1.1 0)
        have hqn : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
        have hv0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
        have hv1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
        have hs1_bd : |scale sl.2 * q.1.2.1 0| ≤ 1 / 1024 := by
          rw [abs_mul, abs_of_pos (hscale_bd sl.2).1]; nlinarith [(hscale_bd sl.2).2, abs_nonneg (q.1.2.1 0)]
        have ht_bd : |t_off| ≤ 1 / 256 := by
          have hss : |s_sig| = 1 := by dsimp only [s_sig]; split_ifs <;> norm_num
          have hδr : 0 < δ_r ∧ δ_r ≤ 1 / 8192 := ⟨by dsimp only [δ_r]; linarith [(hscale_bd sl.2).1], by dsimp only [δ_r]; linarith [(hscale_bd sl.2).2]⟩
          have habs : |t_off| = |s_sig * δ_r * q.1.2.1 1| := by dsimp only [t_off]; cases b_pre <;> simp
          rw [habs, abs_mul, abs_mul, hss, one_mul, abs_of_pos hδr.1]; nlinarith [hδr.2, abs_nonneg (q.1.2.1 1)]
        have hw23 : ‖WithLp.toLp 2 ![w₂, (17 / 16 : ℝ) * q.1.1.1 1]‖ = 17 / 16 := by
          have hsq : ‖WithLp.toLp 2 ![w₂, (17 / 16 : ℝ) * q.1.1.1 1]‖ ^ 2 = (17 / 16 : ℝ) ^ 2 := by
            have hq2 : (q.1.1.1 0) ^ 2 + (q.1.1.1 1) ^ 2 = 1 := by
              have := congrArg (· ^ 2) hqn; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this; simpa [Real.norm_eq_abs] using this
            have hw2sq : w₂ ^ 2 = ((17 / 16 : ℝ) * q.1.1.1 0) ^ 2 := by
              dsimp only [w₂]; by_cases h : sl.1 = true <;> simp [h]
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            have hsum : ‖(WithLp.toLp 2 ![w₂, (17 / 16 : ℝ) * q.1.1.1 1]) 0‖ ^ 2 +
                ‖(WithLp.toLp 2 ![w₂, (17 / 16 : ℝ) * q.1.1.1 1]) 1‖ ^ 2 = w₂ ^ 2 + ((17 / 16 : ℝ) * q.1.1.1 1) ^ 2 := by
              simp only [Real.norm_eq_abs, sq_abs]; rfl
            rw [hsum, hw2sq]; calc ((17 / 16 : ℝ) * q.1.1.1 0) ^ 2 + ((17 / 16 : ℝ) * q.1.1.1 1) ^ 2
                = (17 / 16 : ℝ) ^ 2 * ((q.1.1.1 0) ^ 2 + (q.1.1.1 1) ^ 2) := by ring
              _ = (17 / 16 : ℝ) ^ 2 := by rw [hq2, mul_one]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![w₂, (17 / 16 : ℝ) * q.1.1.1 1])]
        have hPreEq : WithLp.toLp 2 ![scale sl.2 * q.1.2.1 0,
            if xor sl.1 (τ_u sl.2) then (1 / 2 : ℝ) + s_sig * δ_r * q.1.2.1 1 else -(1 / 2) - s_sig * δ_r * q.1.2.1 1,
            if sl.1 then (17 / 16 : ℝ) * q.1.1.1 0 else -((17 / 16 : ℝ) * q.1.1.1 0), (17 / 16 : ℝ) * q.1.1.1 1] =
            WithLp.toLp 2 ![scale sl.2 * q.1.2.1 0, (if b_pre then (1 / 2 : ℝ) else -(1 / 2)) + t_off,
              w₂, (17 / 16 : ℝ) * q.1.1.1 1] := by
          have h1 : (if xor sl.1 (τ_u sl.2) then (1 / 2 : ℝ) + s_sig * δ_r * q.1.2.1 1 else -(1 / 2) - s_sig * δ_r * q.1.2.1 1) =
              (if b_pre then (1 / 2 : ℝ) else -(1 / 2)) + t_off := by
            dsimp only [t_off, b_pre]; split_ifs <;> ring
          rw [h1]
        have hsl2 : sl.2 = ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ := rfl
        have hZpt : Φ_sub sl.2 (WithLp.toLp 2 ![scale sl.2 * q.1.2.1 0, (if b_pre then (1 / 2 : ℝ) else -(1 / 2)) + t_off,
            w₂, (17 / 16 : ℝ) * q.1.1.1 1]) ∈ ((⋃ x', swA0B5G0Kck D_cap k_exp x') ∪ stage3WhitneyObstacle P Qv.Q.S.F') := by
          have hu_in : u x j + δ x j • q.1.1.1 ∈ ClosedD2 := by
            rw [mem_closedBall_zero_iff]; have htri := norm_add_le (u x j) (δ x j • q.1.1.1)
            rw [norm_smul, Real.norm_of_nonneg (hCollar.hδ0 x j).le, hqn, mul_one] at htri
            nlinarith [hCollar.hu_col_in x j, (B1.hR x).2.2, hCollar.hδ0 x j, hCollar.hε0 x j]
          let p_h : StandardHandle := (⟨u x j + δ x j • q.1.1.1, hu_in⟩, q.1.2)
          have hdist : ‖p_h.1.1 - u x j‖ = δ x j := by
            dsimp only [p_h]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hCollar.hδ0 x j).le, hqn, mul_one]
          have hp_in : p_h.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) := by
            rw [Metric.mem_closedBall, dist_eq_norm, hdist]; nlinarith [hCollar.hδ0 x j, hCollar.hε0 x j]
          have hE : ∀ l, δ x l ≤ ‖p_h.1.1 - u x l‖ := fun l => by
            by_cases hlj : l = j
            · subst hlj; exact hdist.ge
            · have hsep := hCollar.hu_col_disj x hlj; have htri := norm_sub_le_norm_sub_add_norm_sub (u x l) p_h.1.1 (u x j)
              rw [norm_sub_rev (u x l) p_h.1.1, hdist] at htri; nlinarith [hCollar.hδ0 x l, hCollar.hε0 x l, hCollar.hδ0 x j, hCollar.hε0 x j]
          have hrc : ‖p_h.1.1‖ ≤ G.r_col x.1 := by
            have htri := norm_add_le (p_h.1.1 - u x j) (u x j); rw [sub_add_cancel, hdist] at htri
            nlinarith [hCollar.hu_col_in x j, (B1.hR x).2.1, hCollar.hδ0 x j, hCollar.hε0 x j]
          have heq : (D_cap x).disc.framing p_h = Φ_sub sl.2 (WithLp.toLp 2 ![scale sl.2 * q.1.2.1 0,
              (if b_pre then (1 / 2 : ℝ) else -(1 / 2)) + t_off, w₂, (17 / 16 : ℝ) * q.1.1.1 1]) := by
            rw [← (D_cap x).disc.extMap_eq]; change (D_cap x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) = _
            rw [hRim x j q, hPreEq]
          exact Or.inl (Set.mem_iUnion.mpr ⟨x, Or.inr (Set.mem_iUnion.mpr ⟨j, p_h, ⟨hp_in, hE, hrc⟩, heq⟩)⟩)
        have hSw : swA0B5G_composeFin (swFinalGroupF_n Sel x) (fun k => Φ_back ⟨x.1, swFinalGroupF_puncEquiv Sel x k⟩)
            (Φ_sub sl.2 (WithLp.toLp 2 ![scale sl.2 * q.1.2.1 0, (if b_pre then (1 / 2 : ℝ) else -(1 / 2)) + t_off,
              w₂, (17 / 16 : ℝ) * q.1.1.1 1])) =
            Φ_sub sl.2 (WithLp.toLp 2 ![scale sl.2 * q.1.2.1 0, (if xor b_pre (τ_u sl.2) then (1 / 2 : ℝ) else -(1 / 2)) + t_off,
              w₂, (17 / 16 : ℝ) * q.1.1.1 1]) :=
          Psw.hSwap_pt x i b_pre (scale sl.2 * q.1.2.1 0) t_off w₂ ((17 / 16 : ℝ) * q.1.1.1 1)
            hs1_bd ht_bd (by rw [hw23]) (by rw [hw23]; norm_num) (by rw [← hsl2]; exact hZpt)
        rw [hPreEq]; refine hSw.trans (congrArg (Φ_sub sl.2) ?_)
        have hmid : (if xor b_pre (τ_u sl.2) then (1 / 2 : ℝ) else -(1 / 2)) + t_off =
            if sl.1 then (1 / 2 : ℝ) + (if σ_n' sl.2 then (1 : ℝ) else -1) * δ_r * q.1.2.1 1
            else -(1 / 2) - (if σ_n' sl.2 then (1 : ℝ) else -1) * δ_r * q.1.2.1 1 := by
          dsimp only [b_pre, t_off, s_sig, σ_n']
          rcases Bool.eq_false_or_eq_true sl.1 with h1 | h1 <;>
            rcases Bool.eq_false_or_eq_true (τ_u sl.2) with h2 | h2 <;>
            rcases Bool.eq_false_or_eq_true (σ_n sl.2) with h3 | h3 <;>
            simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false] <;> ring
        dsimp only [w₂]; rw [hmid]; dsimp only [sl, δ_r]
        rcases Bool.eq_false_or_eq_true (swFinalGroupF_slot Sel x j).1 with h1 | h1 <;> simp only [h1, Bool.false_eq_true, ↓reduceIte],
      hBase_dockStripClear := fun p x w hwU h38 h58 hgt1 hlt17 hmem =>
        Set.disjoint_left.mp (hC'_strip x) hmem
          (Set.mem_iUnion.mpr ⟨p, w, ⟨hwU, h38, h58, hgt1, hlt17⟩, rfl⟩) }⟩

end ConcreteNeckCapMaster

#print axioms Poincare4DModern.Core.swFinalInstA_v3bBaseWall_of_stage1Bundle

end Poincare4DModern.Core
