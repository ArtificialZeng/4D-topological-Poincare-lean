/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushB2A_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Slice B2: Stage-2 `GroupA0B4` Core Push (`SwFinal_99B_Step1BaseCapPushB2_4D`)
Compact (`≤ 26 KiB`, zero `SwFinal_99B` dependency) core push engine for `Step1BaseCapPushB_4D`:
- `s1bp_stage2_corePush`: applies `swFinalGroupA5_multiPush_selfHitSafe_with_hC_inj` on one positive
  branch `x` with cut support `S_push p := Φ_ch p '' (s1bpKpush \ U_hi p)`.
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Stage2CorePush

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

/-- Stage-2 core push `D_1 → D` on one positive branch `x` via `swFinalGroupA5_multiPush_selfHitSafe_with_hC_inj`. -/
theorem s1bp_stage2_corePush
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {a : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ}
    (hR : ∀ x, 0 < R_src x ∧ R_src x < G.r_col x.1 ∧ R_src x < 1)
    (ha0 : ∀ x i, 0 < a x i)
    (ha_R : ∀ x i, ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a x i < R_src x)
    (ha_sep : ∀ x, Pairwise fun i j : Fin (swFinalGroupF_n Sel x) =>
      Disjoint (Metric.ball (swFinalGroupF_puncEquiv Sel x i).1.1 (2 * a x i))
        (Metric.ball (swFinalGroupF_puncEquiv Sel x j).1.1 (2 * a x j)))
    {Φ_ch : S2BPuncIdx Sel → Euc4 → M} {Φ_push : S2BPuncIdx Sel → SmoothDiffeo4D M}
    (hΦch_cd : ∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_ch p) swFinalGroupA4Usub)
    (hΦch_inj : ∀ p, Set.InjOn (Φ_ch p) swFinalGroupA4Usub)
    (hΦch_pw : Pairwise (Disjoint on fun p : S2BPuncIdx Sel => Φ_ch p '' swFinalGroupA4Usub))
    (hΦch_cleanK : ∀ p, Disjoint (Φ_ch p '' swFinalGroupA4Usub) (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hBdy_ch : ∀ p, ∀ w ∈ swFinalGroupA4Usub,
      Φ_ch p w ∈ Set.range (extra05E_sub25_parBdry p.1).map → |w 1| ≤ 3 / 8 ∧ ‖euc4SndCLM w‖ ≤ 1)
    (hPush_out : ∀ p y, y ∉ Φ_ch p '' {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 21 / 32 ∧ |z 2| < 43 / 32 ∧ |z 3| < 21 / 16} → Φ_push p y = y)
    (hPush_maps : ∀ p, MapsTo (Φ_push p) (Φ_ch p '' {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 21 / 32 ∧ |z 2| < 43 / 32 ∧ |z 3| < 21 / 16})
      (Φ_ch p '' {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 21 / 32 ∧ |z 2| < 43 / 32 ∧ |z 3| < 21 / 16}))
    (hPush_idHi : ∀ p (s₁ z₂ : ℝ) (u : Euc 2), 19 / 16 ≤ z₂ → 1 / 64 ≤ ‖u‖ →
      WithLp.toLp 2 ![s₁, swFinalGroupA4CenterZ1 Sel p + u 0, z₂, u 1] ∈ swFinalGroupA4Usub →
      Φ_push p (Φ_ch p (WithLp.toLp 2 ![s₁, swFinalGroupA4CenterZ1 Sel p + u 0, z₂, u 1])) =
        Φ_ch p (WithLp.toLp 2 ![s₁, swFinalGroupA4CenterZ1 Sel p + u 0, z₂, u 1]))
    (hPush_pos : ∀ p (u : Euc 2) (s₁ dv : ℝ), ‖u - WithLp.toLp 2 ![(9 / 2 : ℝ) * (1 / 4096), 0]‖ ≤ (1 + 1 / 512) * (17 / 16) * (1 / 4096) →
      |s₁| ≤ 1 / 16 → |dv| ≤ 1 / 8192 →
      Φ_push p (Φ_ch p (WithLp.toLp 2 ![s₁, swFinalGroupA4CenterZ1 Sel p + u 0, 5 / 4 + dv, u 1])) =
        Φ_ch p (WithLp.toLp 2 ![s₁, 1 / 2 - dv / 9, (u 0 - (9 / 2) * (1 / 4096)) / (1 / 4096), u 1 / (1 / 4096)]))
    (hPush_neg : ∀ p (u : Euc 2) (s₁ dv : ℝ), ‖u - WithLp.toLp 2 ![-(9 / 2 : ℝ) * (1 / 4096), 0]‖ ≤ (1 + 1 / 512) * (17 / 16) * (1 / 4096) →
      |s₁| ≤ 1 / 16 → |dv| ≤ 1 / 8192 →
      Φ_push p (Φ_ch p (WithLp.toLp 2 ![s₁, swFinalGroupA4CenterZ1 Sel p + u 0, 5 / 4 + dv, u 1])) =
        Φ_ch p (WithLp.toLp 2 ![s₁, -(1 / 2) + dv / 9, -((u 0 + (9 / 2) * (1 / 4096)) / (1 / 4096)), u 1 / (1 / 4096)]))
    (hPush_kept : ∀ p (s₁ : ℝ) (u : Euc 2), |s₁| ≤ 1 / 16 → ‖u‖ ≤ 1 / 64 →
      (17 / 16 : ℝ) * (1 / 4096) ≤ ‖u - WithLp.toLp 2 ![(9 / 2 : ℝ) * (1 / 4096), 0]‖ →
      (17 / 16 : ℝ) * (1 / 4096) ≤ ‖u - WithLp.toLp 2 ![-(9 / 2 : ℝ) * (1 / 4096), 0]‖ →
      ∃ w ∈ swFinalGroupA4Usub, Φ_push p (Φ_ch p (WithLp.toLp 2 ![s₁, swFinalGroupA4CenterZ1 Sel p + u 0, 5 / 4, u 1])) = Φ_ch p w ∧
        w 0 = s₁ ∧
        (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ ∧ ¬(w 1 = swFinalGroupA4CenterZ1 Sel p ∧ w 3 = 0 ∧ 1 ≤ w 2))
    {D_1 : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ}
    {τ_u σ_n : S2BPuncIdx Sel → Bool} {scale_1 : S2BPuncIdx Sel → ℝ}
    (hk_bd : ∀ x i, 0 < k_exp x i ∧ k_exp x i ≤ 1 ∧ k_exp x i * (3 / 80 : ℝ) < a x i / 2)
    (hD1_fr_col : ∀ x (p_h : StandardHandle), G.r_col x.1 ≤ ‖p_h.1.1‖ →
      (D_1 x).disc.framing p_h = (G.C x.1).disc.framing p_h)
    (hD1_germ : ∀ x (i : Fin (swFinalGroupF_n Sel x)) (u_loc : Euc 2) (v : ClosedD2), ‖u_loc‖ ≤ 3 / 80 →
      let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      let s_u : ℝ := if τ_u p then -1 else 1
      let s_sig : ℝ := if σ_n p then 1 else -1
      (D_1 x).disc.extMap (euc2ProdToEuc4 ((swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc, v.1)) =
        Φ_ch p (WithLp.toLp 2 ![scale_1 p * v.1 0,
          swFinalGroupA4CenterZ1 Sel p + s_u * u_loc 0,
          5 / 4 - s_sig * ((1 / 512 : ℝ) * scale_1 p) * v.1 1, u_loc 1]))
    (hD1_inj_out : ∀ x, Set.InjOn (D_1 x).disc.core
      {u' : ClosedD2 | ∀ i : Fin (swFinalGroupF_n Sel x),
        k_exp x i * (1 / 64 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖})
    (hD1_away_disj_push : ∀ x (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
      let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      let c₁ : ℝ := swFinalGroupA4CenterZ1 Sel p
      (∀ j : Fin (swFinalGroupF_g Sel x),
        swFinalGroupA3_germRadius Sel k_exp x j ≤ ‖u'.1 - swFinalGroupA3_germCenter Sel k_exp x j‖) →
      k_exp x i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ →
      ∀ w ∈ swFinalGroupA4Usub, w 0 = 0 → |w 0| < 1 / 8 → |w 2| < 43 / 32 →
        (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ →
        ¬(w 1 = c₁ ∧ w 3 = 0 ∧ 1 ≤ w 2) →
        (w 2 < 19 / 16 ∨ ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ < 1 / 64) →
        (∃ u_k : Euc 2, ‖u_k‖ ≤ 1 / 64 ∧
          (17 / 16 : ℝ) * (1 / 4096) ≤ ‖u_k - swFinalGroupA3_flankOffset true‖ ∧
          (17 / 16 : ℝ) * (1 / 4096) ≤ ‖u_k - swFinalGroupA3_flankOffset false‖ ∧
          Φ_ch p w = Φ_push p (Φ_ch p (WithLp.toLp 2 ![0, c₁ + u_k 0, 5 / 4, u_k 1]))) →
        (D_1 x).disc.core u' ≠ Φ_ch p w)
    (x : SwFinalGroupFPosIdx Sel) :
    ∃ (Dx : SmoothCap4D (extra05E_sub25_parBdry x.1)) (ρ_2 : Fin (swFinalGroupF_n Sel x) → ℝ),
      (∀ i, 0 < ρ_2 i ∧ ρ_2 i ≤ 1) ∧
      (∀ i (p_h : StandardHandle), ‖p_h.1.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ < k_exp x i * (3 / 80 : ℝ) →
        Dx.disc.framing p_h = Φ_push ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
          ((D_1 x).disc.extMap (euc2ProdToEuc4 (p_h.1.1, ρ_2 i • p_h.2.1)))) ∧
      (∀ u' : ClosedD2, (∀ i, k_exp x i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) →
        Dx.disc.core u' = (D_1 x).disc.core u') ∧
      (∀ p_h : StandardHandle, G.r_col x.1 ≤ ‖p_h.1.1‖ →
        ∃ v' : ClosedD2, Dx.disc.framing p_h = (G.C x.1).disc.framing (p_h.1, v')) ∧
      Set.InjOn Dx.disc.extMap (handleToEuc4 '' {p_h : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x),
        swFinalGroupA3_germRadius Sel k_exp x j ≤ ‖(p_h.1 : Euc 2) - swFinalGroupA3_germCenter Sel k_exp x j‖}) := by
  classical
  have hc1_38 (p : S2BPuncIdx Sel) : |swFinalGroupA4CenterZ1 Sel p| ≤ 3 / 8 := by
    unfold swFinalGroupA4CenterZ1; split_ifs <;> norm_num
  let pOf (i : Fin (swFinalGroupF_n Sel x)) : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
  let a_2 (i : Fin (swFinalGroupF_n Sel x)) : ℝ := k_exp x i * (3 / 80 : ℝ)
  have ha2_0 (i : Fin (swFinalGroupF_n Sel x)) : 0 < a_2 i := mul_pos (hk_bd x i).1 (by norm_num)
  have ha2_lt (i : Fin (swFinalGroupF_n Sel x)) : a_2 i < a x i / 2 := (hk_bd x i).2.2
  have ha2_R (i : Fin (swFinalGroupF_n Sel x)) : ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a_2 i < R_src x := by
    linarith [ha_R x i, ha2_lt i, ha0 x i]
  have ha2_sep : Pairwise fun i j : Fin (swFinalGroupF_n Sel x) =>
      Disjoint (Metric.ball (swFinalGroupF_puncEquiv Sel x i).1.1 (2 * a_2 i))
        (Metric.ball (swFinalGroupF_puncEquiv Sel x j).1.1 (2 * a_2 j)) :=
    fun i j hij => (ha_sep x hij).mono (Metric.ball_subset_ball (by linarith [ha2_lt i, ha0 x i]))
      (Metric.ball_subset_ball (by linarith [ha2_lt j, ha0 x j]))
  let U_hi (p : S2BPuncIdx Sel) : Set Euc4 :=
    {z : Euc4 | 19 / 16 < z 2 ∧ 1 / 64 < ‖WithLp.toLp 2 ![z 1 - swFinalGroupA4CenterZ1 Sel p, z 3]‖}
  have hUhi_open (p : S2BPuncIdx Sel) : IsOpen (U_hi p) := by
    have h1 : Continuous (fun z : Euc4 => WithLp.toLp 2 ![z 1 - swFinalGroupA4CenterZ1 Sel p, z 3] : Euc4 → Euc 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => by
        fin_cases k
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.sub continuous_const
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous)
    exact (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous).inter (isOpen_lt continuous_const h1.norm)
  let S_push (p : S2BPuncIdx Sel) : Set M := Φ_ch p '' (s1bpKpush \ U_hi p)
  have hSpush_cl (p : S2BPuncIdx Sel) : IsClosed (S_push p) :=
    ((s1bp_isCompact_Kpush.diff (hUhi_open p)).image_of_continuousOn
      ((hΦch_cd p).continuousOn.mono (Set.sdiff_subset.trans s1bp_Kpush_sub_Usub))).isClosed
  have hSpush_clean (p : S2BPuncIdx Sel) : Disjoint (S_push p) (stage3WhitneyObstacle P Qv.Q.S.F') :=
    (hΦch_cleanK p).mono_left (Set.image_mono (Set.sdiff_subset.trans s1bp_Kpush_sub_Usub))
  have hSpush_fix (p : S2BPuncIdx Sel) (y : M) (hy : y ∉ S_push p) : Φ_push p y = y := by
    by_cases hB : y ∈ Φ_ch p '' {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 21 / 32 ∧ |z 2| < 43 / 32 ∧ |z 3| < 21 / 16}
    · rcases hB with ⟨z, hzB, rfl⟩
      have hzK : z ∈ s1bpKpush := ⟨hzB.1.le, hzB.2.1.le, hzB.2.2.1.le, hzB.2.2.2.le⟩
      have hzHi : z ∈ U_hi p := by_contra fun hn => hy ⟨z, ⟨hzK, hn⟩, rfl⟩
      let u_z : Euc 2 := WithLp.toLp 2 ![z 1 - swFinalGroupA4CenterZ1 Sel p, z 3]
      have hz_eq : z = WithLp.toLp 2 ![z 0, swFinalGroupA4CenterZ1 Sel p + u_z 0, z 2, u_z 1] := by
        ext k; fin_cases k <;> simp [u_z]
      rw [hz_eq]; exact hPush_idHi p (z 0) (z 2) u_z hzHi.1.le hzHi.2.le (hz_eq ▸ s1bp_Kpush_sub_Usub hzK)
    · exact hPush_out p y hB
  let u := swFinalGroupA3_germCenter Sel k_exp
  let δ := swFinalGroupA3_germRadius Sel k_exp
  let uCh (p : S2BPuncIdx Sel) (v : Euc 2) : Euc 2 :=
    WithLp.toLp 2 ![(if τ_u p then (-1 : ℝ) else 1) * v 0, v 1]
  have huCh_norm (p : S2BPuncIdx Sel) (v : Euc 2) : ‖uCh p v‖ = ‖v‖ := by
    have hsq : ‖uCh p v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      cases τ_u p <;> simp [uCh, Real.norm_eq_abs]
    nlinarith [norm_nonneg (uCh p v), norm_nonneg v]
  have huCh_inj (p : S2BPuncIdx Sel) {v₁ v₂ : Euc 2} (h : uCh p v₁ = uCh p v₂) : v₁ = v₂ := by
    ext k; fin_cases k
    · have h0 := congrArg (fun z : Euc 2 => z 0) h; cases hτ : τ_u p <;> (simp [uCh, hτ] at h0; exact h0)
    · simpa [uCh] using congrArg (fun z : Euc 2 => z 1) h
  have huCh_flank (p : S2BPuncIdx Sel) (v : Euc 2) (b : Bool) :
      ‖uCh p v - swFinalGroupA3_flankOffset b‖ = ‖v - swFinalGroupA3_flankOffset (xor b (τ_u p))‖ := by
    have hsq : ‖uCh p v - swFinalGroupA3_flankOffset b‖ ^ 2 = ‖v - swFinalGroupA3_flankOffset (xor b (τ_u p))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      cases hτ : τ_u p <;> cases b <;> simp [uCh, swFinalGroupA3_flankOffset, Real.norm_eq_abs, hτ] <;> ring
    nlinarith [norm_nonneg (uCh p v - swFinalGroupA3_flankOffset b),
      norm_nonneg (v - swFinalGroupA3_flankOffset (xor b (τ_u p)))]
  have hD1_pt_eq (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2)
      (hu' : ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ ≤ a_2 i) :
      let p := pOf i; let u_loc : Euc 2 := uCh p ((k_exp x i)⁻¹ • (u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1))
      ‖u_loc‖ ≤ 3 / 80 ∧ WithLp.toLp 2 ![(0 : ℝ), swFinalGroupA4CenterZ1 Sel p + u_loc 0, 5 / 4, u_loc 1] ∈ swFinalGroupA4Usub ∧
      (D_1 x).disc.core u' = Φ_ch p (WithLp.toLp 2 ![0, swFinalGroupA4CenterZ1 Sel p + u_loc 0, 5 / 4, u_loc 1]) := by
    intro p u_loc; have hk0 : 0 < k_exp x i := (hk_bd x i).1
    let u_raw : Euc 2 := (k_exp x i)⁻¹ • (u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1)
    have hraw_le : ‖u_raw‖ ≤ 3 / 80 := by
      dsimp only [u_raw]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk0.le), inv_mul_le_iff₀ hk0]
      simpa [a_2, mul_comm] using hu'
    have hu_le : ‖u_loc‖ ≤ 3 / 80 := by rw [show u_loc = uCh p u_raw from rfl, huCh_norm]; exact hraw_le
    have hu0 : |u_loc 0| ≤ 3 / 80 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u_loc 0).trans hu_le
    have hu1 : |u_loc 1| ≤ 3 / 80 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u_loc 1).trans hu_le
    have hmemU : WithLp.toLp 2 ![(0 : ℝ), swFinalGroupA4CenterZ1 Sel p + u_loc 0, 5 / 4, u_loc 1] ∈ swFinalGroupA4Usub := by
      refine ⟨by norm_num, (abs_add_le _ _).trans_lt (by linarith [hc1_38 p]), ?_⟩
      have hsq := s1bp_snd_norm_sq (WithLp.toLp 2 ![(0 : ℝ), swFinalGroupA4CenterZ1 Sel p + u_loc 0, 5 / 4, u_loc 1])
      change ‖euc4SndCLM _‖ ^ 2 = (5 / 4 : ℝ) ^ 2 + (u_loc 1) ^ 2 at hsq
      have h1s : (u_loc 1) ^ 2 ≤ (3 / 80 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u_loc 1)]
      nlinarith [norm_nonneg (euc4SndCLM (WithLp.toLp 2 ![(0 : ℝ), swFinalGroupA4CenterZ1 Sel p + u_loc 0, 5 / 4, u_loc 1]))]
    refine ⟨hu_le, hmemU, ?_⟩
    have hp_eq : u'.1 = (swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_raw := by
      dsimp only [u_raw]; rw [smul_inv_smul₀ hk0.ne', add_sub_cancel]
    have hg := hD1_germ x i u_raw ⟨0, mem_closedBall_self zero_le_one⟩ hraw_le
    rw [show (D_1 x).disc.core u' = (D_1 x).disc.extMap (euc2ProdToEuc4 ((swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_raw, (0 : Euc 2))) by
      rw [← hp_eq]; exact ((D_1 x).disc.extMap_eq (u', ⟨0, mem_closedBall_self zero_le_one⟩)).symm, hg]
    congr 1; ext k; fin_cases k <;> simp [p, pOf, u_loc, uCh, u_raw]
  have hEcl : IsClosed {u' : Euc 2 | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖} := by
    rw [show {u' : Euc 2 | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖} =
      ⋂ j : Fin (swFinalGroupF_g Sel x), {u' : Euc 2 | δ x j ≤ ‖u' - u x j‖} by ext; simp]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hD1_col_inj : Set.InjOn (D_1 x).disc.framing {p_h : StandardHandle | G.r_col x.1 ≤ ‖(p_h.1 : Euc 2)‖} :=
    fun p₁ hp₁ p₂ hp₂ hEq => swFinalGroupA5_nativeCollar_injOn h04A x.1 hp₁ hp₂
      ((hD1_fr_col x p₁ hp₁).symm.trans (hEq.trans (hD1_fr_col x p₂ hp₂)))
  have hD1_inj_in (i : Fin (swFinalGroupF_n Sel x)) :
      Set.InjOn (D_1 x).disc.core {u' : ClosedD2 | ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ ≤ a_2 i} := by
    intro u₁ hu₁ u₂ hu₂ hEq
    obtain ⟨_, hU₁, hE₁⟩ := hD1_pt_eq i u₁ hu₁; obtain ⟨_, hU₂, hE₂⟩ := hD1_pt_eq i u₂ hu₂
    have hZ := hΦch_inj (pOf i) hU₁ hU₂ (hE₁.symm.trans (hEq.trans hE₂))
    have hch : uCh (pOf i) ((k_exp x i)⁻¹ • (u₁.1 - (swFinalGroupF_puncEquiv Sel x i).1.1)) =
        uCh (pOf i) ((k_exp x i)⁻¹ • (u₂.1 - (swFinalGroupF_puncEquiv Sel x i).1.1)) := by
      ext k; fin_cases k
      · simpa using congrArg (fun z : Euc4 => z 1) hZ
      · simpa using congrArg (fun z : Euc4 => z 3) hZ
    exact Subtype.ext (sub_left_inj.mp (smul_right_injective (Euc 2) (inv_ne_zero (hk_bd x i).1.ne') (huCh_inj (pOf i) hch)))
  obtain ⟨Dx, ρ_2, hρ2, hFr, _, hCoreOut, _, hColFib, hInj⟩ :=
    swFinalGroupA5_multiPush_selfHitSafe_with_hC_inj (D_1 x)
      (fun i => (swFinalGroupF_puncEquiv Sel x i).1.1) a_2 ha2_0
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (G.hr_col x.1).1) (G.hr_col x.1).2
      (fun i => (ha2_R i).trans (hR x).2.1) ha2_sep hEcl
      ((hD1_inj_out x).mono (by intro u' hu' i; have hi := hu' i; dsimp only [a_2] at hi; linarith [(hk_bd x i).1]))
      (fun i => (hD1_inj_in i).mono fun _ h => h.2) hD1_col_inj
      (fun i => S_push (pOf i)) (fun i => Φ_push (pOf i))
      (fun i => hSpush_cl (pOf i)) (fun i => hSpush_clean (pOf i)) (fun i => hSpush_fix (pOf i))
      (fun i u' hlo hhi hmem => by
        obtain ⟨_, hU, hEq⟩ := hD1_pt_eq i u' hhi
        rw [hEq] at hmem; rcases hmem with ⟨z, ⟨hzK, hzNotHi⟩, hzEq⟩
        have hz_eq := hΦch_inj (pOf i) (s1bp_Kpush_sub_Usub hzK) hU hzEq
        apply hzNotHi; rw [hz_eq]; refine ⟨by norm_num, ?_⟩
        have hnorm_u : 3 / 160 ≤ ‖(k_exp x i)⁻¹ • (u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hk_bd x i).1.le), le_inv_mul_iff₀ (hk_bd x i).1]
          dsimp only [a_2] at hlo; linarith
        let u_ch := uCh (pOf i) ((k_exp x i)⁻¹ • (u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1))
        have hvec : WithLp.toLp 2 ![((WithLp.toLp 2 ![(0 : ℝ), swFinalGroupA4CenterZ1 Sel (pOf i) + u_ch 0, 5 / 4, u_ch 1] : Euc4) 1) -
            swFinalGroupA4CenterZ1 Sel (pOf i), ((WithLp.toLp 2 ![(0 : ℝ), swFinalGroupA4CenterZ1 Sel (pOf i) + u_ch 0, 5 / 4, u_ch 1] : Euc4) 3)] =
            u_ch := by ext k; fin_cases k <;> simp
        change 1 / 64 < ‖WithLp.toLp 2 ![_, _]‖; rw [hvec, huCh_norm]; linarith)
      (fun i u' hu' => by
        obtain ⟨_, hU, hEq⟩ := hD1_pt_eq i u' hu'.le; rw [hEq]
        exact s1bp_stage2_push_bdy_avoid (hBdy_ch (pOf i)) (hPush_idHi (pOf i)) (hPush_pos (pOf i))
          (hPush_neg (pOf i)) (fun s₁ ul hs1 hul hP hM =>
            let ⟨w, hwU, hwE, _, hw17, _⟩ := hPush_kept (pOf i) s₁ ul hs1 hul hP hM; ⟨w, hwU, hwE, hw17⟩) hU)
      (fun i => Set.disjoint_left.mpr fun y hy₁ hy₂ => by
        rcases hy₁ with ⟨_, ⟨u₁, ⟨hu1E, hu1In⟩, rfl⟩, rfl⟩
        rcases hy₂ with ⟨u₂, ⟨hu2E, hu2Out⟩, hEq⟩
        obtain ⟨_, hU₁, hE₁⟩ := hD1_pt_eq i u₁ (hu1In.trans (by linarith [ha2_0 i]))
        let p := pOf i; let c₁ := swFinalGroupA4CenterZ1 Sel p
        let u_raw : Euc 2 := (k_exp x i)⁻¹ • (u₁.1 - (swFinalGroupF_puncEquiv Sel x i).1.1)
        let u_loc : Euc 2 := uCh p u_raw
        by_cases h164 : 1 / 64 ≤ ‖u_loc‖
        · have hfix : Φ_push p ((D_1 x).disc.core u₁) = (D_1 x).disc.core u₁ := by
            rw [hE₁]; exact hPush_idHi p 0 (5 / 4) u_loc (by norm_num) h164 hU₁
          rw [hfix] at hEq
          by_cases hnear : ∃ l : Fin (swFinalGroupF_n Sel x), ‖u₂.1 - (swFinalGroupF_puncEquiv Sel x l).1.1‖ < a_2 l
          · obtain ⟨l, hl_lt⟩ := hnear
            have hli : l ≠ i := fun h => by subst h; linarith
            have hp_ne : pOf i ≠ pOf l := fun h => hli (((swFinalGroupF_puncEquiv Sel x).injective
              (Subtype.ext (by simpa [pOf] using congrArg (fun q : S2BPuncIdx Sel => q.2.1) h))).symm)
            obtain ⟨_, hU₂, hE₂⟩ := hD1_pt_eq l u₂ hl_lt.le
            exact Set.disjoint_left.mp (hΦch_pw hp_ne) ⟨_, hU₁, hE₁.symm⟩ ⟨_, hU₂, hE₂.symm.trans hEq⟩
          · push Not at hnear
            have hu1_out (l : Fin (swFinalGroupF_n Sel x)) : k_exp x l * (1 / 64 : ℝ) ≤ ‖u₁.1 - (swFinalGroupF_puncEquiv Sel x l).1.1‖ := by
              by_cases hl : l = i
              · subst hl
                have h164r : 1 / 64 ≤ ‖u_raw‖ := by rwa [show u_loc = uCh p u_raw from rfl, huCh_norm] at h164
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hk_bd x l).1.le), le_inv_mul_iff₀ (hk_bd x l).1] at h164r; linarith
              · by_contra hlt; push Not at hlt
                exact Set.disjoint_left.mp (ha2_sep hl)
                  (Metric.mem_ball.mpr (by rw [dist_eq_norm]; change ‖u₁.1 - _‖ < 2 * (k_exp x l * (3 / 80)); linarith [(hk_bd x l).1]))
                  (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith [ha2_0 i, hu1In]))
            have h12 := hD1_inj_out x hu1_out (fun l => by have hl := hnear l; dsimp only [a_2] at hl; nlinarith [(hk_bd x l).1]) hEq.symm
            subst h12; linarith [ha2_0 i]
        · push Not at h164
          have hFlGe (b : Bool) : (17 / 16 : ℝ) * (1 / 4096) ≤ ‖u_loc - swFinalGroupA3_flankOffset b‖ := by
            let b' : Bool := xor b (τ_u p)
            let j : Fin (swFinalGroupF_g Sel x) :=
              if b' then ⟨i.1, by dsimp only [swFinalGroupF_g]; omega⟩
              else ⟨i.1 + swFinalGroupF_n Sel x, by dsimp only [swFinalGroupF_g]; omega⟩
            have hj := hu1E j
            have hpj : swFinalGroupF_parent Sel x j = i := by
              cases hb' : b' <;> ext <;> simp [j, swFinalGroupF_parent, hb', i.2]
            have hbj : swFinalGroupF_isPos Sel x j = b' := by
              cases hb' : b' <;> simp [j, swFinalGroupF_isPos, hb', i.2]
            have hdiff : u_raw - swFinalGroupA3_flankOffset b' = (k_exp x i)⁻¹ • (u₁.1 - u x j) := by
              dsimp only [u_raw, u, swFinalGroupA3_germCenter]; rw [hpj, hbj, sub_add_eq_sub_sub]
              rw [smul_sub (k_exp x i)⁻¹ (u₁.1 - _) (k_exp x i • swFinalGroupA3_flankOffset b'), inv_smul_smul₀ (hk_bd x i).1.ne']
            rw [show u_loc = uCh p u_raw from rfl, huCh_flank, show xor b (τ_u p) = b' from rfl, hdiff,
              norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hk_bd x i).1.le), le_inv_mul_iff₀ (hk_bd x i).1]
            dsimp only [δ, swFinalGroupA3_germRadius] at hj; rw [hpj] at hj; linarith
          obtain ⟨w, hwU, hwEq, hw0_eq, hw17, hwSig⟩ := hPush_kept p 0 u_loc (by norm_num) h164.le
            (by simpa [swFinalGroupA3_flankOffset] using hFlGe true) (by simpa [swFinalGroupA3_flankOffset] using hFlGe false)
          have hnotHi : w 2 < 19 / 16 ∨ ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ < 1 / 64 := by
            by_contra hnot; push Not at hnot
            let u_w : Euc 2 := WithLp.toLp 2 ![w 1 - c₁, w 3]
            have hw_e : w = WithLp.toLp 2 ![w 0, c₁ + u_w 0, w 2, u_w 1] := by ext k; fin_cases k <;> simp [u_w]
            have hfix_w : Φ_push p (Φ_ch p w) = Φ_ch p w := by
              rw [hw_e]; exact hPush_idHi p (w 0) (w 2) u_w hnot.1 hnot.2 (hw_e ▸ hwU)
            have hz_eq := hΦch_inj p hU₁ hwU ((Φ_push p).toHomeomorph.injective (hwEq.trans hfix_w.symm))
            have hnu : u_w = u_loc := by
              ext k; fin_cases k
              · have h1 := congrArg (fun z : Euc4 => z 1) hz_eq; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1; dsimp only [u_w]; simp; linarith
              · have h3 := (congrArg (fun z : Euc4 => z 3) hz_eq).symm; simpa [u_w, u_loc] using h3
            have hle : 1 / 64 ≤ ‖u_w‖ := hnot.2; rw [hnu] at hle; linarith
          have hwB : |w 0| < 1 / 8 ∧ |w 2| < 43 / 32 := by
            have hu0 : |u_loc 0| ≤ 1 / 64 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u_loc 0).trans h164.le
            have hu1 : |u_loc 1| ≤ 1 / 64 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u_loc 1).trans h164.le
            rcases hPush_maps p ⟨WithLp.toLp 2 ![0, c₁ + u_loc 0, 5 / 4, u_loc 1],
              ⟨by simp, by simp; exact (abs_add_le _ _).trans_lt (by linarith [hc1_38 p]),
               by norm_num, by simp; linarith⟩, rfl⟩ with ⟨w', hw'B, hw'E⟩
            have hww' : w' = w := hΦch_inj p (s1bp_Kpush_sub_Usub ⟨hw'B.1.le, hw'B.2.1.le, hw'B.2.2.1.le, hw'B.2.2.2.le⟩) hwU
              (hw'E.trans hwEq)
            subst hww'; exact ⟨hw'B.1, hw'B.2.2.1⟩
          rw [hE₁, hwEq] at hEq
          exact hD1_away_disj_push x i u₂ hu2E hu2Out w hwU hw0_eq hwB.1 hwB.2 hw17 hwSig hnotHi
            ⟨u_loc, h164.le, hFlGe true, hFlGe false, hwEq.symm⟩ hEq)
      (fun i j hij => Set.disjoint_left.mpr fun y hy₁ hy₂ => by
        rcases hy₁ with ⟨_, ⟨u₁, ⟨_, hu1In⟩, rfl⟩, rfl⟩
        rcases hy₂ with ⟨_, ⟨u₂, ⟨_, hu2In⟩, rfl⟩, hEq⟩
        have hp_ne : pOf i ≠ pOf j := fun h => hij ((swFinalGroupF_puncEquiv Sel x).injective
          (Subtype.ext (by simpa [pOf] using congrArg (fun q : S2BPuncIdx Sel => q.2.1) h)))
        obtain ⟨hu1_le, _, hE₁⟩ := hD1_pt_eq i u₁ (hu1In.trans (by linarith [ha2_0 i]))
        obtain ⟨hu2_le, _, hE₂⟩ := hD1_pt_eq j u₂ (hu2In.trans (by linarith [ha2_0 j]))
        have hInB (q : S2BPuncIdx Sel) (ul : Euc 2) (hul : ‖ul‖ ≤ 3 / 80) :
            Φ_push q (Φ_ch q (WithLp.toLp 2 ![0, swFinalGroupA4CenterZ1 Sel q + ul 0, 5 / 4, ul 1])) ∈ Φ_ch q '' swFinalGroupA4Usub := by
          have hu0 : |ul 0| ≤ 3 / 80 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ul 0).trans hul
          have hu1 : |ul 1| ≤ 3 / 80 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ul 1).trans hul
          exact Set.image_mono (by exact fun _ h => s1bp_Kpush_sub_Usub ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩)
            (hPush_maps q ⟨_, ⟨by simp, by simp; exact (abs_add_le _ _).trans_lt (by linarith [hc1_38 q]),
              by norm_num, by simp; linarith⟩, rfl⟩)
        have h1 : Φ_push (pOf i) ((D_1 x).disc.core u₁) ∈ Φ_ch (pOf i) '' swFinalGroupA4Usub := by
          rw [hE₁]; exact hInB (pOf i) _ hu1_le
        have h2 : Φ_push (pOf i) ((D_1 x).disc.core u₁) ∈ Φ_ch (pOf j) '' swFinalGroupA4Usub := by
          rw [← hEq, hE₂]; exact hInB (pOf j) _ hu2_le
        exact Set.disjoint_left.mp (hΦch_pw hp_ne) h1 h2)
      (fun _ => 1) (fun _ => zero_lt_one)
  refine ⟨Dx, ρ_2, fun i => ⟨(hρ2 i).1, (hρ2 i).2.1⟩, hFr, hCoreOut, fun p_h hcol => ?_, hInj⟩
  obtain ⟨v', hv'⟩ := hColFib p_h hcol; exact ⟨v', hv'.trans (hD1_fr_col x (p_h.1, v') hcol)⟩

end Stage2CorePush

#print axioms Poincare4DModern.Core.s1bp_stage2_corePush

end Poincare4DModern.Core
