/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushA_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0_SelfHitSafeMultiReplace4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_14_FullDockGermExpansion4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Slice B1: Radial Germ Expansion & Stage-1 Flat-Expand (`SwFinal_99B_Step1BaseCapPushB1_4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushB1_4D`)

Unified 2-Stage Step 1 engine (Slice 1 of 2, strictly `≤ 30 KiB`, zero `SwFinal_99B` dependency):
1. **`swFinal99B_step1_expand_regular_dock_radial`**: radial version of `cdxSolV3B_expand_regular_dock`
   preserving every linear subspace through `0` (`∀ z ∈ closedBall 0 R, ∃ c > 0, Φ (F z) = F (c • z)`).
2. **`swFinal99B_step1_stage1_flatExpand_allPosBranches`**: Stage 1 (`G.C → D_1`, WITHOUT `Φ_push`),
   combining concrete `(Φ_pre, Φ_flat)` + radial expansion to `r₁ = 3/80 + 1/8192 < 3/64` at `z₂₀ = 5/4`
   on ANY regular chart family `Φ_ch` (compatible with both `Φ_sub' = Φ_sub ∘ Ψ_Σ` and `Φ_sub`),
   automatically closing `hPush_bdy` via `S_1 ⊥ ∂(G.C x.1)` and exporting `D_1, k_exp, Φ_exp, scale`.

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

section RadialExpandAndStage1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Radial contraction on `closedBall 0 r` supported in `ball 0 R`, preserving every ray from `0`. -/
private theorem s1bp_supported_dock_contraction_radial {r R ε : ℝ}
    (hr : 0 < r) (hrR : r < R) (hε : 0 < ε) :
    ∃ (a : ℝ) (ψ : SmoothEucDiffeo 4),
      0 < a ∧ a ≤ 1 ∧ a * r < ε ∧
      (∀ z, R ≤ ‖z‖ → ψ.toEquiv z = z) ∧
      (∀ z, ‖z‖ ≤ r → ψ.toEquiv z = a • z) ∧
      (∀ z, ‖z‖ ≤ a * r → ψ.toEquiv.symm z = a⁻¹ • z) ∧
      (∀ z, ∃ c : ℝ, 0 < c ∧ ψ.toEquiv z = c • z) := by
  classical
  let β : ContDiffBump (0 : Euc4) := ⟨r, R, hr, hrR⟩
  let w : Euc4 → Euc4 := fun z => -(β z) • z
  have hcd : ContDiff ℝ ∞ w := β.contDiff.neg.smul contDiff_id
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Euc4) R).exists_bound_of_continuousOn
    (hcd.continuous_fderiv (by simp)).continuousOn
  let C : ℝ := max 1 B
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hbound (z : Euc4) : ‖fderiv ℝ w z‖ ≤ C := by
    by_cases hz : ‖z‖ ≤ R
    · exact (hB z (mem_closedBall_zero_iff.mpr hz)).trans (le_max_right _ _)
    · have he : w =ᶠ[𝓝 z] (fun _ => (0 : Euc4)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hz)] with x hx
        have hb : β x = 0 := β.zero_of_le_dist (by simpa [dist_zero_right] using hx.le)
        simp [w, hb]
      rw [he.fderiv_eq, fderiv_fun_const]; simpa using hC.le
  let t : ℝ := 1 / (4 * C)
  have ht : 0 < t := by positivity
  have ht1 : t < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith [le_max_left (1 : ℝ) B])
  let s := 1 - t
  have hs : 0 < s := sub_pos.mpr ht1
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hd : ∀ z, ‖fderiv ℝ (fun x => t • w x) z‖ ≤ 1 / 2 := fun z => by
    rw [fderiv_fun_const_smul (hcd.differentiable (by simp) z), norm_smul, Real.norm_of_nonneg ht.le]
    calc t * ‖fderiv ℝ w z‖ ≤ t * C := mul_le_mul_of_nonneg_left (hbound z) ht.le
      _ = 1 / 4 := by dsimp [t]; field_simp
      _ ≤ 1 / 2 := by norm_num
  let φ := banachContractionDiffeoEuc (fun x => t • w x) (hcd.const_smul t) hd
  have hφ (z : Euc4) : φ.toEquiv z = (1 - t * β z) • z := by
    change z + t • (-(β z) • z) = _
    rw [smul_smul]; calc z + (t * -(β z)) • z = (1 : ℝ) • z + (t * -(β z)) • z := by rw [one_smul]
      _ = (1 - t * β z) • z := by rw [← add_smul]; congr 1; ring
  have hfix (z : Euc4) (hz : R ≤ ‖z‖) : φ.toEquiv z = z := by
    rw [hφ, β.zero_of_le_dist (by simpa [dist_zero_right] using hz), mul_zero, sub_zero, one_smul]
  have hlin (z : Euc4) (hz : ‖z‖ ≤ r) : φ.toEquiv z = s • z := by
    rw [hφ, β.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz), mul_one]
  have hnorm (z : Euc4) : ‖φ.toEquiv z‖ ≤ ‖z‖ := by
    rw [hφ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [β.nonneg (x := z), β.le_one (x := z)])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [β.nonneg (x := z)])
  have hrad (z : Euc4) : ∃ c : ℝ, 0 < c ∧ φ.toEquiv z = c • z :=
    ⟨1 - t * β z, by nlinarith [β.nonneg (x := z), β.le_one (x := z)], hφ z⟩
  have hΨ (n : ℕ) : ∃ Ψ : SmoothEucDiffeo 4,
      (∀ z : Euc4, R ≤ ‖z‖ → Ψ.toEquiv z = z) ∧
      (∀ z : Euc4, ‖z‖ ≤ r → Ψ.toEquiv z = s ^ n • z) ∧
      (∀ z : Euc4, ‖Ψ.toEquiv z‖ ≤ ‖z‖) ∧
      (∀ z : Euc4, ∃ c : ℝ, 0 < c ∧ Ψ.toEquiv z = c • z) := by
    induction n with
    | zero => exact ⟨SmoothEucDiffeo.refl 4, fun _ _ => rfl,
        fun z _ => by simp [SmoothEucDiffeo.refl], fun _ => le_rfl,
        fun z => ⟨1, zero_lt_one, by simp [SmoothEucDiffeo.refl]⟩⟩
    | succ n ih =>
      obtain ⟨Ψ, hout, hin, hN, hR_rad⟩ := ih
      refine ⟨Ψ.trans φ, fun z hz => by change φ.toEquiv (Ψ.toEquiv z) = z; rw [hout z hz, hfix z hz],
        fun z hz => by
          change φ.toEquiv (Ψ.toEquiv z) = _; rw [hlin _ ((hN z).trans hz), hin z hz, smul_smul, pow_succ, mul_comm],
        fun z => (hnorm (Ψ.toEquiv z)).trans (hN z),
        fun z => by
          obtain ⟨c₁, hc₁, h1⟩ := hR_rad z; obtain ⟨c₂, hc₂, h2⟩ := hrad (Ψ.toEquiv z)
          exact ⟨c₂ * c₁, mul_pos hc₂ hc₁, by change φ.toEquiv (Ψ.toEquiv z) = _; rw [h2, h1, smul_smul]⟩⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hr) hs1
  let a := s ^ n
  have ha : 0 < a := pow_pos hs _
  obtain ⟨Ψ, hout, hin, _, hR_rad⟩ := hΨ n
  refine ⟨a, Ψ, ha, pow_le_one₀ hs.le hs1.le, (lt_div_iff₀ hr).mp hn, hout, hin, ?_, hR_rad⟩
  intro z hz
  have hza : ‖a⁻¹ • z‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_le_iff₀ ha]; simpa [mul_comm] using hz
  apply Ψ.toEquiv.injective; rw [Ψ.toEquiv.apply_symm_apply, hin _ hza]
  change z = a • a⁻¹ • z; rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]

omit [SecondCountableTopology M] in
/-- **Theorem 1 (`swFinal99B_step1_expand_regular_dock_radial`)**:
Radial version of `cdxSolV3B_expand_regular_dock`, also exporting `∀ z ∈ closedBall 0 R, ∃ c > 0, Φ (F z) = F (c • z)`. -/
theorem swFinal99B_step1_expand_regular_dock_radial
    {U : Set Euc4} {F : Euc4 → M} (hU : IsOpen U)
    (hcd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U)
    (hbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hinj : Set.InjOn F U)
    {r R ε : ℝ} (hr : 0 < r) (hrR : r < R) (hε : 0 < ε)
    (hRoom : Metric.closedBall (0 : Euc4) R ⊆ U) :
    ∃ (a : ℝ) (Φ : SmoothDiffeo4D M),
      0 < a ∧ a ≤ 1 ∧ a * r < ε ∧
      (∀ z ∈ Metric.closedBall (0 : Euc4) r, Φ (F (a • z)) = F z) ∧
      (∀ x ∉ F '' Metric.ball (0 : Euc4) R, Φ x = x) ∧
      MapsTo Φ (F '' Metric.ball (0 : Euc4) R) (F '' Metric.ball (0 : Euc4) R) ∧
      (∀ z ∈ Metric.closedBall (0 : Euc4) R, ∃ c : ℝ, 0 < c ∧ Φ (F z) = F (c • z)) := by
  obtain ⟨a, ψ, ha, ha1, has, hfix, _, hinv, hrad⟩ := s1bp_supported_dock_contraction_radial hr hrR hε
  have hfix' : ∀ z ∉ Metric.ball (0 : Euc4) R, ψ.symm.toEquiv z = z := fun z hz =>
    ψ.toEquiv.symm_apply_eq.mpr (hfix z (le_of_not_gt fun h => hz (mem_ball_zero_iff.mpr h))).symm
  obtain ⟨Φ, hΦ, hout, hmap⟩ := exists_smoothDiffeo4D_of_compact_supported
    hU isOpen_ball (isCompact_closedBall _ _) ball_subset_closedBall hRoom hcd hbij hinj ψ.symm hfix'
  refine ⟨a, Φ, ha, ha1, has, ?_, hout, hmap, ?_⟩
  · intro z hz
    have hnorm' : ‖a • z‖ ≤ a * r := by
      rw [norm_smul, Real.norm_of_nonneg ha.le]; exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) ha.le
    have hmem : a • z ∈ Metric.closedBall (0 : Euc4) R := mem_closedBall_zero_iff.mpr
      (hnorm'.trans ((mul_le_of_le_one_left hr.le ha1).trans hrR.le))
    rw [hΦ (a • z) hmem]; change F (ψ.toEquiv.symm (a • z)) = F z
    rw [hinv (a • z) hnorm', smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  · intro z hz
    obtain ⟨c, hc, hce⟩ := hrad (ψ.toEquiv.symm z)
    have hinv_eq : ψ.toEquiv.symm z = c⁻¹ • z :=
      (eq_inv_smul_iff₀ hc.ne').mpr (by rw [← hce]; exact ψ.toEquiv.apply_symm_apply z)
    exact ⟨c⁻¹, inv_pos.mpr hc, by rw [hΦ z hz]; change F (ψ.toEquiv.symm z) = _; rw [hinv_eq]⟩

variable {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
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

/-- **Theorem 2 (`swFinal99B_step1_stage1_flatExpand_allPosBranches`)**:
Unified Stage 1 (`G.C → D_1`, WITHOUT `Φ_push`), combining concrete `(Φ_pre, Φ_flat)` + radial expansion
to `r₁ = 3/80 + 1/8192 < 3/64` at `z₂₀ = 5/4` on ANY regular chart family `Φ_ch`, automatically closing
`hPush_bdy` via `S_1 ⊥ ∂(G.C x.1)` and exporting `D_1, k_exp, Φ_exp, scale`. -/
theorem swFinal99B_step1_stage1_flatExpand_allPosBranches
    {Sel : Extra05EPunctureSelection G}
    (R_src : SwFinalGroupFPosIdx Sel → ℝ)
    (a : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
    (hR : ∀ x, 0 < R_src x ∧ R_src x < G.r_col x.1 ∧ R_src x < 1)
    (ha0 : ∀ x i, 0 < a x i)
    (ha_R : ∀ x i, ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a x i < R_src x)
    (ha_sep : ∀ x, Pairwise fun i j : Fin (swFinalGroupF_n Sel x) =>
      Disjoint (Metric.ball (swFinalGroupF_puncEquiv Sel x i).1.1 (2 * a x i))
        (Metric.ball (swFinalGroupF_puncEquiv Sel x j).1.1 (2 * a x j)))
    (Φ_ch : S2BPuncIdx Sel → Euc4 → M)
    (hΦch_cd : ∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_ch p) swFinalGroupA4Usub)
    (hΦch_bij : ∀ p, ∀ z ∈ swFinalGroupA4Usub,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_ch p z) ∘ Φ_ch p) z))
    (hΦch_inj : ∀ p, Set.InjOn (Φ_ch p) swFinalGroupA4Usub)
    (hΦch_cleanK : ∀ p, Disjoint (Φ_ch p '' swFinalGroupA4Usub) (stage3WhitneyObstacle P Qv.Q.S.F'))
    (Φ_pre Φ_flat : S2BPuncIdx Sel → SmoothDiffeo4D M) (S_pre : S2BPuncIdx Sel → Set M)
    (σ_n : S2BPuncIdx Sel → Bool) (d_germ : S2BPuncIdx Sel → ℝ)
    (hSpre_cl : ∀ p, IsClosed (S_pre p))
    (hSpre_cleanK : ∀ p, Disjoint (S_pre p) (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hSpre_fix : ∀ p y, y ∉ S_pre p → Φ_pre p y = y)
    (hd0 : ∀ p, 0 < d_germ p)
    (hFlat_out : ∀ p y,
      let L_fr : Euc4 → Euc4 := fun z => WithLp.toLp 2 ![z 2, swFinalGroupA4CenterZ1 Sel p + z 0, 5 / 4 + (1 / 512 : ℝ) * z 3, z 1]
      y ∉ (Φ_ch p ∘ L_fr) '' Metric.ball (0 : Euc4) (3 / 64) → Φ_flat p y = y)
    (hFlat_germ : ∀ p, ∀ z ∈ Metric.ball (0 : Euc4) (d_germ p),
      let L_fr : Euc4 → Euc4 := fun z => WithLp.toLp 2 ![z 2, swFinalGroupA4CenterZ1 Sel p + z 0, 5 / 4 + (1 / 512 : ℝ) * z 3, z 1]
      ((Φ_pre p).trans (Φ_flat p)) ((G.C p.1).disc.extMap (euc2ProdToEuc4 (p.2.1.1, 0) + z)) =
        (Φ_ch p ∘ L_fr) (cdxAstraV3B_normalFlip (σ_n p) z))
    (hAnn_1 : ∀ (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
      let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      let L_fr : Euc4 → Euc4 := fun z => WithLp.toLp 2 ![z 2, swFinalGroupA4CenterZ1 Sel p + z 0, 5 / 4 + (1 / 512 : ℝ) * z 3, z 1]
      a x i / 2 ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ →
      ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ ≤ a x i →
      (G.C x.1).disc.core u' ∉ S_pre p ∪ (Φ_ch p ∘ L_fr) '' Metric.closedBall (0 : Euc4) (3 / 64))
    (hSpre_bdy : ∀ p, Disjoint (S_pre p) (Set.range (extra05E_sub25_parBdry p.1).map))
    (hFfr_bdy : ∀ p,
      let L_fr : Euc4 → Euc4 := fun z => WithLp.toLp 2 ![z 2, swFinalGroupA4CenterZ1 Sel p + z 0, 5 / 4 + (1 / 512 : ℝ) * z 3, z 1]
      Disjoint ((Φ_ch p ∘ L_fr) '' Metric.closedBall (0 : Euc4) (3 / 64))
        (Set.range (extra05E_sub25_parBdry p.1).map)) :
    let L_fr (p : S2BPuncIdx Sel) : Euc4 → Euc4 :=
      fun z => WithLp.toLp 2 ![z 2, swFinalGroupA4CenterZ1 Sel p + z 0, 5 / 4 + (1 / 512 : ℝ) * z 3, z 1]
    ∃ (D_1 : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
      (k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
      (Φ_exp : S2BPuncIdx Sel → SmoothDiffeo4D M) (scale : S2BPuncIdx Sel → ℝ),
      (∀ x i, 0 < k_exp x i ∧ k_exp x i ≤ 1 ∧ k_exp x i * (3 / 80 : ℝ) < a x i / 2) ∧
      (∀ p, 0 < scale p ∧ scale p ≤ 1 / 8192) ∧
      (∀ p, ∀ z ∈ Metric.closedBall (0 : Euc4) (3 / 64), ∃ c : ℝ, 0 < c ∧ Φ_exp p (Φ_ch p (L_fr p z)) = Φ_ch p (L_fr p (c • z))) ∧
      (∀ p y, y ∉ (Φ_ch p ∘ L_fr p) '' Metric.ball (0 : Euc4) (3 / 64) → Φ_exp p y = y) ∧
      (∀ x (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
        let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
        ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ < a x i →
        (D_1 x).disc.core u' = Φ_exp p (Φ_flat p (Φ_pre p ((G.C x.1).disc.core u')))) ∧
      (∀ x (u' : ClosedD2), (∀ i, a x i ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) →
        (D_1 x).disc.core u' = (G.C x.1).disc.core u') ∧
      (∀ x (p_h : StandardHandle), G.r_col x.1 ≤ ‖p_h.1.1‖ →
        (D_1 x).disc.framing p_h = (G.C x.1).disc.framing p_h) ∧
      (∀ x (i : Fin (swFinalGroupF_n Sel x)) (u_loc : Euc 2) (v : ClosedD2), ‖u_loc‖ ≤ 3 / 80 →
        let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
        let s_sig : ℝ := if σ_n p then 1 else -1
        (D_1 x).disc.extMap (euc2ProdToEuc4 ((swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc, v.1)) =
          Φ_ch p (WithLp.toLp 2 ![scale p * v.1 0,
            swFinalGroupA4CenterZ1 Sel p + u_loc 0,
            5 / 4 - s_sig * ((1 / 512 : ℝ) * scale p) * v.1 1, u_loc 1])) := by
  classical
  intro L_fr
  have hU_open : IsOpen swFinalGroupA4Usub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  let U_fr : Set Euc4 := Metric.ball (0 : Euc4) (1 / 16)
  have hc1_bd (p : S2BPuncIdx Sel) : |swFinalGroupA4CenterZ1 Sel p| ≤ 57 / 200 := by
    unfold swFinalGroupA4CenterZ1; split_ifs <;> norm_num
  let F_fr (p : S2BPuncIdx Sel) : Euc4 → M := Φ_ch p ∘ L_fr p
  have hFfr_props (p : S2BPuncIdx Sel) :
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_fr p) U_fr ∧
      (∀ z ∈ U_fr, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_fr p z) ∘ F_fr p) z)) ∧
      Set.InjOn (F_fr p) U_fr ∧ MapsTo (L_fr p) U_fr swFinalGroupA4Usub := by
    obtain ⟨hLcd, hLbij, hLinj, hLmap⟩ := swFinal99B_step1_frontChart_props (hc1_bd p) (by norm_num : (9 / 8 : ℝ) ≤ 5 / 4) le_rfl
    refine ⟨(hΦch_cd p).comp hLcd.contMDiff.contMDiffOn hLmap, fun z hz => ?_,
      fun z₁ hz₁ z₂ hz₂ hEq => hLinj (hΦch_inj p (hLmap hz₁) (hLmap hz₂) hEq), hLmap⟩
    let e := chartAt Euc4 (F_fr p z)
    have hD1 : DifferentiableAt ℝ (e ∘ Φ_ch p) (L_fr p z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (L_fr p z)
          ((hΦch_cd p).contMDiffAt (hU_open.mem_nhds (hLmap hz))))).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((e ∘ Φ_ch p) ∘ L_fr p) z)
    rw [fderiv_comp z hD1 (hLcd.differentiable (by simp) z)]
    exact (hΦch_bij p (L_fr p z) (hLmap hz)).comp (hLbij z)
  have hRoom_fr : Metric.closedBall (0 : Euc4) (3 / 64) ⊆ U_fr := Metric.closedBall_subset_ball (by norm_num)
  let aP (p : S2BPuncIdx Sel) : ℝ :=
    let x : SwFinalGroupFPosIdx Sel := ⟨p.1, Finset.ne_empty_of_mem p.2.2⟩
    a x ((swFinalGroupF_puncEquiv Sel x).symm p.2)
  have haP0 (p : S2BPuncIdx Sel) : 0 < aP p :=
    ha0 ⟨p.1, Finset.ne_empty_of_mem p.2.2⟩ ((swFinalGroupF_puncEquiv Sel ⟨p.1, Finset.ne_empty_of_mem p.2.2⟩).symm p.2)
  have hExpEx (p : S2BPuncIdx Sel) :=
    swFinal99B_step1_expand_regular_dock_radial Metric.isOpen_ball (hFfr_props p).1 (hFfr_props p).2.1
      (hFfr_props p).2.2.1 (by norm_num : (0 : ℝ) < 3 / 80 + 1 / 8192)
      (by norm_num : (3 / 80 + 1 / 8192 : ℝ) < 3 / 64) (lt_min (hd0 p) (half_pos (haP0 p))) hRoom_fr
  choose k_p Φ_exp hkp0 hkp1 hkp_sm hExp_eq hExp_out _ hExp_rad using hExpEx
  let Φ_1P (p : S2BPuncIdx Sel) : SmoothDiffeo4D M := (Φ_pre p).trans ((Φ_flat p).trans (Φ_exp p))
  let S_1P (p : S2BPuncIdx Sel) : Set M := S_pre p ∪ F_fr p '' Metric.closedBall (0 : Euc4) (3 / 64)
  have hS1_cl (p : S2BPuncIdx Sel) : IsClosed (S_1P p) :=
    (hSpre_cl p).union (((isCompact_closedBall (0 : Euc4) (3 / 64)).image_of_continuousOn
      ((hFfr_props p).1.continuousOn.mono hRoom_fr)).isClosed)
  have hS1_clean (p : S2BPuncIdx Sel) : Disjoint (S_1P p) (stage3WhitneyObstacle P Qv.Q.S.F') :=
    (hSpre_cleanK p).union_left ((hΦch_cleanK p).mono_left (by
      rintro _ ⟨z, hz, rfl⟩; exact ⟨L_fr p z, (hFfr_props p).2.2.2 (hRoom_fr hz), rfl⟩))
  have hS1_bdy (p : S2BPuncIdx Sel) : Disjoint (S_1P p) (Set.range (extra05E_sub25_parBdry p.1).map) :=
    (hSpre_bdy p).union_left (hFfr_bdy p)
  have hS1_fix (p : S2BPuncIdx Sel) (y : M) (hy : y ∉ S_1P p) : Φ_1P p y = y := by
    change Φ_exp p (Φ_flat p (Φ_pre p y)) = y
    rw [hSpre_fix p y (fun h => hy (Or.inl h)),
      hFlat_out p y (fun h => hy (Or.inr (Set.image_mono Metric.ball_subset_closedBall h))),
      hExp_out p y (fun h => hy (Or.inr (Set.image_mono Metric.ball_subset_closedBall h)))]
  let pOf (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) : S2BPuncIdx Sel :=
    ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
  let k_exp (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) : ℝ := k_p (pOf x i)
  have hk_sm (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) :
      k_exp x i * (3 / 80 : ℝ) < a x i / 2 := by
    have h1 := (hkp_sm (pOf x i)).trans_le (min_le_right _ _)
    have hEq : aP (pOf x i) = a x i := by dsimp only [aP, pOf]; simp
    change k_p (pOf x i) * (3 / 80 + 1 / 8192 : ℝ) < aP (pOf x i) / 2 at h1
    rw [hEq] at h1; nlinarith [hkp0 (pOf x i)]
  have hOne (x : SwFinalGroupFPosIdx Sel) :=
    swFinalGroupA0_source_local_fullFrame_push_selfHitSafe (G.C x.1)
      (fun i => (swFinalGroupF_puncEquiv Sel x i).1.1) (a x) (ha0 x)
      (fun i u' hu => mem_ball_zero_iff.mpr (by
        have htri := norm_add_le (u' - (swFinalGroupF_puncEquiv Sel x i).1.1) (swFinalGroupF_puncEquiv Sel x i).1.1
        rw [sub_add_cancel] at htri; rw [Metric.mem_ball, dist_eq_norm] at hu; linarith [ha_R x i, (hR x).2.2]))
      (ha_sep x) (fun i => S_1P (pOf x i)) (fun i => Φ_1P (pOf x i))
      (fun i => hS1_cl (pOf x i)) (fun i => hS1_clean (pOf x i))
      (fun i => hS1_fix (pOf x i)) (hAnn_1 x)
      (fun i u' hu hmem => by
        have hlt1 : ‖u'.1‖ < 1 := by
          have htri := norm_add_le (u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1) (swFinalGroupF_puncEquiv Sel x i).1.1
          rw [sub_add_cancel] at htri; linarith [ha_R x i, (hR x).2.2, ha0 x i]
        have hfix_b : Φ_1P (pOf x i) (Φ_1P (pOf x i) ((G.C x.1).disc.core u')) =
            Φ_1P (pOf x i) ((G.C x.1).disc.core u') :=
          hS1_fix (pOf x i) _ (Set.disjoint_right.mp (hS1_bdy (pOf x i)) hmem)
        have heq_pt : Φ_1P (pOf x i) ((G.C x.1).disc.core u') = (G.C x.1).disc.core u' :=
          (Φ_1P (pOf x i)).toHomeomorph.injective hfix_b
        exact Set.disjoint_left.mp (G.C x.1).open_disj_bdy
          ⟨(u', ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hlt1, rfl⟩ (heq_pt ▸ hmem))
      (fun i => k_exp x i / 8192) (fun i => div_pos (hkp0 (pOf x i)) (by norm_num))
  choose D_1 ρ_1 _ hρ1 _ hD1_fr_in _ hD1_core_in hD1_core_out hD1_fr_far _ using hOne
  let scale (p : S2BPuncIdx Sel) : ℝ :=
    let x : SwFinalGroupFPosIdx Sel := ⟨p.1, Finset.ne_empty_of_mem p.2.2⟩
    ρ_1 x ((swFinalGroupF_puncEquiv Sel x).symm p.2) / k_exp x ((swFinalGroupF_puncEquiv Sel x).symm p.2)
  have hscale_bd (p : S2BPuncIdx Sel) : 0 < scale p ∧ scale p ≤ 1 / 8192 := by
    let x : SwFinalGroupFPosIdx Sel := ⟨p.1, Finset.ne_empty_of_mem p.2.2⟩
    let i := (swFinalGroupF_puncEquiv Sel x).symm p.2
    exact ⟨div_pos (hρ1 x i).1 (hkp0 (pOf x i)), (div_le_iff₀ (hkp0 (pOf x i))).mpr (by linarith [(hρ1 x i).2.2])⟩
  refine ⟨D_1, k_exp, Φ_exp, scale,
    fun x i => ⟨hkp0 (pOf x i), hkp1 (pOf x i), hk_sm x i⟩,
    hscale_bd, hExp_rad, hExp_out, hD1_core_in, hD1_core_out, ?_, ?_⟩
  · intro x p_h hcol
    refine hD1_fr_far x p_h fun i => ?_
    have htri := norm_add_le (p_h.1.1 - (swFinalGroupF_puncEquiv Sel x i).1.1) (swFinalGroupF_puncEquiv Sel x i).1.1
    rw [sub_add_cancel] at htri; linarith [ha_R x i, (hR x).2.1]
  · intro x i u_loc v hu_loc p s_sig
    have hk0 : 0 < k_exp x i := hkp0 p
    have hdist : ‖((swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc) -
        (swFinalGroupF_puncEquiv Sel x i).1.1‖ < a x i := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hk0.le]; nlinarith [hk_sm x i, ha0 x i]
    have hu_in : (swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      have htri := norm_add_le (swFinalGroupF_puncEquiv Sel x i).1.1 (k_exp x i • u_loc)
      rw [norm_smul, Real.norm_of_nonneg hk0.le] at htri; nlinarith [ha_R x i, (hR x).2.2, hk_sm x i, ha0 x i, hu_loc, hk0]
    let pH : StandardHandle := (⟨(swFinalGroupF_puncEquiv Sel x i).1.1 + k_exp x i • u_loc, hu_in⟩, v)
    change (D_1 x).disc.extMap (handleToEuc4 pH) = _
    rw [(D_1 x).disc.extMap_eq, hD1_fr_in x i pH hdist]
    have hρ_eq : ρ_1 x i = k_exp x i * scale p := by
      have hsc : scale p = ρ_1 x i / k_exp x i := by dsimp only [scale, p, pOf]; simp
      rw [hsc]; field_simp [hk0.ne']
    let w_loc : Euc4 := euc2ProdToEuc4 (u_loc, scale p • v.1)
    have hw_norm : ‖w_loc‖ ≤ 3 / 80 + 1 / 8192 := by
      have hsq : ‖w_loc‖ ^ 2 = ‖u_loc‖ ^ 2 + ‖scale p • v.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]; simp [w_loc, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
      have hv1 : ‖scale p • v.1‖ ≤ 1 / 8192 := by
        rw [norm_smul, Real.norm_of_nonneg (hscale_bd p).1.le]
        exact (mul_le_of_le_one_right (hscale_bd p).1.le (mem_closedBall_zero_iff.mp v.2)).trans (hscale_bd p).2
      nlinarith [norm_nonneg w_loc, norm_nonneg u_loc, norm_nonneg (scale p • v.1)]
    have hkw_lt : ‖k_exp x i • w_loc‖ < d_germ p := by
      rw [norm_smul, Real.norm_of_nonneg hk0.le]
      exact (mul_le_mul_of_nonneg_left hw_norm hk0.le).trans_lt ((hkp_sm p).trans_le (min_le_left _ _))
    have harg : euc2ProdToEuc4 (pH.1.1, ρ_1 x i • pH.2.1) = euc2ProdToEuc4 (p.2.1.1, 0) + k_exp x i • w_loc := by
      ext k; fin_cases k <;> simp [pH, p, w_loc, hρ_eq, euc2ProdToEuc4, mul_assoc]
    have hflip_smul : cdxAstraV3B_normalFlip (σ_n p) (k_exp x i • w_loc) =
        k_exp x i • cdxAstraV3B_normalFlip (σ_n p) w_loc := by
      ext k; fin_cases k <;> cases σ_n p <;> simp [cdxAstraV3B_normalFlip, cdxAstraV3B_coordinateFlip]
    have hflip_norm : ‖cdxAstraV3B_normalFlip (σ_n p) w_loc‖ = ‖w_loc‖ := by
      have hsq : ‖cdxAstraV3B_normalFlip (σ_n p) w_loc‖ ^ 2 = ‖w_loc‖ ^ 2 := by
        rw [show cdxAstraV3B_normalFlip (σ_n p) w_loc = euc2ProdToEuc4 (u_loc, swRSpliceReflY2D (!σ_n p) (scale p • v.1)) from
          s1bp_normalFlip_euc2Prod (σ_n p) u_loc (scale p • v.1)]
        have hr := swRSpliceReflY2D_apply (!σ_n p) v.1
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
        simp [w_loc, euc2ProdToEuc4, mkEuc4, Real.norm_eq_abs, sq_abs, hr.1, hr.2, mul_pow]
      nlinarith [norm_nonneg (cdxAstraV3B_normalFlip (σ_n p) w_loc), norm_nonneg w_loc]
    change Φ_exp p (((Φ_pre p).trans (Φ_flat p)) ((G.C p.1).disc.extMap (euc2ProdToEuc4 (pH.1.1, ρ_1 x i • pH.2.1)))) = _
    rw [harg, hFlat_germ p (k_exp x i • w_loc) (mem_ball_zero_iff.mpr hkw_lt), hflip_smul,
      hExp_eq p (cdxAstraV3B_normalFlip (σ_n p) w_loc) (mem_closedBall_zero_iff.mpr (hflip_norm.le.trans hw_norm))]
    dsimp only [F_fr, Function.comp_apply, w_loc]
    rw [s1bp_normalFlip_euc2Prod (σ_n p) u_loc (scale p • v.1)]
    congr 1; ext k; fin_cases k
    · change (swRSpliceReflY2D (!σ_n p) (scale p • v.1)) 0 = scale p * v.1 0
      rw [(swRSpliceReflY2D_apply (!σ_n p) _).1]; rfl
    · rfl
    · change 5 / 4 + (1 / 512 : ℝ) * (swRSpliceReflY2D (!σ_n p) (scale p • v.1)) 1 = _
      rw [(swRSpliceReflY2D_apply (!σ_n p) _).2]
      dsimp only [s_sig]
      cases σ_n p <;> simp <;> ring
    · rfl

end RadialExpandAndStage1

#print axioms Poincare4DModern.Core.swFinal99B_step1_expand_regular_dock_radial
#print axioms Poincare4DModern.Core.swFinal99B_step1_stage1_flatExpand_allPosBranches

end Poincare4DModern.Core
