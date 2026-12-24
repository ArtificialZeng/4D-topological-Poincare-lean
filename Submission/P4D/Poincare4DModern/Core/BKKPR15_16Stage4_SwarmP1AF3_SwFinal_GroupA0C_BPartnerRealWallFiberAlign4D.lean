/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C2_MultiPatchAndShiftedChart4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_98B_V3BInteriorWallContract4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Group A0C: Localized Exact-Exterior B-Partner Real-Wall Normal-Bundle Alignment
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C_BPartnerRealWallFiberAlign4D`)

Compact (`≤ 24 KB`) top-level slice of `SwFinal_GroupA0C` wiring pure-2D-core shifted real-wall
chart agreement into frozen `SwFinal_98B.swFinal98B_v3bBaseWall_of_realWallChartPatches` and
`SwFinal_98B.swFinal98B_instAPack_of_U_base_req` while preserving `C.disc.core`, `#9 hC_inj`,
`#10 hC_punc_lower`, `#17 hRim_in`, outer collars, and open-room containment.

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

section SwFinal98BRealWallAlign

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

private lemma swFinalA0C_fst3 (a b : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).1 = a
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swFinalA0C_snd3 (a b : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).2 = b
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

/-- Pure data record for per-branch shifted real-wall patches (lightweight, zero `Prop` elaboration cost). -/
structure SwFinalA0CWallPatchData (κ : Type) where
  m : ℕ
  w : Fin m → Euc 2
  r_bad : Fin m → ℝ
  R_mid : Fin m → ℝ
  R_out : Fin m → ℝ
  R_bad : Fin m → ℝ
  l_of : Fin m → κ
  θ_of : Fin m → ℝ
  θ₀_of : Fin m → ℝ
  e_of : Fin m → ℝ
  ε_n : Fin m → ℝ
  r_n : Fin m → ℝ
  ru_of : Fin m → Euc 2 → ℝ
  ww_of : Fin m → Euc 2 → ℝ
  g₀_of : Fin m → Euc 2 → ℝ
  g₁_of : Fin m → Euc 2 → ℝ

/-- Geometric regularity, core-agreement, convexity, and exterior-clearance proof predicate for `SwFinalA0CWallPatchData`. -/
structure SwFinalA0CWallPatchSpec
    {L : Set M} {b : FramedDiskBoundary M L} (C : SmoothCap4D b)
    {g : ℕ} (R_src : ℝ) (u_p : Fin g → Euc 2) (δ ε_p : Fin g → ℝ)
    (D : SwFinalA0CWallPatchData Qv.Q.S.κ) : Prop where
  hr0 : ∀ i, 0 < D.r_bad i
  hrM : ∀ i, D.r_bad i < D.R_mid i
  hMo : ∀ i, D.R_mid i < D.R_out i
  hoB : ∀ i, D.R_out i < D.R_bad i
  hw_in : ∀ i, ‖D.w i‖ + D.R_bad i < R_src
  hw_disj : Pairwise fun i₁ i₂ : Fin D.m => D.R_bad i₁ + D.R_bad i₂ < ‖D.w i₁ - D.w i₂‖
  hw_avoid_col : ∀ (i : Fin D.m) (j : Fin g), D.R_bad i + (1 + ε_p j) * δ j < ‖D.w i - u_p j‖
  hθ_of : ∀ i, |D.θ_of i| ≤ 3 / 4
  he0_of : ∀ i, D.e_of i ≠ 0
  he_of : ∀ i, |D.e_of i| ≤ 1 / 4
  hεn0 : ∀ i, 0 < D.ε_n i
  hrn0 : ∀ i, 0 < D.r_n i
  hΦ2_cd : ∀ i, ContDiffOn ℝ ∞ (fun u' : Euc 2 => (WithLp.toLp 2 ![D.ru_of i u', D.ww_of i u'] : Euc 2))
    (Metric.ball (D.w i) (D.R_out i))
  hΦ2_bij : ∀ i, ∀ u' ∈ Metric.ball (D.w i) (D.R_out i),
    Function.Bijective (fderiv ℝ (fun u' : Euc 2 => (WithLp.toLp 2 ![D.ru_of i u', D.ww_of i u'] : Euc 2)) u')
  hΦ2_inj : ∀ i, Set.InjOn (fun u' : Euc 2 => (WithLp.toLp 2 ![D.ru_of i u', D.ww_of i u'] : Euc 2))
    (Metric.ball (D.w i) (D.R_out i))
  hg₀_cd : ∀ i, ContDiffOn ℝ ∞ (D.g₀_of i) (Metric.ball (D.w i) (D.R_out i))
  hg₁_cd : ∀ i, ContDiffOn ℝ ∞ (D.g₁_of i) (Metric.ball (D.w i) (D.R_out i))
  hbox : ∀ i, ∀ u' ∈ Metric.ball (D.w i) (D.R_out i),
    0 < D.ru_of i u' ∧ D.ru_of i u' < 3 / 2 ∧ |D.ww_of i u'| < 2 ∧
    |D.g₀_of i u'| + D.ε_n i * D.r_n i < 3 / 2 ∧ |D.g₁_of i u'| + D.ε_n i * D.r_n i < 3 / 2
  hg_norm : ∀ i, ∀ u' ∈ Metric.closedBall (D.w i) (D.r_bad i),
    ‖(WithLp.toLp 2 ![D.g₀_of i u', D.g₁_of i u'] : Euc 2)‖ + D.ε_n i ≤ 1
  hcore_eq : ∀ i (u' : Euc 2), ‖u' - D.w i‖ < D.R_out i →
    swFinalA0CShiftedRealWallChart Qv (D.l_of i) (D.θ_of i) (D.θ₀_of i) (D.e_of i) (D.ε_n i)
      (D.ru_of i) (D.ww_of i) (D.g₀_of i) (D.g₁_of i) (euc2ProdToEuc4 (u', 0)) =
      C.disc.extMap (euc2ProdToEuc4 (u', 0))
  hBad_conv : ∀ i : Fin D.m, Convex ℝ
    {u' : Euc 2 | u' ∈ closedBall (D.w i) (D.r_bad i) ∧ D.ru_of i u' = 1 ∧ D.ww_of i u' ^ 2 + Real.sin (D.θ_of i) ^ 2 ≤ 1}
  hwall_collar : ∀ i (u' : ClosedD2), u'.1 ∈ closedBall (D.w i) (D.R_mid i) \ ball (D.w i) (D.r_bad i) →
    C.disc.core u' ∉ v6StepDKbB Qv
  hOutside_C : ∀ u' : Euc 2, ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
    (∀ i : Fin D.m, D.R_mid i ≤ ‖u' - D.w i‖) →
    ∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv

/-- **Single-Branch Pure-2D-Core Real-Wall Patch Alignment (`swFinalA0C_singleBranch_reframe_to_realWallPatches`)**. -/
theorem swFinalA0C_singleBranch_reframe_to_realWallPatches
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (C : SmoothCap4D (extra05E_sub25_parBdry x))
    {g : ℕ} {R_src : ℝ} (hRsrc1 : R_src < 1)
    {u_p : Fin g → Euc 2} {δ ε_p : Fin g → ℝ} (hδ0 : ∀ j, 0 < δ j) (hε0 : ∀ j, 0 < ε_p j)
    (hC_inj : Set.InjOn C.disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u_p j‖}))
    (hC_punc_lower : Disjoint
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u_p j‖})
      (S1.T x.1).stage.toThickened.thickening)
    {Z_cl : Set M} (hZcl : IsClosed Z_cl)
    (hC_Zcl : Disjoint (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u_p j‖}) Z_cl)
    (D : SwFinalA0CWallPatchData Qv.Q.S.κ)
    (hD : SwFinalA0CWallPatchSpec (Qv := Qv) C R_src u_p δ ε_p D) :
    ∃ C' : SmoothCap4D (extra05E_sub25_parBdry x),
      (∀ u' : ClosedD2, C'.disc.core u' = C.disc.core u') ∧
      (∀ z : Euc4, (∀ i : Fin D.m, D.R_bad i ≤ ‖euc4FstCLM z - D.w i‖) → C'.disc.extMap z = C.disc.extMap z) ∧
      (∀ (j : Fin g) (q : attachingRegion),
        C'.disc.extMap (euc2ProdToEuc4 (u_p j + δ j • q.1.1.1, q.1.2.1)) =
          C.disc.extMap (euc2ProdToEuc4 (u_p j + δ j • q.1.1.1, q.1.2.1))) ∧
      Set.InjOn C'.disc.extMap
        (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u_p j‖}) ∧
      Disjoint
        (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u_p j‖})
        (S1.T x.1).stage.toThickened.thickening ∧
      Disjoint (C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u_p j‖}) Z_cl ∧
      (∀ i u', u' ∈ closedBall (D.w i) (D.r_bad i) → ∀ v : ClosedD2,
        ∃ n : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) =
          swCaseAAltRealWallChart Qv (D.l_of i) (D.θ_of i) (D.θ₀_of i) (D.e_of i)
            (WithLp.toLp 2 ![D.ru_of i u', D.ww_of i u', n.1 0, n.1 1])) ∧
      (∀ u' : Euc 2, ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
        (∀ i : Fin D.m, u' ∉ closedBall (D.w i) (D.r_bad i)) →
        ∀ v : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) := by
  let E_punc : Set (Euc 2) := {u' : Euc 2 | ∀ j : Fin g, δ j ≤ ‖u' - u_p j‖}
  have hEpunc_cl : IsClosed E_punc := by
    have hEq : E_punc = ⋂ j : Fin g, {u' : Euc 2 | δ j ≤ ‖u' - u_p j‖} := by ext u'; simp [E_punc]
    rw [hEq]; exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hSub_punc (i : Fin D.m) : Metric.closedBall (D.w i) (D.R_bad i) ⊆ E_punc := fun u' hu' j => by
    have hle : ‖u' - D.w i‖ ≤ D.R_bad i := by simpa [mem_closedBall, dist_eq_norm] using hu'
    have htri := norm_sub_le_norm_sub_add_norm_sub (D.w i) u' (u_p j); rw [norm_sub_rev (D.w i) u'] at htri
    nlinarith [hD.hw_avoid_col i j, hδ0 j, hε0 j]
  let Z_avoid : Set M := (S1.T x.1).stage.toThickened.thickening ∪ Z_cl
  have hZ_core (i : Fin D.m) (u' : ClosedD2) (hu' : u'.1 ∈ closedBall (D.w i) (D.R_out i)) :
      C.disc.core u' ∉ Z_avoid := by
    have hu'_le : ‖u'.1 - D.w i‖ ≤ D.R_out i := by simpa [mem_closedBall, dist_eq_norm] using hu'
    have hu'_lt1 : ‖u'.1‖ < 1 := by
      have htri := norm_add_le (u'.1 - D.w i) (D.w i); rw [sub_add_cancel] at htri; linarith [hD.hoB i, hD.hw_in i]
    have hu'_E := hSub_punc i (Metric.closedBall_subset_closedBall (hD.hoB i).le hu')
    rintro (hT | hZ)
    · exact Set.disjoint_left.mp hC_punc_lower ⟨(u', ⟨0, mem_closedBall_self zero_le_one⟩), ⟨mem_ball_zero_iff.mpr hu'_lt1, hu'_E⟩, rfl⟩ hT
    · exact Set.disjoint_left.mp hC_Zcl ⟨(u', ⟨0, mem_closedBall_self zero_le_one⟩), hu'_E, rfl⟩ hZ
  have hReg (i : Fin D.m) := swFinalA0C_shiftedRealWallChart_regular_embedding Qv hLift hCorner_pw
    (D.l_of i) (θ₀ := D.θ₀_of i) (hD.hθ_of i) (hD.he0_of i) (hD.he_of i) (hD.hεn0 i) (hD.hrn0 i)
    Metric.isOpen_ball (D.ru_of i) (D.ww_of i) (D.g₀_of i) (D.g₁_of i)
    (hD.hΦ2_cd i) (hD.hΦ2_bij i) (hD.hΦ2_inj i) (hD.hg₀_cd i) (hD.hg₁_cd i) (hD.hbox i)
  obtain ⟨C', sgn_n, ε', hsgn, hε', hcore', halign', hcol', hZ', hout', hexact', hinj'⟩ :=
    swFinalA0C_multiPatch_localReframe_exactOutside Qv.Q.S.isClosed_obstacleW C hEpunc_cl hC_inj hRsrc1
      (bdyV2_v6StepDKbB_isClosed Qv) ((S1.T x.1).stage.toThickened.isCompact_thickening.isClosed.union hZcl)
      D.m D.w D.r_bad D.R_mid D.R_out D.R_bad hD.hr0 hD.hrM hD.hMo hD.hoB hD.hw_in hSub_punc hD.hw_disj
      (fun i => {z : Euc4 | euc4FstCLM z ∈ Metric.ball (D.w i) (D.R_out i) ∧ ‖euc4SndCLM z‖ < D.r_n i})
      (fun i => swFinalA0CShiftedRealWallChart Qv (D.l_of i) (D.θ_of i) (D.θ₀_of i) (D.e_of i) (D.ε_n i)
        (D.ru_of i) (D.ww_of i) (D.g₀_of i) (D.g₁_of i))
      (fun i => (hReg i).1) (fun i => (hReg i).2.1) (fun i => (hReg i).2.2.1) (fun i => (hReg i).2.2.2.1)
      (fun i u' hu' => (hReg i).2.2.2.2 u' (by simpa [Metric.mem_ball, dist_eq_norm] using hu'))
      hD.hcore_eq hD.hwall_collar hZ_core
  refine ⟨C', hcore', hexact', ?_, hinj', ?_, ?_, ?_, ?_⟩
  · intro j q; refine hexact' _ fun i => ?_; rw [swFinalA0C_fst3]
    have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have htri := norm_sub_le_norm_sub_add_norm_sub (D.w i) (u_p j + δ j • q.1.1.1) (u_p j)
    rw [norm_sub_rev (D.w i) (u_p j + δ j • q.1.1.1), add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hδ0 j).le, hq1, mul_one] at htri
    nlinarith [hD.hw_avoid_col i j, hδ0 j, hε0 j]
  · rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hpO, hpE⟩, rfl⟩ hT
    by_cases hex : ∃ i : Fin D.m, ‖p.1.1 - D.w i‖ < D.R_mid i
    · rcases hex with ⟨i, hi⟩
      exact hZ' i p.1 (by rw [mem_closedBall, dist_eq_norm]; exact (hi.trans (hD.hMo i)).le) p.2 (Or.inl hT)
    · push Not at hex; obtain ⟨v', hv'⟩ := hout' p.1 hex p.2; rw [hv'] at hT
      exact Set.disjoint_left.mp hC_punc_lower ⟨(p.1, v'), ⟨hpO, hpE⟩, rfl⟩ hT
  · rw [Set.disjoint_left]; rintro _ ⟨p, hpE, rfl⟩ hZ
    by_cases hex : ∃ i : Fin D.m, ‖p.1.1 - D.w i‖ < D.R_mid i
    · rcases hex with ⟨i, hi⟩
      exact hZ' i p.1 (by rw [mem_closedBall, dist_eq_norm]; exact (hi.trans (hD.hMo i)).le) p.2 (Or.inr hZ)
    · push Not at hex; obtain ⟨v', hv'⟩ := hout' p.1 hex p.2; rw [hv'] at hZ
      exact Set.disjoint_left.mp hC_Zcl ⟨(p.1, v'), hpE, rfl⟩ hZ
  · intro i u' hu' v
    have hu'_lt1 : ‖u'‖ < 1 := by
      have htri := norm_add_le (u' - D.w i) (D.w i); rw [sub_add_cancel] at htri
      linarith [show ‖u' - D.w i‖ ≤ D.r_bad i by simpa [mem_closedBall, dist_eq_norm] using hu',
        hD.hrM i, hD.hMo i, hD.hoB i, hD.hw_in i]
    let uD : ClosedD2 := ⟨u', mem_closedBall_zero_iff.mpr hu'_lt1.le⟩
    let n_vec : Euc 2 := WithLp.toLp 2 ![D.g₀_of i u' + D.ε_n i * (sgn_n i * (ε' i * v.1 0)),
      D.g₁_of i u' + D.ε_n i * (ε' i * v.1 1)]
    have hn_mem : n_vec ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      let g_vec : Euc 2 := WithLp.toLp 2 ![D.g₀_of i u', D.g₁_of i u']
      let d_vec : Euc 2 := WithLp.toLp 2 ![sgn_n i * (ε' i * v.1 0), ε' i * v.1 1]
      have hsplit : n_vec = g_vec + D.ε_n i • d_vec := by ext k; fin_cases k <;> simp [n_vec, g_vec, d_vec]
      have hd_le1 : ‖d_vec‖ ≤ 1 := by
        have hsq : ‖d_vec‖ ^ 2 = (ε' i) ^ 2 * ‖v.1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [d_vec, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          have hs : (sgn_n i) ^ 2 = 1 := by rcases hsgn i with h | h <;> rw [h] <;> norm_num
          nlinarith [sq_nonneg (ε' i * v.1 0)]
        have hε2 : (ε' i) ^ 2 ≤ 1 := by nlinarith [(hε' i).1, (hε' i).2]
        have hv2 : ‖v.1‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1]
        nlinarith [norm_nonneg d_vec, sq_nonneg (ε' i), sq_nonneg ‖v.1‖]
      rw [hsplit]
      calc ‖g_vec + D.ε_n i • d_vec‖ ≤ ‖g_vec‖ + ‖D.ε_n i • d_vec‖ := norm_add_le _ _
        _ = ‖g_vec‖ + D.ε_n i * ‖d_vec‖ := by rw [norm_smul, Real.norm_of_nonneg (hD.hεn0 i).le]
        _ ≤ ‖g_vec‖ + D.ε_n i := by nlinarith [hD.hεn0 i]
        _ ≤ 1 := hD.hg_norm i u' hu'
    refine ⟨⟨n_vec, hn_mem⟩, ?_⟩
    have hfr := halign' i uD hu' v; rw [← C'.disc.extMap_eq (uD, v)] at hfr
    change C'.disc.extMap (handleToEuc4 (uD, v)) = _; rw [hfr]; unfold swFinalA0CShiftedRealWallChart
    apply congrArg (swCaseAAltRealWallChart Qv (D.l_of i) (D.θ_of i) (D.θ₀_of i) (D.e_of i))
    ext k; fin_cases k <;> simp [swFinalA0C_fst3, swFinalA0C_snd3, uD, n_vec]
  · intro u' hu'1 hu'p hu'out v
    let uD : ClosedD2 := ⟨u', mem_closedBall_zero_iff.mpr hu'1.le⟩
    by_cases hmid : ∃ i : Fin D.m, ‖u' - D.w i‖ ≤ D.R_mid i
    · rcases hmid with ⟨i, hi⟩
      have h1 := hcol' i uD ⟨by simpa [mem_closedBall, dist_eq_norm] using hi,
        fun hb => hu'out i (Metric.ball_subset_closedBall hb)⟩ v
      rwa [← C'.disc.extMap_eq (uD, v)] at h1
    · push Not at hmid
      obtain ⟨v', hv'⟩ := hout' uD (fun i => (hmid i).le) v
      rw [← C'.disc.extMap_eq (uD, v), ← C.disc.extMap_eq (uD, v')] at hv'
      change C'.disc.extMap (handleToEuc4 (uD, v)) ∉ v6StepDKbB Qv
      rw [hv']; exact hD.hOutside_C u' hu'1 hu'p (fun i => (hmid i).le) v'

/-- **All-Positive-Branches Pure-2D-Core Real-Wall Alignment → `SwFinal_98B.SwFinal98BV3BBaseWall`**. -/
theorem swFinalA0C_allPosBranches_realWallAlign_to_98B_baseWall
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2} {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p)
    (hC_inj : ∀ x, Set.InjOn (C x).disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hC_punc_lower : ∀ x, Disjoint
      ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
        ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
      (S1.T x.1.1).stage.toThickened.thickening)
    (Z_cl : SwFinalGroupFPosIdx Sel → Set M) (hZcl : ∀ x, IsClosed (Z_cl x))
    (hC_Zcl : ∀ x, Disjoint (swFinalBasePunc C u δ x) (Z_cl x))
    (D : SwFinalGroupFPosIdx Sel → SwFinalA0CWallPatchData Qv.Q.S.κ)
    (hD : ∀ x : SwFinalGroupFPosIdx Sel,
      SwFinalA0CWallPatchSpec (Qv := Qv) (C x) (R_src x) (u x) (δ x) (ε_p x) (D x)) :
    ∃ C' : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1),
      (∀ x (u' : ClosedD2), (C' x).disc.core u' = (C x).disc.core u') ∧
      (∀ x (z : Euc4), (∀ i : Fin (D x).m, (D x).R_bad i ≤ ‖euc4FstCLM z - (D x).w i‖) →
        (C' x).disc.extMap z = (C x).disc.extMap z) ∧
      (∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
        (C' x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
          (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
      (∀ x, Set.InjOn (C' x).disc.extMap
        (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})) ∧
      (∀ x, Disjoint
        ((C' x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
          ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
        (S1.T x.1.1).stage.toThickened.thickening) ∧
      (∀ x, Disjoint (swFinalBasePunc C' u δ x) (Z_cl x)) ∧
      SwFinal98BV3BBaseWall sep Sel C' R_src u δ ε_p := by
  classical
  choose C' hSpec using fun x =>
    swFinalA0C_singleBranch_reframe_to_realWallPatches (sep := sep) hCorner_pw x.1 (C x)
      (hCollar.hRsrc1 x) (hCollar.hδ0 x) (hCollar.hε0 x)
      (hC_inj x) (hC_punc_lower x) (hZcl x) (hC_Zcl x) (D x) (hD x)
  have hSub (x : SwFinalGroupFPosIdx Sel) (i : Fin (D x).m) {u' : Euc 2}
      (hu' : u' ∈ Metric.closedBall ((D x).w i) ((D x).r_bad i)) : u' ∈ Metric.ball ((D x).w i) ((D x).R_out i) :=
    Metric.closedBall_subset_ball (((hD x).hrM i).trans ((hD x).hMo i)) hu'
  have hWall : SwFinal98BV3BBaseWall sep Sel C' R_src u δ ε_p :=
    swFinal98B_v3bBaseWall_of_realWallChartPatches hCorner_pw hCollar
      (fun x => (D x).m) (fun x => (D x).w) (fun x => (D x).r_bad) (fun x => (D x).R_bad)
      (fun x => (hD x).hr0) (fun x i => ((hD x).hrM i).trans (((hD x).hMo i).trans ((hD x).hoB i)))
      (fun x => (hD x).hw_in) (fun x => (hD x).hw_disj) (fun x => (hD x).hw_avoid_col)
      (fun x => (D x).l_of) (fun x => (D x).θ_of) (fun x => (D x).θ₀_of) (fun x => (D x).e_of)
      (fun x => (hD x).hθ_of) (fun x => (hD x).he_of) (fun x => (D x).ru_of) (fun x => (D x).ww_of)
      (fun x i u' hu' => ((hD x).hbox i u' (hSub x i hu')).1)
      (fun x i u' hu' => ((hD x).hbox i u' (hSub x i hu')).2.1.le)
      (fun x i u' hu' => ((hD x).hbox i u' (hSub x i hu')).2.2.1.le)
      (fun x => (hSpec x).2.2.2.2.2.2.1) (fun x => (hD x).hBad_conv) (fun x => (hSpec x).2.2.2.2.2.2.2)
  exact ⟨C', fun x => (hSpec x).1, fun x => (hSpec x).2.1, fun x => (hSpec x).2.2.1,
    fun x => (hSpec x).2.2.2.1, fun x => (hSpec x).2.2.2.2.1, fun x => (hSpec x).2.2.2.2.2.1, hWall⟩

/-- **1-Shot `SwFinal98BInstAPack` Companion (`swFinalA0C_allPosBranches_realWallAlign_to_98B_instAPack`)**. -/
theorem swFinalA0C_allPosBranches_realWallAlign_to_98B_instAPack
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2} {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p)
    (hC_inj : ∀ x, Set.InjOn (C x).disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hC_punc_lower : ∀ x, Disjoint
      ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
        ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
      (S1.T x.1.1).stage.toThickened.thickening)
    (W_base : SwFinalGroupFPosIdx Sel → Set M)
    (hW_open : ∀ x, IsOpen (W_base x)) (hW_pw : Pairwise (Disjoint on W_base))
    (hW_sub : ∀ x, W_base x ⊆ swFinalRoom01_U_base_req sep G Sel R CA_ext CB_ext x)
    (hC_W : ∀ x, swFinalBasePunc C u δ x ⊆ W_base x)
    (D : SwFinalGroupFPosIdx Sel → SwFinalA0CWallPatchData Qv.Q.S.κ)
    (hD : ∀ x : SwFinalGroupFPosIdx Sel,
      SwFinalA0CWallPatchSpec (Qv := Qv) (C x) (R_src x) (u x) (δ x) (ε_p x) (D x)) :
    ∃ C' : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1),
      SwFinal98BInstAPack sep Sel R CA_ext CB_ext C' R_src u δ ε_p ∧
      (∀ x (u' : ClosedD2), (C' x).disc.core u' = (C x).disc.core u') ∧
      (∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
        (C' x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
          (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
      (∀ x, swFinalBasePunc C' u δ x ⊆ W_base x) := by
  obtain ⟨C', hcore, _, hrim, hinj, hlow, hdisjC, hWall⟩ :=
    swFinalA0C_allPosBranches_realWallAlign_to_98B_baseWall hFull.cornerChart_imgBall_pairwise_disjoint
      C hCollar hC_inj hC_punc_lower (fun x => (W_base x)ᶜ) (fun x => (hW_open x).isClosed_compl)
      (fun x => Set.disjoint_compl_right_iff_subset.mpr (hC_W x)) D hD
  have hSubW (x : SwFinalGroupFPosIdx Sel) : swFinalBasePunc C' u δ x ⊆ W_base x :=
    Set.disjoint_compl_right_iff_subset.mp (hdisjC x)
  exact ⟨C', swFinal98B_instAPack_of_U_base_req hFull h04A hCollar hinj hlow hWall
      (fun x y hne => (hW_pw hne).mono (hSubW x) (hSubW y)) (fun x => (hSubW x).trans (hW_sub x)),
    hcore, hrim, hSubW⟩

end SwFinal98BRealWallAlign

#print axioms Poincare4DModern.Core.swFinalA0C_singleBranch_reframe_to_realWallPatches
#print axioms Poincare4DModern.Core.swFinalA0C_allPosBranches_realWallAlign_to_98B_baseWall
#print axioms Poincare4DModern.Core.swFinalA0C_allPosBranches_realWallAlign_to_98B_instAPack

end Poincare4DModern.Core
