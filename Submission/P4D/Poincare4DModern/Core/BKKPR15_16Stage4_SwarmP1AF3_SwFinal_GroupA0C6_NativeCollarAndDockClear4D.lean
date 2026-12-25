/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C6B_NativeCollarPw4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Group A0C6: Native Collar Pairwise Disjointness, `UbaseExact` Core/Boundary Clearance & Dock Boundary Guard
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C6_NativeCollarAndDockClear4D`)

Zero `SwFinal_99B*` dependency module re-exporting `GroupA0C6A/B`
(`swFinalA0C6_ubaseObs_closed_and_clear_coreBdry`, `swFinalA0C6_nativeCollar_pw`) and exporting
`swFinalA0C6_bdyCh_and_hiClear` (`hBdy_ch` + `L_hi/K_drop` + `K_tilt_ext/K_drop` boundary clearance).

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

section GroupA0C6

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

private abbrev A0C6CapB {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

private lemma a0c6_snd_norm_sq (w : Euc4) : ‖euc4SndCLM w‖ ^ 2 = (w 2) ^ 2 + (w 3) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  change ‖w 2‖ ^ 2 + ‖w 3‖ ^ 2 = (w 2) ^ 2 + (w 3) ^ 2
  simp only [Real.norm_eq_abs, sq_abs]

/-- **Theorem 3 (`swFinalA0C6_bdyCh_and_hiClear`)**:
Proves dock-boundary localization (`hBdy_ch`: `|w 1| ≤ 3/8 ∧ ‖euc4SndCLM w‖ ≤ 1`) and immediate
disjointness of BOTH `L_hi '' closedBall 0 (3/64) ∪ K_drop` (`Step1BaseCapPushA2_4D`) AND
`K_tilt_ext ∪ K_drop` (`Step1BaseCapPushA3_4D`) from `Set.range (extra05E_sub25_parBdry p.1).map`. -/
theorem swFinalA0C6_bdyCh_and_hiClear
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, A0C6CapB R false i} {CB_ext : ∀ i, A0C6CapB R true i}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_out_env : Set M} {t_p lam c_tot : S2BPuncIdx Sel → ℝ}
    {W_cross : S2BPuncIdx Sel → Set M} {Φ_sub Φ_ch : S2BPuncIdx Sel → Euc4 → M}
    (hW_base : ∀ p, W_cross p ⊆ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_out_env p)
    (hΦW : ∀ p, Φ_sub p '' swFinalGroupA4Usub ⊆ W_cross p)
    (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4)
    (htp : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 4)
      else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4))
    (hcd : ∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) swFinalGroupA4Usub)
    (hbij : ∀ p, ∀ z ∈ swFinalGroupA4Usub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z))
    (hMod : ∀ p, ∀ z ∈ swFinalGroupA4Usub,
      Φ_sub p z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D ↔
        ‖euc4SndCLM z‖ ≤ 1)
    (hEval : ∀ p (s₁ s₂ r_v : ℝ) (u_d : Euc 2), 3 / 4 ≤ r_v → ‖u_d‖ = 1 →
      (swFinalGroupA4IsB Sel p = false → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u_d))) ∧
      (swFinalGroupA4IsB Sel p = true → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
          ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u_d))))
    (hΦch_inj : ∀ p, Set.InjOn (Φ_ch p) swFinalGroupA4Usub)
    (hΦch_img : ∀ p, Φ_ch p '' swFinalGroupA4Usub = Φ_sub p '' swFinalGroupA4Usub)
    (hΦch_eq : ∀ p, ∀ w ∈ swFinalGroupA4Usub, (‖euc4SndCLM w‖ ≤ 1 ∨ 3 / 8 ≤ |w 1| ∨ 1 / 32 ≤ |w 3|) → Φ_ch p w = Φ_sub p w) :
    (∀ p, ∀ w ∈ swFinalGroupA4Usub,
      Φ_ch p w ∈ Set.range (extra05E_sub25_parBdry p.1).map → |w 1| ≤ 3 / 8 ∧ ‖euc4SndCLM w‖ ≤ 1) ∧
    (∀ p : S2BPuncIdx Sel,
      let L_hi : Euc4 → Euc4 := fun z =>
        WithLp.toLp 2 ![z 2, swFinalGroupA4CenterZ1 Sel p + z 0, 11 / 8 + (1 / 512 : ℝ) * z 3, z 1]
      let K_drop : Set Euc4 := {w : Euc4 | |w 0| ≤ 1 / 32 ∧
        ‖WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3]‖ ≤ 7 / 160 ∧ 39 / 32 ≤ w 2 ∧ w 2 ≤ 45 / 32}
      Disjoint ((Φ_ch p ∘ L_hi) '' Metric.closedBall (0 : Euc4) (3 / 64) ∪ Φ_ch p '' K_drop)
        (Set.range (extra05E_sub25_parBdry p.1).map)) ∧
    (∀ p : S2BPuncIdx Sel,
      let K_tilt_ext : Set Euc4 := {w : Euc4 | |w 0| ≤ 5 / 32 ∧
        ‖WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3]‖ ≤ 3 / 32 ∧ |w 2 - 11 / 8| ≤ 3 / 512}
      let K_drop : Set Euc4 := {w : Euc4 | |w 0| ≤ 1 / 32 ∧
        ‖WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3]‖ ≤ 7 / 160 ∧ 39 / 32 ≤ w 2 ∧ w 2 ≤ 45 / 32}
      Disjoint (Φ_ch p '' K_tilt_ext ∪ Φ_ch p '' K_drop)
        (Set.range (extra05E_sub25_parBdry p.1).map)) := by
  have hU_open : IsOpen swFinalGroupA4Usub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hBdy_ch : ∀ p, ∀ w ∈ swFinalGroupA4Usub,
      Φ_ch p w ∈ Set.range (extra05E_sub25_parBdry p.1).map → |w 1| ≤ 3 / 8 ∧ ‖euc4SndCLM w‖ ≤ 1 := by
    intro p w hwU hBdy
    rcases hBdy with ⟨q_att, hqEq⟩
    have hSame : p.1 = (Sel.partner p.1 p.2).1 := by
      by_contra hne
      have hBR : Φ_ch p w ∈ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_out_env p :=
        hW_base p (hΦW p (hΦch_img p ▸ ⟨w, hwU, rfl⟩))
      exact hBR.2 (Or.inr (Or.inr (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨p.1, hne⟩, q_att, hqEq⟩)))))
    have hTor_m : Φ_ch p w ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 ''
        modelPuncturedTorus4D := by
      have hm := swFinalA0C6_parBdry_mem_torus sep p.1 q_att
      have hqEq' : (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) p.1).map q_att = Φ_ch p w := hqEq
      rw [hqEq'] at hm
      have heq_tor : (swFinalGroupA4Tor Sel p) = ⟨p.1.1, (s2bParBranchTorusIdx p.1).2.1⟩ := by
        unfold swFinalGroupA4Tor; rw [← hSame]; rfl
      rw [heq_tor]; exact hm
    have hm_sub : Φ_ch p w ∈ Φ_sub p '' swFinalGroupA4Usub := hΦch_img p ▸ ⟨w, hwU, rfl⟩
    obtain ⟨w', hw'U, hw'Eq⟩ := hm_sub
    have hw'_le1 : ‖euc4SndCLM w'‖ ≤ 1 := (hMod p w' hw'U).mp (hw'Eq.symm ▸ hTor_m)
    have hww' : w = w' := hΦch_inj p hwU hw'U (hw'Eq.symm.trans (hΦch_eq p w' hw'U (Or.inl hw'_le1)).symm)
    subst hww'
    have hEq_sub : Φ_sub p w = (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) p.1).map q_att := hw'Eq.trans hqEq.symm
    have hNorm_eq1 : ‖euc4SndCLM w‖ = 1 := by
      by_contra hne1
      have hlt1 : ‖euc4SndCLM w‖ < 1 := lt_of_le_of_ne hw'_le1 hne1
      let O : Set Euc4 := {z ∈ swFinalGroupA4Usub | ‖euc4SndCLM z‖ < 1}
      have hImg_open : IsOpen (Φ_sub p '' O) :=
        swFinalGroupA0B5_isOpen_image_of_contMDiffOn_bij hU_open
          (IsOpen.inter (t := {z : Euc4 | ‖euc4SndCLM z‖ < 1}) hU_open
            (isOpen_lt euc4SndCLM.continuous.norm continuous_const)) (fun _ h => h.1) (hcd p) (hbij p)
      let γ : ℝ → StandardHandle := fun t =>
        (⟨(min 1 (max 0 t)) • q_att.1.1.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (le_min zero_le_one (le_max_left 0 t)),
            mem_sphere_zero_iff_norm.mp q_att.2, mul_one]; exact min_le_left _ _)⟩, q_att.1.2)
      have hγ_cont : Continuous γ :=
        (Continuous.subtype_mk ((continuous_const.min (continuous_const.max continuous_id)).smul continuous_const) _).prodMk
          continuous_const
      have hγ1 : (G.C p.1).disc.framing (γ 1) = Φ_sub p w := by
        have h1 : γ 1 = q_att.1 := by ext <;> simp [γ]
        rw [h1, (G.C p.1).disc.agrees_boundary q_att]; exact hEq_sub.symm
      obtain ⟨δ, hδ0, hδsub⟩ := Metric.isOpen_iff.mp (hImg_open.preimage ((G.C p.1).disc.framing.continuous.comp hγ_cont)) 1
        (by change (G.C p.1).disc.framing (γ 1) ∈ Φ_sub p '' O; rw [hγ1]; exact ⟨w, ⟨hwU, hlt1⟩, rfl⟩)
      let r_t : ℝ := max (G.r_col p.1) (1 - min (δ / 2) ((1 - G.r_col p.1) / 2))
      have hr_lo : G.r_col p.1 ≤ r_t := le_max_left _ _
      have hr_lt1 : r_t < 1 := max_lt (G.hr_col p.1).2 (by linarith [lt_min (half_pos hδ0) (half_pos (sub_pos.mpr (G.hr_col p.1).2))])
      have hr_nn : 0 ≤ r_t := by linarith [(G.hr_col p.1).1, hr_lo]
      have hr_ball : r_t ∈ Metric.ball (1 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt1)]
        linarith [le_max_right (G.r_col p.1) (1 - min (δ / 2) ((1 - G.r_col p.1) / 2)),
          min_le_left (δ / 2) ((1 - G.r_col p.1) / 2)]
      obtain ⟨z, ⟨hzU, hzlt⟩, hzEq⟩ := hδsub hr_ball
      have hzEq' : Φ_sub p z = (G.C p.1).disc.framing (γ r_t) := hzEq
      have hNorm_γ : ‖((γ r_t).1 : Euc 2)‖ = r_t := by
        change ‖(min 1 (max 0 r_t)) • q_att.1.1.1‖ = r_t
        rw [max_eq_right hr_nn, min_eq_right hr_lt1.le, norm_smul, Real.norm_of_nonneg hr_nn,
          mem_sphere_zero_iff_norm.mp q_att.2, mul_one]
      have hInT : (G.C p.1).disc.framing (γ r_t) ∈ (S1.T (swFinalGroupA4Tor Sel p).1).stage.toThickened.thickening := by
        rw [← hzEq', S1.stage1_thickening_eq]
        exact Or.inr (mem_iUnion.mpr ⟨(swFinalGroupA4Tor Sel p).2, (hMod p z hzU).mpr hzlt.le⟩)
      exact swFinalA0C6_nativeCollar_clear_anyStage1 hFull h04A p.1 (swFinalGroupA4Tor Sel p).1 (γ r_t)
        (by rw [hNorm_γ]; exact hr_lo) (by rw [hNorm_γ]; exact hr_lt1) hInT
    refine ⟨?_, hw'_le1⟩
    by_contra hgt38
    push Not at hgt38
    have hlt11 : |w 1| < 11 / 16 := hwU.2.1
    have hrot (a b : ℝ) (v : Euc 2) : rotAngle2D a (rotAngle2D b v) = rotAngle2D (b + a) v := by
      ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring
    have hRec : euc2ProdToEuc4 (WithLp.toLp 2 ![w 0, w 1], (1 : ℝ) • euc4SndCLM w) = w := by
      rw [one_smul]; ext i; fin_cases i <;> rfl
    have hEv := hEval p (w 0) (w 1) 1 (euc4SndCLM w) (by norm_num) hNorm_eq1
    rw [hRec, sub_self, mul_zero, add_zero, one_smul] at hEv
    set q0 : ℝ := (1 / 8 : ℝ) * (q_att.1.2 : Euc 2) 0
    have hq0_8 : |q0| ≤ 1 / 8 := by
      have h1 : |(q_att.1.2 : Euc 2) 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q_att.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q_att.1.2.2)
      dsimp only [q0]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
    have hnq0 : ‖rotAngle2D q0 torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
    have hnB : ‖rotAngle2D (lam p * w 0) (rotAngle2D (t_p p) torusBaseE0)‖ = 1 := by
      rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0]
    have hBdry := swFinalGroupA4_s2bParBdry_eq_torusBasis (oc := oc) (sep := sep) (Sel.partner p.1 p.2).1 q_att
    have hEq_par : Φ_sub p w = (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (Sel.partner p.1 p.2).1).map q_att := by
      rw [← hSame]; exact hEq_sub
    have hanti_q : (1 / 16 : ℝ) ≤ ‖rotAngle2D q0 torusAntiE0 - torusBaseE0‖ ^ 2 := by
      have hcos : (1 / 2 : ℝ) < Real.cos q0 := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := q0)
        have hsq : q0 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg q0]
        linarith
      have h0 : (rotAngle2D q0 torusAntiE0 - torusBaseE0) 0 = -Real.cos q0 - 1 := by simp [rotAngle2D, torusAntiE0, torusBaseE0]
      have hsq := EuclideanSpace.norm_sq_eq (rotAngle2D q0 torusAntiE0 - torusBaseE0)
      rw [Fin.sum_univ_two, h0] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
      nlinarith [sq_nonneg ((rotAngle2D q0 torusAntiE0 - torusBaseE0) 1)]
    cases hB : swFinalGroupA4IsB Sel p
    · have hEvA := hEv.1 hB
      have hA_eq : (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
          (torusThickMap (rotAngle2D (lam p * w 0) (rotAngle2D (t_p p) torusBaseE0))
            (rotAngle2D (w 1) torusAntiE0) (euc4SndCLM w)) =
          (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusBasisAMap q_att) := by
        rw [← hEvA, hEq_par, hBdry.1 hB]; rfl
      have hpt_mod : torusThickMap (rotAngle2D (lam p * w 0) (rotAngle2D (t_p p) torusBaseE0))
          (rotAngle2D (w 1) torusAntiE0) (euc4SndCLM w) ∈ modelPuncturedTorus4D := by
        let θ : BoundaryS1 := ⟨rotAngle2D (lam p * w 0) (rotAngle2D (t_p p) torusBaseE0), mem_sphere_zero_iff_norm.mpr hnB⟩
        let φ : BoundaryS1 := ⟨rotAngle2D (w 1) torusAntiE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
        refine ⟨((θ, φ), ⟨euc4SndCLM w, mem_closedBall_zero_iff.mpr hw'_le1⟩), ⟨?_, Set.mem_univ _⟩, rfl⟩
        have hcos : (1 / 2 : ℝ) < Real.cos (w 1) := by
          have h1 := Real.one_sub_sq_div_two_le_cos (x := w 1)
          have hsq : (w 1) ^ 2 ≤ (11 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 1)]
          linarith
        have h0 : ((φ : Euc 2) - torusBaseE0) 0 = -Real.cos (w 1) - 1 := by simp [φ, rotAngle2D, torusAntiE0, torusBaseE0]
        have hsq := EuclideanSpace.norm_sq_eq ((φ : Euc 2) - torusBaseE0)
        rw [Fin.sum_univ_two, h0] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
        change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg (((φ : Euc 2) - torusBaseE0) 1), sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]
      have hA_mod : torusBasisAMap q_att ∈ modelPuncturedTorus4D :=
        ⟨((⟨q_att.1.1.1, q_att.2⟩, ⟨rotAngle2D q0 torusAntiE0, mem_sphere_zero_iff_norm.mpr hnq0⟩),
          ⟨rotAngle2D ((1 / 8 : ℝ) * (q_att.1.2 : Euc 2) 1) torusBaseE0,
            by rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩),
          ⟨by change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg ‖q_att.1.1.1 - torusBaseE0‖], Set.mem_univ _⟩, rfl⟩
      have hmod := (S1.t (swFinalGroupA4Tor Sel p).1).htor_inj (swFinalGroupA4Tor Sel p).2 hpt_mod hA_mod hA_eq
      have hinv1 := torusThickInv_leftInverse hnB (by rw [norm_rotAngle2D (w 1), norm_torusAntiE0]) hw'_le1
      have hinv2 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp q_att.2) hnq0
        (le_of_eq (by rw [norm_rotAngle2D, norm_torusBaseE0] : ‖rotAngle2D ((1 / 8 : ℝ) * (q_att.1.2 : Euc 2) 1) torusBaseE0‖ = 1))
      have hφEq : rotAngle2D (w 1) torusAntiE0 = rotAngle2D q0 torusAntiE0 := by
        have h := congrArg torusThickInvPhi hmod; simp only [torusBasisAMap] at h; rwa [hinv1.2.1, hinv2.2.1] at h
      have hdiff : rotAngle2D (w 1 - q0) torusAntiE0 = torusAntiE0 := by
        have h := congrArg (rotAngle2D (-q0)) hφEq
        rw [hrot, hrot, add_neg_cancel, rotAngle2D_zero] at h; simpa [sub_eq_add_neg] using h
      have hsin0 : Real.sin (w 1 - q0) = 0 := by
        have h1 := congrArg (fun v : Euc 2 => v 1) hdiff; simp [rotAngle2D, torusAntiE0] at h1; exact h1
      rcases le_or_gt 0 (w 1) with hnn | hneg
      · rw [abs_of_nonneg hnn] at hgt38 hlt11
        linarith [Real.sin_pos_of_pos_of_lt_pi (x := w 1 - q0) (by linarith [(abs_le.mp hq0_8).2])
          (by linarith [(abs_le.mp hq0_8).1, Real.pi_gt_three])]
      · rw [abs_of_neg hneg] at hgt38 hlt11
        have hp := Real.sin_pos_of_pos_of_lt_pi (x := -(w 1 - q0)) (by linarith [(abs_le.mp hq0_8).1])
          (by linarith [(abs_le.mp hq0_8).2, Real.pi_gt_three])
        rw [Real.sin_neg] at hp; linarith
    · have hEvB := hEv.2 hB
      rw [one_smul] at hEvB
      have hB_eq : (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
          (torusThickMap (rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0)
            (rotAngle2D (lam p * w 0) (rotAngle2D (t_p p) torusBaseE0)) (tgReflX2D false (euc4SndCLM w))) =
          (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusBasisBMap q_att) := by
        rw [← hEvB, hEq_par, hBdry.2 hB]; rfl
      have hB_mod : torusBasisBMap q_att ∈ modelPuncturedTorus4D :=
        ⟨((⟨rotAngle2D q0 torusAntiE0, mem_sphere_zero_iff_norm.mpr hnq0⟩, ⟨q_att.1.1.1, q_att.2⟩),
          ⟨rotAngle2D ((1 / 8 : ℝ) * (q_att.1.2 : Euc 2) 1) torusAntiE0,
            by rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusAntiE0]⟩),
          ⟨by change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg ‖q_att.1.1.1 - torusBaseE0‖], Set.mem_univ _⟩, rfl⟩
      have hpt_mod : torusThickMap (rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0)
          (rotAngle2D (lam p * w 0) (rotAngle2D (t_p p) torusBaseE0)) (tgReflX2D false (euc4SndCLM w)) ∈
          modelPuncturedTorus4D := by
        let θ : BoundaryS1 := ⟨rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0,
          by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
        let φ : BoundaryS1 := ⟨rotAngle2D (lam p * w 0) (rotAngle2D (t_p p) torusBaseE0), mem_sphere_zero_iff_norm.mpr hnB⟩
        refine ⟨((θ, φ), ⟨tgReflX2D false (euc4SndCLM w), mem_closedBall_zero_iff.mpr (by rw [tgReflX2D_norm false]; exact hw'_le1)⟩),
          ⟨?_, Set.mem_univ _⟩, rfl⟩
        change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
        have hL : ((Sel.partner p.1 p.2).1).2.1.isLeft = false := by
          cases hS : ((Sel.partner p.1 p.2).1).2.1 <;> simp [swFinalGroupA4IsB, hS] at hB ⊢
        have htpB := htp p; rw [hL] at htpB; simp only [Bool.false_eq_true, ↓reduceIte] at htpB
        have hls : |lam p * w 0| ≤ lam p / 4 := by
          rw [abs_mul, abs_of_pos (hlam p).1]; nlinarith [(hlam p).1, hwU.1]
        have hang_lo : -(5 / 4 : ℝ) ≤ t_p p + lam p * w 0 := by linarith [(abs_le.mp hls).1, htpB.1]
        have hang_hi : t_p p + lam p * w 0 ≤ -(3 / 4 : ℝ) := by linarith [(abs_le.mp hls).2, htpB.2]
        have hsin : (1 / 2 : ℝ) ≤ Real.sin (-(t_p p + lam p * w 0)) := by
          rw [← Real.sin_pi_div_six]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
            (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_lt_four])
        have hφ_eq : (φ : Euc 2) = rotAngle2D (t_p p + lam p * w 0) torusBaseE0 := hrot (lam p * w 0) (t_p p) torusBaseE0
        have h1 : ((φ : Euc 2) - torusBaseE0) 1 = -Real.sin (-(t_p p + lam p * w 0)) := by
          rw [hφ_eq, Real.sin_neg]; simp [rotAngle2D, torusBaseE0]
        have hsq := EuclideanSpace.norm_sq_eq ((φ : Euc 2) - torusBaseE0)
        rw [Fin.sum_univ_two, h1] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
        nlinarith [sq_nonneg (((φ : Euc 2) - torusBaseE0) 0), sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]
      have hmod := (S1.t (swFinalGroupA4Tor Sel p).1).htor_inj (swFinalGroupA4Tor Sel p).2 hpt_mod hB_mod hB_eq
      have hinv1 := torusThickInv_leftInverse (by rw [norm_rotAngle2D (swV3BGlue06ThetaAng (w 1)), norm_torusAntiE0]) hnB
        (by rw [tgReflX2D_norm false]; exact hw'_le1)
      have hinv2 := torusThickInv_leftInverse hnq0 (mem_sphere_zero_iff_norm.mp q_att.2)
        (le_of_eq (by rw [norm_rotAngle2D, norm_torusAntiE0] : ‖rotAngle2D ((1 / 8 : ℝ) * (q_att.1.2 : Euc 2) 1) torusAntiE0‖ = 1))
      have hθEq : rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0 = rotAngle2D q0 torusAntiE0 := by
        have h := congrArg torusThickInvTheta hmod; simp only [torusBasisBMap] at h; rwa [hinv1.1, hinv2.1] at h
      have hdiff : rotAngle2D (swV3BGlue06ThetaAng (w 1) - q0) torusAntiE0 = torusAntiE0 := by
        have h := congrArg (rotAngle2D (-q0)) hθEq
        rw [hrot, hrot, add_neg_cancel, rotAngle2D_zero] at h; simpa [sub_eq_add_neg] using h
      have hcos1 : Real.cos (swV3BGlue06ThetaAng (w 1) - q0) = 1 := by
        have h0 := congrArg (fun v : Euc 2 => v 0) hdiff; simp [rotAngle2D, torusAntiE0] at h0; exact h0
      rcases le_or_gt 0 (w 1) with hnn | hneg
      · rw [abs_of_nonneg hnn] at hgt38 hlt11
        have hlt : Real.cos (swV3BGlue06ThetaAng (w 1) - q0) < Real.cos 0 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨by unfold swV3BGlue06ThetaAng; linarith [(abs_le.mp hq0_8).2],
           by unfold swV3BGlue06ThetaAng; linarith [(abs_le.mp hq0_8).1, Real.pi_gt_three]⟩
          (by unfold swV3BGlue06ThetaAng; linarith [(abs_le.mp hq0_8).2])
        rw [Real.cos_zero] at hlt; linarith
      · rw [abs_of_neg hneg] at hgt38 hlt11
        have hn : Real.cos (-(swV3BGlue06ThetaAng (w 1) - q0)) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
          (by unfold swV3BGlue06ThetaAng; linarith [(abs_le.mp hq0_8).1, Real.pi_lt_four])
          (by unfold swV3BGlue06ThetaAng; linarith [(abs_le.mp hq0_8).2, Real.pi_gt_three])
        rw [Real.cos_neg] at hn; linarith
  have hSnd_ge (w : Euc4) : w 2 ≤ ‖euc4SndCLM w‖ := by
    have hsq := a0c6_snd_norm_sq w
    nlinarith [norm_nonneg (euc4SndCLM w), sq_nonneg (w 3)]
  have hZ1_bd (p : S2BPuncIdx Sel) : |swFinalGroupA4CenterZ1 Sel p| ≤ 3 / 8 := by
    unfold swFinalGroupA4CenterZ1; split_ifs <;> norm_num
  have hClear_gt1 (p : S2BPuncIdx Sel) (S : Set Euc4)
      (hS : ∀ w ∈ S, w ∈ swFinalGroupA4Usub ∧ (1 : ℝ) < w 2) :
      Disjoint (Φ_ch p '' S) (Set.range (extra05E_sub25_parBdry p.1).map) := by
    rw [Set.disjoint_left]; rintro _ ⟨w, hwS, rfl⟩ hB
    linarith [(hBdy_ch p w (hS w hwS).1 hB).2, (hS w hwS).2, hSnd_ge w]
  have hDrop_sub (p : S2BPuncIdx Sel) :
      ∀ w ∈ ({w : Euc4 | |w 0| ≤ 1 / 32 ∧
        ‖WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3]‖ ≤ 7 / 160 ∧ 39 / 32 ≤ w 2 ∧ w 2 ≤ 45 / 32} : Set Euc4),
      w ∈ swFinalGroupA4Usub ∧ (1 : ℝ) < w 2 := by
    rintro w ⟨hw0, h13, hw2_lo, hw2_hi⟩
    have hw1_c : |w 1 - swFinalGroupA4CenterZ1 Sel p| ≤ 7 / 160 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3]) (0 : Fin 2)).trans h13
    have hw3 : |w 3| ≤ 7 / 160 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3]) (1 : Fin 2)).trans h13
    have hw1 : |w 1| < 11 / 16 := by
      have h1 := abs_le.mp hw1_c; have hc := abs_le.mp (hZ1_bd p); rw [abs_lt]; constructor <;> linarith
    have hsnd : ‖euc4SndCLM w‖ < 2 := by
      have hsq := a0c6_snd_norm_sq w
      have hw3_sq : (w 3) ^ 2 ≤ (7 / 160 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 3)]
      nlinarith [norm_nonneg (euc4SndCLM w)]
    exact ⟨⟨by linarith, hw1, hsnd⟩, by linarith⟩
  refine ⟨hBdy_ch, fun p => ?_, fun p => ?_⟩
  · refine Disjoint.union_left ?_ (hClear_gt1 p _ (hDrop_sub p))
    rw [Set.image_comp]; refine hClear_gt1 p _ ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz_c (i : Fin 4) : |z i| ≤ 3 / 64 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z i).trans (mem_closedBall_zero_iff.mp hz)
    have hc := abs_le.mp (hZ1_bd p)
    have h0 := abs_le.mp (hz_c 0); have h3 := abs_le.mp (hz_c 3)
    refine ⟨⟨by change |z 2| < 3 / 16; linarith [hz_c 2],
      by change |swFinalGroupA4CenterZ1 Sel p + z 0| < 11 / 16; rw [abs_lt]; constructor <;> linarith, ?_⟩,
      by change (1 : ℝ) < 11 / 8 + (1 / 512 : ℝ) * z 3; linarith⟩
    have hsq := a0c6_snd_norm_sq (WithLp.toLp 2 ![z 2, swFinalGroupA4CenterZ1 Sel p + z 0, 11 / 8 + (1 / 512 : ℝ) * z 3, z 1])
    have hz1_sq : (z 1) ^ 2 ≤ (3 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz_c 1]
    have h2v : (WithLp.toLp 2 ![z 2, swFinalGroupA4CenterZ1 Sel p + z 0, 11 / 8 + (1 / 512 : ℝ) * z 3, z 1] : Euc4) 2 =
        11 / 8 + (1 / 512 : ℝ) * z 3 := rfl
    have h3v : (WithLp.toLp 2 ![z 2, swFinalGroupA4CenterZ1 Sel p + z 0, 11 / 8 + (1 / 512 : ℝ) * z 3, z 1] : Euc4) 3 = z 1 := rfl
    rw [h2v, h3v] at hsq
    nlinarith [norm_nonneg (euc4SndCLM (WithLp.toLp 2 ![z 2, swFinalGroupA4CenterZ1 Sel p + z 0, 11 / 8 + (1 / 512 : ℝ) * z 3, z 1]))]
  · refine Disjoint.union_left (hClear_gt1 p _ ?_) (hClear_gt1 p _ (hDrop_sub p))
    rintro w ⟨hw0, h13, hw2⟩
    have hw1_c : |w 1 - swFinalGroupA4CenterZ1 Sel p| ≤ 3 / 32 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3]) (0 : Fin 2)).trans h13
    have hw3 : |w 3| ≤ 3 / 32 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3]) (1 : Fin 2)).trans h13
    have hw2' := abs_le.mp hw2
    have hw1 : |w 1| < 11 / 16 := by
      have h1 := abs_le.mp hw1_c; have hc := abs_le.mp (hZ1_bd p); rw [abs_lt]; constructor <;> linarith
    have hsnd : ‖euc4SndCLM w‖ < 2 := by
      have hsq := a0c6_snd_norm_sq w
      have hw3_sq : (w 3) ^ 2 ≤ (3 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 3)]
      nlinarith [norm_nonneg (euc4SndCLM w)]
    exact ⟨⟨by linarith, hw1, hsnd⟩, by linarith⟩

end GroupA0C6

#print axioms Poincare4DModern.Core.swFinalA0C6_bdyCh_and_hiClear

end Poincare4DModern.Core
