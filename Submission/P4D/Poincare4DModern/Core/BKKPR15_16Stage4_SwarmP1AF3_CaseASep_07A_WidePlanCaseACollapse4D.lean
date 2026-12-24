import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D
import Submission.P4D.Poincare4DModern.DiffTop.InvarianceOfDomain4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# CaseASep Module 07A: Unconditional All-Case-A Collapse of `CdxUltra25WideGlobalPlanGen`
(`BKKPR15_16Stage4_SwarmP1AF3_CaseASep_07A_WidePlanCaseACollapse4D`)

Proves the RED-ALERT unconditional obstruction on `CdxUltra25WideGlobalPlanGen` and GPT's
single-hypothesis closure target `CdxUltra25BNoPuncturesOrCoreEntry`:
- `caseASep_wideGlobalPlan_forces_all_caseA`: EVERY `W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B`
  (with ZERO glued-neck `GN`, Voronoi-escape, or shell-radius assumptions) forces
  `∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false`.
- `caseASep_jointWideCoreEntry_implies_selectedCaseA`:
  `CdxUltra25JointWideCoreEntry sep → CdxUltra25BSelectedCaseA sep`.
- `caseASep_noPuncturesOrCoreEntry_implies_selectedCaseA`:
  `CdxUltra25BNoPuncturesOrCoreEntry sep → CdxUltra25BSelectedCaseA sep`.
- `caseASep_noPuncturesOrCoreEntry_implies_B_embedded_generic`:
  `CdxUltra25BNoPuncturesOrCoreEntry sep` forces a generic family `G` whose B-side cores are
  collectively smoothly embedded & pairwise disjoint in `M \ Z_open` (geometrically realizing
  `μ(C_parB) = 0`, strictly stronger than BKKPR Ch. 16 Prop. 16.2 Fig. 16.12).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section PureModel

private lemma caseASep07A_rotAngle2D_add (a b : ℝ) (u : Euc 2) :
    rotAngle2D a (rotAngle2D b u) = rotAngle2D (a + b) u := by
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring

/-- Pure `ClosedD2` Brouwer lemma: any continuous map `f : ClosedD2 → Euc 2` satisfying
`‖f u - u‖ ≤ 1` for all `u ∈ ClosedD2` attains `0`. -/
private lemma caseASep07A_nearId_has_zero (f : ClosedD2 → Euc 2) (hf : Continuous f)
    (h : ∀ u : ClosedD2, ‖f u - u.1‖ ≤ 1) : ∃ u : ClosedD2, f u = 0 := by
  let g : ClosedD2 → Euc 2 := fun u => u.1 - f u
  have hg_mem (u : ClosedD2) : g u ∈ closedBall (0 : Euc 2) 1 := by
    rw [mem_closedBall_zero_iff]
    have hneg : g u = -(f u - u.1) := by dsimp only [g]; abel
    rw [hneg, norm_neg]; exact h u
  let G : ClosedD2 → ClosedD2 := fun u => ⟨g u, hg_mem u⟩
  have hG : Continuous G := (continuous_subtype_val.sub hf).subtype_mk _
  obtain ⟨u, hu⟩ := brouwer_fixed_point_closedBall G hG
  have hu_eq : u.1 - f u = u.1 := congrArg Subtype.val hu
  exact ⟨u, sub_eq_self.mp hu_eq⟩

/-- Pure `Euc4` lemma: for any `w` with `‖w‖ ≤ 1`, the wide A-shell `cdxUltra25_widePinchedA`
hits the A-collar point `s2bCollarOutPt false (rotAngle2D τ torusAntiE0) w ε_s` inside the
unbumped region `|v₁| ≤ 15/32`. -/
private lemma caseASep07A_widePinchedA_hits_collarOutPt
    {τ φ s ε_s ε_t0 ε_t1 : ℝ} (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    {w : Euc 2} (hw : ‖w‖ ≤ 1) :
    ∃ z ∈ swarmFullThickTorus4D,
      cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 false z =
        s2bCollarOutPt false (rotAngle2D τ torusAntiE0) w ε_s := by
  let θ : Euc 2 := rotAngle2D τ torusAntiE0
  have hθ : ‖θ‖ = 1 := by dsimp only [θ]; rw [norm_rotAngle2D, norm_torusAntiE0]
  let θ_in : Euc 2 := -rotAngle2D ((1 / 8 : ℝ) * w 0 - φ) torusAntiE0
  let φ_mid : Euc 2 := rotAngle2D ((1 / 8 : ℝ) * w 1 - s) torusBaseE0
  have hθin_n : ‖θ_in‖ = 1 := by dsimp only [θ_in]; rw [norm_neg, norm_rotAngle2D, norm_torusAntiE0]
  have hφmid_n : ‖φ_mid‖ = 1 := by dsimp only [φ_mid]; rw [norm_rotAngle2D, norm_torusBaseE0]
  obtain ⟨φ_in, hφin_n, hφin_eq⟩ := s2bPinch2D_surj_sphere hφmid_n
  let z : Euc4 := torusThickMap θ_in φ_in 0
  have hz_full : z ∈ swarmFullThickTorus4D := ⟨θ_in, φ_in, 0, hθin_n, hφin_n, by simp, rfl⟩
  have hpinch : s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 false z =
      s2bCollarOutPt false θ w ε_s := by
    unfold s2bShellPinched
    have hpz : s2bPinchTorus z = torusThickMap θ_in φ_mid 0 := by
      dsimp only [z]; rw [s2bPinchTorus_on_thick (by simp : |(0 : Euc 2) 1| < 2), hφin_eq]
    rw [hpz]
    have hrefl0 : tgReflY2D (!false) (0 : Euc 2) = 0 := by
      ext i; fin_cases i <;> simp [tgReflY2D]
    change s2bShellMidA τ φ s ε_s ε_t0 ε_t1 false (torusThickMap θ_in φ_mid 0) = _
    rw [s2bShellMidA_on_thick _ _ _ _ _ _ false hθin_n hφmid_n (by simp) (by simp), hrefl0]
    simp only [PiLp.zero_apply, mul_zero, add_zero, s2bCollarOutPt, Bool.false_eq_true, ↓reduceIte,
      θ, θ_in, φ_mid, neg_neg]
    rw [caseASep07A_rotAngle2D_add, caseASep07A_rotAngle2D_add, add_sub_cancel, add_sub_cancel]
  refine ⟨z, hz_full, ?_⟩
  rw [cdxUltra25_widePinchedA_agrees_near_axis, hpinch]
  rw [hpinch]
  simp only [s2bCollarOutPt, Bool.false_eq_true, ↓reduceIte]
  let Φ_q : Euc 2 := rotAngle2D ((1 / 8 : ℝ) * w 0) torusAntiE0
  let v_q : Euc 2 := (1 + ε_s) • rotAngle2D ((1 / 8 : ℝ) * w 1) torusBaseE0
  have hΦq : ‖Φ_q‖ = 1 := by dsimp only [Φ_q]; rw [norm_rotAngle2D, norm_torusAntiE0]
  have hvq_norm : ‖v_q‖ = 1 + ε_s := by
    dsimp only [v_q]
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hp.hεs0]), norm_rotAngle2D, norm_torusBaseE0, mul_one]
  have hvq0 : |v_q 0| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_q 0).trans_lt (by rw [hvq_norm]; linarith [hp.hεs_le])
  have hvq1 : |v_q 1| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_q 1).trans_lt (by rw [hvq_norm]; linarith [hp.hεs_le])
  change |torusThickInvV (torusThickMap θ Φ_q v_q) 1| ≤ 15 / 32
  rw [(torusThickInv_leftInverse_open hθ hΦq hvq0 hvq1).2.2.1]
  have hvq1_eq : v_q 1 = (1 + ε_s) * Real.sin ((1 / 8 : ℝ) * w 1) := by
    simp only [v_q, PiLp.smul_apply, smul_eq_mul, rotAngle2D, torusBaseE0, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
  have hw1_le : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw
  have hsin_le : |Real.sin ((1 / 8 : ℝ) * w 1)| ≤ 1 / 8 := by
    calc |Real.sin ((1 / 8 : ℝ) * w 1)|
        ≤ |(1 / 8 : ℝ) * w 1| := Real.abs_sin_le_abs
      _ = (1 / 8 : ℝ) * |w 1| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      _ ≤ 1 / 8 := by linarith
  rw [hvq1_eq, abs_mul, abs_of_pos (by linarith [hp.hεs0])]
  nlinarith [hp.hεs0, hp.hεs_le, abs_nonneg (Real.sin ((1 / 8 : ℝ) * w 1))]

end PureModel

section WideGlobalPlanCollapse

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Direct `Continuous` proof for `w ↦ s2bCollarOutPt isB θ w δ_v` (avoids nested `Prod`
`NormedAddCommGroup` topology diamonds from `(Euc 2 × Euc 2) × ℝ`). -/
private lemma caseASep07A_continuous_collarOutPt_w (isB : Bool) (θ : Euc 2) (δ_v : ℝ) :
    Continuous (fun w : Euc 2 => s2bCollarOutPt isB θ w δ_v) := by
  have hw0 : Continuous (fun w : Euc 2 => w 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hw1 : Continuous (fun w : Euc 2 => w 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hRotAnti : Continuous (fun t : ℝ => rotAngle2D t torusAntiE0) :=
    s2b_contDiff_rotAngle2D_anti.continuous
  have hRotBase : Continuous (fun t : ℝ => rotAngle2D t torusBaseE0) := by
    have hEq : (fun t : ℝ => rotAngle2D t torusBaseE0) = fun t => -(rotAngle2D t torusAntiE0) := by
      funext t; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0]
    rw [hEq]; exact hRotAnti.neg
  have hA0 : Continuous (fun w : Euc 2 => rotAngle2D ((1 / 8 : ℝ) * w 0) torusAntiE0) :=
    hRotAnti.comp (continuous_const.mul hw0)
  have hV_A : Continuous (fun w : Euc 2 => (1 + δ_v) • rotAngle2D ((1 / 8 : ℝ) * w 1) torusBaseE0) :=
    (hRotBase.comp (continuous_const.mul hw1)).const_smul (1 + δ_v)
  have hV_B : Continuous (fun w : Euc 2 => (1 + δ_v) • rotAngle2D ((1 / 8 : ℝ) * w 1) torusAntiE0) :=
    (hRotAnti.comp (continuous_const.mul hw1)).const_smul (1 + δ_v)
  have hthick {f₁ f₂ f₃ : Euc 2 → Euc 2}
      (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃) :
      Continuous (fun w : Euc 2 => torusThickMap (f₁ w) (f₂ w) (f₃ w)) := by
    have hc1 : Continuous (fun w : Euc 2 => (1 : ℝ) + (1 / 4 : ℝ) * (f₃ w) 0) :=
      continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hf₃))
    have hc2 : Continuous (fun w : Euc 2 => (1 : ℝ) + (1 / 4 : ℝ) * (f₃ w) 1) :=
      continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hf₃))
    exact continuous_euc2ProdToEuc4.comp ((hc1.smul hf₁).prodMk (hc2.smul hf₂))
  cases isB
  · simpa [s2bCollarOutPt] using hthick continuous_const hA0 hV_A
  · simpa [s2bCollarOutPt] using hthick hA0 continuous_const hV_B

omit [SecondCountableTopology M] in
/-- Bare collar Brouwer lemma: any outward collar slice `w ↦ s2bCollarOutPt isB_col θ w δ_v`
staying inside `tr.V_col` with `‖fst (tr.H_inv q)‖ < 1` and `‖snd (tr.H_inv q) - w‖ < 1/16`
must hit `C.disc.core` at some `w ∈ closedBall 0 1`. -/
private lemma caseASep07A_collar_slice_hits_core
    {T : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C : SmoothCap4D b} {isB_tr : Bool} (tr : S2BCollarTransition T V_inj C isB_tr)
    (isB_col : Bool) (θ : Euc 2) (δ_v : ℝ)
    (hcol : ∀ w_in : Euc 2, ‖w_in‖ ≤ 1 →
      let q := s2bCollarOutPt isB_col θ w_in δ_v
      q ∈ tr.V_col ∧ ‖euc4FstCLM (tr.H_inv q)‖ < 1 ∧ ‖euc4SndCLM (tr.H_inv q) - w_in‖ < 1 / 16) :
    ∃ (w : Euc 2) (u : ClosedD2), ‖w‖ ≤ 1 ∧ T (s2bCollarOutPt isB_col θ w δ_v) = C.disc.core u := by
  let q : ClosedD2 → Euc4 := fun w_in => s2bCollarOutPt isB_col θ w_in.1 δ_v
  have hq_cont : Continuous q :=
    (caseASep07A_continuous_collarOutPt_w isB_col θ δ_v).comp continuous_subtype_val
  have hf_cont : Continuous (fun w_in : ClosedD2 => euc4SndCLM (tr.H_inv (q w_in))) :=
    euc4SndCLM.continuous.comp
      (tr.hHinv_cd.continuousOn.comp_continuous hq_cont
        (fun w_in => (hcol w_in.1 (mem_closedBall_zero_iff.mp w_in.2)).1))
  obtain ⟨w, hsnd_zero⟩ := caseASep07A_nearId_has_zero
    (fun w_in : ClosedD2 => euc4SndCLM (tr.H_inv (q w_in))) hf_cont (fun w_in => by
      have hq := hcol w_in.1 (mem_closedBall_zero_iff.mp w_in.2)
      linarith [hq.2.2])
  have hqw := hcol w.1 (mem_closedBall_zero_iff.mp w.2)
  let z_inv : Euc4 := tr.H_inv (q w)
  let u_star : ClosedD2 := ⟨euc4FstCLM z_inv, mem_closedBall_zero_iff.mpr hqw.2.1.le⟩
  have hz_inv_eq : z_inv = euc2ProdToEuc4 (u_star.1, 0) := by
    have hpair : euc4ToEuc2Prod z_inv = (u_star.1, 0) :=
      Prod.ext rfl hsnd_zero
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z_inv, hpair]
  refine ⟨w.1, u_star, mem_closedBall_zero_iff.mp w.2, ?_⟩
  rw [← tr.hCHinv (q w) hqw.1]
  have hcore : C.disc.extMap z_inv = C.disc.core u_star := by
    rw [hz_inv_eq]
    exact discCoreMap4D_eq_core C.disc u_star
  exact hcore

/-- **RED-ALERT THEOREM (`caseASep_wideGlobalPlan_forces_all_caseA`)**:
ANY `W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B` — with ZERO extra hypotheses on glued
necks `GN`, Voronoi escape, or shell radii — unconditionally forces EVERY selected puncture to be
Case-A (`(Sel.partner p.1 p.2).1.2.1.isRight = false`)! -/
theorem caseASep_wideGlobalPlan_forces_all_caseA
    {η η_cap η_pre2 η_sep η_tor η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    (W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B) :
    ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false := by
  intro p
  by_contra hnot
  have hyB : (Sel.partner p.1 p.2).1.2.1.isRight = true := by
    cases h : (Sel.partner p.1 p.2).1.2.1.isRight <;> simp_all
  let y := (Sel.partner p.1 p.2).1
  let t := s2bParBranchTorusIdx y
  let y_opp := s2bBranchOfTor sep.hG_eq t (!y.2.1.isRight)
  have hopp_false : (!y.2.1.isRight) = false := by rw [hyB]; rfl
  have hy_opp_ne : y_opp ≠ y := by
    intro h
    have h1 := congrArg (fun z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => z.2.1.isRight) h
    rw [s2bBranchOfTor_isRight, hyB] at h1
    simp at h1
  have hp := W.old.hp_params p
  have hθ : ‖rotAngle2D (W.old.τ_star p) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hδ_col : W.old.ε_s p < W.old.δ_col_opp t y.2.1.isRight := by
    have h := W.old.hShell_col_opp p; dsimp only [t, y]; linarith [hp.hεt0_pos]
  obtain ⟨w, u_star, hw, hhit⟩ := caseASep07A_collar_slice_hits_core (W.old.tr y_opp)
    (!y.2.1.isRight) (rotAngle2D (W.old.τ_star p) torusAntiE0) (W.old.ε_s p) (fun w_in hwin => by
      have hq := (W.old.hδcol_opp t y.2.1.isRight).2.2 hθ hwin hp.hεs0 hδ_col
      exact ⟨hq.1, hq.2.2.1, hq.2.2.2.2⟩)
  have htor_eq : (S1.t y_opp.1).torusMap (s2bParBranchTorusIdx y_opp).2.1 =
      (S1.t t.1).torusMap t.2.1 :=
    congrArg (fun u : SwarmV5.SwarmStage1ParPunctureIdx S1 => (S1.t u.1).torusMap u.2.1)
      (s2bParBranchTorusIdx_branchOfTor sep.hG_eq t (!y.2.1.isRight))
  rw [htor_eq, hopp_false] at hhit
  obtain ⟨z, hz_full, hz_eq⟩ := caseASep07A_widePinchedA_hits_collarOutPt hp hw
  have hTEnd_eq : cdxUltra25_widePlanTEnd W.old p false z = (G.C y_opp).disc.core u_star := by
    change (S1.t t.1).torusMap t.2.1
      (cdxUltra25_widePinchedA (W.old.τ_star p) (W.old.φ_star p) (W.old.s_star p)
        (W.old.ε_s p) (W.old.ε_t0 p) (W.old.ε_t1 p) false z) = _
    rw [hz_eq, hhit]
  exact Set.disjoint_left.mp (W.core_other p false y_opp hy_opp_ne)
    ⟨z, hz_full, hTEnd_eq⟩ ⟨u_star, rfl⟩

/-- `CdxUltra25JointWideCoreEntry sep` silently implies `CdxUltra25BSelectedCaseA sep`! -/
theorem caseASep_jointWideCoreEntry_implies_selectedCaseA
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    (h : CdxUltra25JointWideCoreEntry sep) : CdxUltra25BSelectedCaseA sep := by
  obtain ⟨G, Sel, _, _, W, _, _, _, _⟩ := h
  exact ⟨G, Sel, caseASep_wideGlobalPlan_forces_all_caseA W⟩

/-- GPT's `CdxUltra25BNoPuncturesOrCoreEntry sep` unconditionally implies `CdxUltra25BSelectedCaseA sep`! -/
theorem caseASep_noPuncturesOrCoreEntry_implies_selectedCaseA
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    (h : CdxUltra25BNoPuncturesOrCoreEntry sep) : CdxUltra25BSelectedCaseA sep := by
  rcases h with ⟨G, Sel, hEmpty⟩ | hJoint
  · refine ⟨G, Sel, fun p => ?_⟩
    exact False.elim ((Finset.eq_empty_iff_forall_notMem.mp (hEmpty p.1)) p.2.1 p.2.2)
  · exact caseASep_jointWideCoreEntry_implies_selectedCaseA hJoint

/-- `CdxUltra25BNoPuncturesOrCoreEntry sep` forces collectively embedded, pairwise-disjoint B-cores
in `M \ Z_open` (realizing `μ = 0` geometrically, strictly stronger than BKKPR Prop. 16.2 Fig. 16.12). -/
theorem caseASep_noPuncturesOrCoreEntry_implies_B_embedded_generic
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    (h : CdxUltra25BNoPuncturesOrCoreEntry sep) :
    ∃ G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep),
      ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
        x.2.1.isRight = true → y.2.1.isRight = true →
        (G.C x).disc.core u = (G.C y).disc.core v → (x, u) = (y, v) := by
  obtain ⟨G, Sel, hCaseA⟩ := caseASep_noPuncturesOrCoreEntry_implies_selectedCaseA h
  exact ⟨G, (cdxUltra25_preferred_puncture_selection_iff G (fun z => z.2.1.isRight)).mp
    ⟨Sel, fun z u => hCaseA ⟨z, u⟩⟩⟩

end WideGlobalPlanCollapse

#print axioms caseASep_wideGlobalPlan_forces_all_caseA
#print axioms caseASep_jointWideCoreEntry_implies_selectedCaseA
#print axioms caseASep_noPuncturesOrCoreEntry_implies_selectedCaseA
#print axioms caseASep_noPuncturesOrCoreEntry_implies_B_embedded_generic

end Poincare4DModern.Core
