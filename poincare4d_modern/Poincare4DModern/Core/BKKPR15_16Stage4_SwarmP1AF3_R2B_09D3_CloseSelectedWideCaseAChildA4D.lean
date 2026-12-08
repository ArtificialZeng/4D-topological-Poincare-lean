import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09D1B_ChildACloseSpecV3_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09D2_SharpWidePlanAndAvoidBody4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WireChildA4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_31_UniformNormalCorridor4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_24_ReserveChildACorridor4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_23_SelectedWideExactLongitude4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16G_CaseAGluedEntry4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_17_BumpedLongitudeEntry4D

/-!
# Frontier #3 `Sub2.5` `ChildA` — Module R2B_09D3: Unconditional Closure of `ChildA` on Actual Selected-Wide Case-A Bodies (`k = 0`)
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_09D3_CloseSelectedWideCaseAChildA4D`)

Inhabits `R2BSub25ChildAShellSpecV3 D.Body` (`R2B_09D1A`) on an ACTUAL selected-wide Case-A body
`D : CdxUltra25SelectedWideBodyData Sel` (over the ORIGINAL generic family `G`, with ZERO
pre-thinning of `G` and ZERO assumed shell/corridor specs!) and applies `r2b_09d1b_sub25_childA_of_specV3`
(`R2B_09D1B`) to close literal `Extra05ESub25ChildAData D.Body` unconditionally (`k = 0`)!

## Proof Architecture (Modular Two-Stage Closed Reservation + Sharp Vertical-Slab Shell Exclusion)
1. **Pre-`W` geometry (`R2B09D3PreWData`, `Z_pre`)**:
   - Fixes `ρ_B`, Voronoi `V`, and opposite collar transitions `tr_opp y` BEFORE `W`.
   - For each label `m : Qv.Q.S.κ`, computes positive terminal-slab clearance `δ_term m ∈ (0, 1/8]`,
     positive horizontal floor `lam m ≤ min_{t → m} ρ_t * (2 * r2bTauMin Sel y_t)`, inner-disc
     clearance `(r_cl m, δ_in m)`, and generic-core clearance `r_cor_lo m ∈ [max r_cl (3/4), 1)`.
   - For each Case-A torus `t`, computes `r_nT t ∈ [r_cor_lo m, 1)` certifying `θ`-proximity
     `|(torusThickInvTheta (tr_opp.H q)) 1 + sin((1/8) * (snd q) 0)| < r2bTauMin Sel y / 32` and
     fixed-band `|torusThickInvV (tr_opp.H q) 1| < 1/4`, sets `r_hiT t := (r_nT t + 1) / 2`,
     and extracts pre-`W` `(c_LT t, δ_entT t)` from `r2b_09b_exists_straightened_entry`.
   - Forms the single closed, locally-finite, Stage-1-clear, core/seam-clear pre-corridor `Z_pre`
     covering BOTH every 3-leg `C`-curve corridor on `[r_nT, r_hiT]` AND every compact vertical
     `τ`-slab on `[r_nT, 1 - c_LT / 64]`.
2. **Sharp wide plan `W₀` + post-`W₀` entry reservation (`R2B09D3PostWData`, `K_entry_union`)**:
   - Builds `W₀` via `r2b_09d2_exists_wideGlobalPlan_sharp_limitClear` honoring `a_Zpre`, `a_Vinj`,
     `δ_entT / 2`, and optional caller `a_Zres`, `b_extra`.
   - Builds `E_p(sgn) : R2BChildAEntryBundle` for BOTH `sgn : Bool`, forms compact-per-branch closed
     `K_entry_union := ⋃ y, ⋃ p → y, ⋃ sgn : Bool, (G.C y_opp).disc.extMap '' (Q_p(sgn) '' K_ent)`,
     and verifies `Disjoint K_entry_union (cdxUltra25_genericCoreSeamUnion G)`.
   - Reserves `Z_all := Z_pre ∪ K_entry_union ∪ Z_extra_res` via `W := cdx25p1_widePlan_reserve W₀ Z_all`
     (unchanged `W.old`!), builds `GN`, and builds `B` via `r2b_09d2_exists_wideBodyData_avoid` so EVERY
     kept base AND EVERY glued neck clears `Z_all`!
3. **Exact `R2BSub25ChildAShellSpecV3 D.Body` & `k = 0` `ChildA` closure**:
   - `hCompactSlab_clear_body` follows from `Z_pre` clearing every kept base, glued neck, and shell.
   - `hEntryImg_clear_body` follows from `K_entry_union` clearing every kept base and glued neck, plus
     vertical-slab shell exclusion `r2b_09d3_verticalSlab_clear_shell` clearing EVERY wide shell `p'`.
   - Exports `r2b_09d3_exists_selectedWide_caseA_body_and_childA_reserve`,
     `r2b_09d3_exists_selectedWide_caseA_body_and_childA`,
     `r2b_09d3_selectedWide_caseA_body_and_childA_of_closedLoc`, and
     `r2b_09d3_round1_of_selectedWide_caseA_and_direct_meridians`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-! ## Section 1: Analytic `sin`-Slope, `θ`-Proximity Collar & Vertical-Slab Shell Exclusion -/

section ThetaProxAndShellExclusion

private lemma r2b_09d3_abs_sub_le_two_abs_sin_sub {a b : ℝ} (ha : |a| ≤ 1 / 4) (hb : |b| ≤ 1 / 4) :
    |a - b| ≤ 2 * |Real.sin a - Real.sin b| := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · obtain ⟨c, ⟨hca, hcb⟩, hslope⟩ :=
      exists_hasDerivAt_eq_slope Real.sin Real.cos hlt
        (fun x _ => Real.continuous_sin.continuousAt.continuousWithinAt)
        (fun x _ => Real.hasDerivAt_sin x)
    have hc_abs : |c| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp hb).2]⟩
    have hc_cos : (1 / 2 : ℝ) ≤ Real.cos c := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := c)
      have hsq : c ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [abs_le.mp hc_abs]
      linarith
    have hdiff : Real.sin b - Real.sin a = Real.cos c * (b - a) := by
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope; exact hslope.symm
    have hpos : 0 < b - a := sub_pos.mpr hlt
    rw [abs_sub_comm a b, abs_sub_comm (Real.sin a) (Real.sin b),
      abs_of_pos hpos, hdiff, abs_of_pos (mul_pos (by linarith) hpos)]
    nlinarith
  · simp
  · obtain ⟨c, ⟨hcb, hca⟩, hslope⟩ :=
      exists_hasDerivAt_eq_slope Real.sin Real.cos hgt
        (fun x _ => Real.continuous_sin.continuousAt.continuousWithinAt)
        (fun x _ => Real.hasDerivAt_sin x)
    have hc_abs : |c| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [(abs_le.mp hb).1], by linarith [(abs_le.mp ha).2]⟩
    have hc_cos : (1 / 2 : ℝ) ≤ Real.cos c := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := c)
      have hsq : c ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [abs_le.mp hc_abs]
      linarith
    have hdiff : Real.sin a - Real.sin b = Real.cos c * (a - b) := by
      rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hslope; exact hslope.symm
    have hpos : 0 < a - b := sub_pos.mpr hgt
    rw [abs_of_pos hpos, hdiff, abs_of_pos (mul_pos (by linarith) hpos)]
    nlinarith

omit [SecondCountableTopology M] in
/-- For any B-side collar transition `tr`, picks `r_θ ∈ [r_lo, 1)` where every `q` with
`r_θ < ‖fst q‖ ≤ 1, ‖snd q‖ ≤ 1` lies in `tr.W_col`, stays in the fixed band `|torusThickInvV (tr.H q) 1| < 1/4`,
and satisfies `|(torusThickInvTheta (tr.H q)) 1 + sin((1/8) * (snd q) 0)| < η_θ`. -/
theorem r2b_09d3_exists_theta_prox_radius
    {T : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C : SmoothCap4D b} (tr : S2BCollarTransition T V_inj C true)
    {r_lo η_θ : ℝ} (hr0 : 1 / 2 ≤ r_lo) (hr1 : r_lo < 1) (hη0 : 0 < η_θ) :
    ∃ r_θ : ℝ, r_lo ≤ r_θ ∧ r_θ < 1 ∧
      ∀ q : Euc4, r_θ < ‖euc4FstCLM q‖ → ‖euc4FstCLM q‖ ≤ 1 → ‖euc4SndCLM q‖ ≤ 1 →
        q ∈ tr.W_col ∧
        |torusThickInvV (tr.H q) 1| < 1 / 4 ∧
        |(torusThickInvTheta (tr.H q)) 1 + Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0)| < η_θ := by
  let fV : Euc4 → ℝ := fun q => |torusThickInvV (tr.H q) 1|
  let fθ : Euc4 → ℝ := fun q => |(torusThickInvTheta (tr.H q)) 1 + Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0)|
  have hV_cd : ContDiffOn ℝ ∞ (fun q => torusThickInvV (tr.H q)) tr.W_col :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).comp
      tr.hH_cd (fun q hq => tr.hV_sub_dom (tr.hH_mapsTo hq))
  have hΘ_cd : ContDiffOn ℝ ∞ (fun q => torusThickInvTheta (tr.H q)) tr.W_col :=
    (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).comp
      tr.hH_cd (fun q hq => tr.hV_sub_dom (tr.hH_mapsTo hq))
  have hfV : ContinuousOn fV tr.W_col :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hV_cd.continuousOn).abs
  have hfθ : ContinuousOn fθ tr.W_col :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hΘ_cd.continuousOn).add
      (Real.continuous_sin.comp (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous))).continuousOn).abs
  let U : Set Euc4 := (tr.W_col ∩ fV ⁻¹' Set.Iio (1 / 4)) ∩ fθ ⁻¹' Set.Iio η_θ
  have hUo : IsOpen U :=
    (hfθ.mono inter_subset_left).isOpen_inter_preimage
      (hfV.isOpen_inter_preimage tr.hW_open isOpen_Iio) isOpen_Iio
  have hSub : s2bAttachingCompact ⊆ U := by
    intro q hq
    have hq' : ‖euc4FstCLM q‖ = 1 ∧ ‖euc4SndCLM q‖ ≤ 1 := hq
    let p : attachingRegion :=
      ⟨(⟨euc4FstCLM q, mem_closedBall_zero_iff.mpr hq'.1.le⟩,
        ⟨euc4SndCLM q, mem_closedBall_zero_iff.mpr hq'.2⟩),
        mem_sphere_zero_iff_norm.mpr hq'.1⟩
    have hqp : handleToEuc4 p.1 = q := euc2ProdToEuc4_euc4ToEuc2Prod q
    have hHp : tr.H q = torusBasisBMap p := by rw [← hqp, tr.hH_att p]; rfl
    refine ⟨⟨tr.hAtt_sub hq, ?_⟩, ?_⟩
    · change |torusThickInvV (tr.H q) 1| < 1 / 4
      rw [hHp]; exact (cdxUltra25_basisB_normal_small p).trans_lt (by norm_num)
    · change |(torusThickInvTheta (tr.H q)) 1 + Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0)| < η_θ
      rw [hHp]
      have hΘ_eq : torusThickInvTheta (torusBasisBMap p) =
          rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 := by
        unfold torusBasisBMap
        exact (torusThickInv_leftInverse
          (by rw [norm_rotAngle2D, norm_torusAntiE0])
          (mem_sphere_zero_iff_norm.mp p.2)
          (by rw [norm_rotAngle2D, norm_torusAntiE0])).1
      rw [hΘ_eq, rotAngle2D_torusAntiE0]
      change |(-Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0)) + Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0)| < η_θ
      simpa using hη0
  obtain ⟨d, hd0, hd_sub⟩ := s2bAttachingCompact_isCompact.exists_thickening_subset_open hUo hSub
  let r_θ : ℝ := max r_lo (1 - d / 2)
  refine ⟨r_θ, le_max_left _ _, max_lt hr1 (by linarith), fun q hq0 hq1 hq2 => ?_⟩
  let u := euc4FstCLM q
  let v := euc4SndCLM q
  have hu0 : 0 < ‖u‖ := lt_trans (lt_of_lt_of_le (by norm_num) (hr0.trans (le_max_left _ _))) hq0
  let q1 := euc2ProdToEuc4 (‖u‖⁻¹ • u, v)
  have hq1_att : q1 ∈ s2bAttachingCompact := by
    change ‖(euc4ToEuc2Prod q1).1‖ = 1 ∧ ‖(euc4ToEuc2Prod q1).2‖ ≤ 1
    dsimp only [q1]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le),
      inv_mul_cancel₀ hu0.ne']
    exact ⟨rfl, hq2⟩
  have hqU : q ∈ U := by
    apply hd_sub
    refine Metric.mem_thickening_iff.mpr ⟨q1, hq1_att, ?_⟩
    rw [dist_eq_norm, ← euc2ProdToEuc4_euc4ToEuc2Prod q]
    have hdist := norm_euc2ProdToEuc4_sub_le u v (‖u‖⁻¹ • u) v
    have hn : ‖u - ‖u‖⁻¹ • u‖ = 1 - ‖u‖ := by
      rw [show u - ‖u‖⁻¹ • u = (1 - ‖u‖⁻¹) • u by module,
        norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ((one_le_inv₀ hu0).mpr hq1)),
        neg_sub, sub_mul, inv_mul_cancel₀ hu0.ne', one_mul]
    rw [hn, sub_self, norm_zero, add_zero] at hdist
    have hgt : 1 - d / 2 < ‖u‖ := (le_max_right r_lo (1 - d / 2)).trans_lt hq0
    exact hdist.trans_lt (by linarith)
  exact ⟨hqU.1.1, hqU.1.2, hqU.2⟩

private lemma r2b_09d3_torusMap_eq_of_idx_eq
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {t₁ t₂ : SwarmV5.SwarmStage1ParPunctureIdx S1} (h : t₁ = t₂) (v : Euc4) :
    (S1.t t₁.1).torusMap t₁.2.1 v = (S1.t t₂.1).torusMap t₂.2.1 v := by
  cases h; rfl

/-- **Vertical `τ`-Slab Wide-Shell Exclusion (`r2b_09d3_verticalSlab_clear_shell`)**:
Under `R2BSharpShellBounds W.old`, any `q ∈ tr.W_col` in the fixed band and `θ`-proximity collar
lying inside `p`'s vertical `τ`-slab `|(snd q) 0 - 8 * τ_star p| < r2bTauMin Sel y` and outside `p`'s
own pinched shell misses EVERY wide shell `cdxUltra25_widePlanTEnd W.old p' sgn' '' swarmFullThickTorus4D`! -/
theorem r2b_09d3_verticalSlab_clear_shell
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
    (hSharp : R2BSharpShellBounds W.old)
    (hCaseA : ∀ q : S2BPuncIdx Sel, (Sel.partner q.1 q.2).1.2.1.isRight = false)
    (hWideV : ∀ (q : S2BPuncIdx Sel) (sgn : Bool),
      cdxUltra25_widePinchedA (W.old.τ_star q) (W.old.φ_star q) (W.old.s_star q)
        (W.old.ε_s q) (W.old.ε_t0 q) (W.old.ε_t1 q) sgn '' swarmFullThickTorus4D ⊆
        V.V_inj (s2bParBranchTorusIdx (Sel.partner q.1 q.2).1))
    (p : S2BPuncIdx Sel) (sgn_p : Bool)
    (tr : S2BCollarTransition
      ((S1.t (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).2.1)
      (V.V_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1))
      (G.C (s2bOppBranch (Sel.partner p.1 p.2).1)) true)
    (q : Euc4) (hq_W : q ∈ tr.W_col)
    (hq_fb : |torusThickInvV (tr.H q) 1| ≤ 1 / 4)
    (hq_θ : |(torusThickInvTheta (tr.H q)) 1 + Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0)| <
      r2bTauMin Sel (Sel.partner p.1 p.2).1 / 32)
    (hq_snd : ‖euc4SndCLM q‖ < 15 / 16)
    (hq_slab : |(euc4SndCLM q) 0 - 8 * W.old.τ_star p| < r2bTauMin Sel (Sel.partner p.1 p.2).1)
    (hq_notOwn : tr.H q ∉
      s2bShellPinched false (W.old.τ_star p) (W.old.φ_star p) (W.old.s_star p)
        (W.old.ε_s p) (W.old.ε_t0 p) (W.old.ε_t1 p) sgn_p '' swarmFullThickTorus4D)
    (p' : S2BPuncIdx Sel) (sgn' : Bool) (hOwn : p' = p → sgn' = sgn_p) :
    (G.C (s2bOppBranch (Sel.partner p.1 p.2).1)).disc.extMap q ∉
      cdxUltra25_widePlanTEnd W.old p' sgn' '' swarmFullThickTorus4D := by
  let y := (Sel.partner p.1 p.2).1
  let y' := (Sel.partner p'.1 p'.2).1
  let t_y := s2bParBranchTorusIdx y
  let t' := s2bParBranchTorusIdx y'
  rintro ⟨u, hu, hEq⟩
  have hGH : (G.C (s2bOppBranch y)).disc.extMap q = (S1.t t_y.1).torusMap t_y.2.1 (tr.H q) :=
    (tr.hGH q hq_W).symm
  let v' : Euc4 := cdxUltra25_widePinchedA (W.old.τ_star p') (W.old.φ_star p') (W.old.s_star p')
    (W.old.ε_s p') (W.old.ε_t0 p') (W.old.ε_t1 p') sgn' u
  have hEq' : (S1.t t'.1).torusMap t'.2.1 v' = (S1.t t_y.1).torusMap t_y.2.1 (tr.H q) := by
    exact hEq.trans hGH
  have hv'_V : v' ∈ V.V_inj t' := hWideV p' sgn' ⟨u, hu, rfl⟩
  have htr_V : tr.H q ∈ V.V_inj t_y := tr.hV_sub_inj (tr.hH_mapsTo hq_W)
  by_cases ht : t' = t_y
  · have hv'_Vy : v' ∈ V.V_inj t_y := ht ▸ hv'_V
    have hEq_tor : (S1.t t_y.1).torusMap t_y.2.1 v' = (S1.t t_y.1).torusMap t_y.2.1 (tr.H q) :=
      (r2b_09d3_torusMap_eq_of_idx_eq ht v').symm.trans hEq'
    have hEq_z : tr.H q = v' := (V.hVinj_inj t_y hv'_Vy htr_V hEq_tor).symm
    have hInWide : tr.H q ∈
        cdxUltra25_widePinchedA (W.old.τ_star p') (W.old.φ_star p') (W.old.s_star p')
          (W.old.ε_s p') (W.old.ε_t0 p') (W.old.ε_t1 p') sgn' '' swarmFullThickTorus4D :=
      ⟨u, hu, hEq_z.symm⟩
    have hInOld : tr.H q ∈
        s2bShellPinched false (W.old.τ_star p') (W.old.φ_star p') (W.old.s_star p')
          (W.old.ε_s p') (W.old.ε_t0 p') (W.old.ε_t1 p') sgn' '' swarmFullThickTorus4D :=
      ((cdx25p1_bumped_image_mem_iff_of_fixedBand _ _ _ _ _ _ _ _ _ hq_fb).2).mp hInWide
    by_cases hp' : p' = p
    · subst hp'
      rw [hOwn rfl] at hInOld
      exact hq_notOwn hInOld
    · have hy_eq : y' = y := by
        have h1 := s2b_eq_branchOfTor_of_torusIdx (y := y') (t := t_y) ht
        have h2 := s2b_eq_branchOfTor_of_torusIdx (y := y) (t := t_y) rfl
        rw [hCaseA p'] at h1; rw [hCaseA p] at h2
        exact h1.trans h2.symm
      rw [s2bShellPinched_image_fullThick] at hInOld
      obtain ⟨w, hw, hwEq⟩ := hInOld
      have hw_open := s2b_fullThick_sub_openDom hw
      let ang' : ℝ := W.old.τ_star p' + W.old.ε_t1 p' * (tgReflY2D (!sgn') (torusThickInvV w)) 1
      have hΘ_tr : torusThickInvTheta (tr.H q) = rotAngle2D ang' torusAntiE0 := by
        rw [← hwEq]
        unfold s2bShellMid
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hvb := s2b_shellMid_v_bounds (W.old.hp_params p') sgn' hw_open
        let r' := 1 + W.old.ε_s p' + W.old.ε_t0 p' * (tgReflY2D (!sgn') (torusThickInvV w)) 0
        have hr'_pos : 0 < r' := by dsimp only [r']; linarith [hvb.1]
        have hv_norm : ‖r' • rotAngle2D (W.old.s_star p') (torusThickInvPhi w)‖ = r' := by
          rw [norm_smul, Real.norm_of_nonneg hr'_pos.le, norm_rotAngle2D,
            (s2b_torusThickInv_unit hw_open.1).2, mul_one]
        have hv0 : |(r' • rotAngle2D (W.old.s_star p') (torusThickInvPhi w)) 0| < 2 := by
          rw [← Real.norm_eq_abs]
          exact ((PiLp.norm_apply_le (r' • rotAngle2D (W.old.s_star p') (torusThickInvPhi w)) (0 : Fin 2)).trans_eq hv_norm).trans_lt
            (by linarith [hvb.2.2.1])
        have hv1 : |(r' • rotAngle2D (W.old.s_star p') (torusThickInvPhi w)) 1| < 2 := by
          rw [← Real.norm_eq_abs]
          exact ((PiLp.norm_apply_le (r' • rotAngle2D (W.old.s_star p') (torusThickInvPhi w)) (1 : Fin 2)).trans_eq hv_norm).trans_lt
            (by linarith [hvb.2.2.1])
        exact (torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
          (by rw [norm_rotAngle2D, norm_neg, (s2b_torusThickInv_unit hw_open.1).1]) hv0 hv1).1
      have hq_θ' : |Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0) - Real.sin ang'| < r2bTauMin Sel y / 32 := by
        have h1 : |(-Real.sin ang') + Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0)| < r2bTauMin Sel y / 32 := by
          rw [hΘ_tr, rotAngle2D_torusAntiE0] at hq_θ
          exact hq_θ
        rwa [show -Real.sin ang' + Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0) =
            Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0) - Real.sin ang' by ring] at h1
      have ha_bd : |(1 / 8 : ℝ) * (euc4SndCLM q) 0| ≤ 1 / 4 := by
        have h0 : |(euc4SndCLM q) 0| ≤ 15 / 16 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM q) 0).trans hq_snd.le
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
      have hw1_le : |(tgReflY2D (!sgn') (torusThickInvV w)) 1| ≤ 1 := by
        have : |(tgReflY2D (!sgn') (torusThickInvV w)) 1| = |(torusThickInvV w) 1| := by
          cases sgn' <;> simp [tgReflY2D]
        rw [this]; exact (s2b_fullThick_v_le_one hw).2
      have hb_bd : |ang'| ≤ 1 / 4 := by
        have hhp := W.old.hp_params p'
        have h1 := abs_add_le (W.old.τ_star p') (W.old.ε_t1 p' * (tgReflY2D (!sgn') (torusThickInvV w)) 1)
        rw [abs_mul, abs_of_pos hhp.hεt1_pos] at h1
        have hτ' := hSharp.toTight.hτ_tight p'
        have hε1 : W.old.ε_t1 p' ≤ 1 / 1024 := by linarith [hhp.hεt1_le, hhp.hεs_le]
        dsimp only [ang']; nlinarith [h1, hτ', hε1, hw1_le, hhp.hεt1_pos]
      have hmvt := r2b_09d3_abs_sub_le_two_abs_sin_sub ha_bd hb_bd
      have hang_lt : |(1 / 8 : ℝ) * (euc4SndCLM q) 0 - ang'| < r2bTauMin Sel y / 16 := by
        linarith only [hmvt, hq_θ']
      have hεt1'_le : W.old.ε_t1 p' ≤ r2bTauMin Sel y / 16 := by
        have h := hSharp.hεt1_le16 p'
        change W.old.ε_t1 p' ≤ W.old.τ_min y' / 16 at h
        rw [hSharp.hτ_min_eq, hy_eq] at h; exact h
      have hdiff_p' : |ang' - W.old.τ_star p'| ≤ r2bTauMin Sel y / 16 := by
        have heq : ang' - W.old.τ_star p' = W.old.ε_t1 p' * (tgReflY2D (!sgn') (torusThickInvV w)) 1 := by
          dsimp only [ang']; ring
        rw [heq, abs_mul, abs_of_pos (W.old.hp_params p').hεt1_pos]
        nlinarith [hw1_le, hεt1'_le, (W.old.hp_params p').hεt1_pos]
      have hdiff_p : |(1 / 8 : ℝ) * (euc4SndCLM q) 0 - W.old.τ_star p| < r2bTauMin Sel y / 8 := by
        have heq : (euc4SndCLM q) 0 - 8 * W.old.τ_star p = 8 * ((1 / 8 : ℝ) * (euc4SndCLM q) 0 - W.old.τ_star p) := by ring
        have h1 : |8 * ((1 / 8 : ℝ) * (euc4SndCLM q) 0 - W.old.τ_star p)| < r2bTauMin Sel y := by
          rw [← heq]; exact hq_slab
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h1
        linarith only [h1]
      have hstar_lt : |W.old.τ_star p - W.old.τ_star p'| < r2bTauMin Sel y / 4 := by
        have h1 : |W.old.τ_star p - W.old.τ_star p'| ≤
            |(1 / 8 : ℝ) * (euc4SndCLM q) 0 - W.old.τ_star p| +
            |(1 / 8 : ℝ) * (euc4SndCLM q) 0 - ang'| + |ang' - W.old.τ_star p'| := by
          have ha := abs_add_le (W.old.τ_star p - (1 / 8 : ℝ) * (euc4SndCLM q) 0)
            ((1 / 8 : ℝ) * (euc4SndCLM q) 0 - W.old.τ_star p')
          have hb := abs_add_le ((1 / 8 : ℝ) * (euc4SndCLM q) 0 - ang') (ang' - W.old.τ_star p')
          rw [sub_add_sub_cancel] at ha hb
          rw [abs_sub_comm (W.old.τ_star p) ((1 / 8 : ℝ) * (euc4SndCLM q) 0)] at ha
          linarith only [ha, hb]
        linarith only [h1, hdiff_p, hang_lt, hdiff_p']
      have hsep : r2bTauMin Sel y ≤ |W.old.τ_p p - W.old.τ_p p'| := by
        have h := hSharp.hτ_sep p p' hy_eq.symm (Ne.symm hp')
        rwa [hSharp.hτ_min_eq] at h
      have hcl_p : |W.old.τ_star p - W.old.τ_p p| < r2bTauMin Sel y / 4 := by
        have h := hSharp.hτ_close p; rwa [hSharp.hτ_min_eq] at h
      have hcl_p' : |W.old.τ_star p' - W.old.τ_p p'| < r2bTauMin Sel y / 4 := by
        have h := hSharp.hτ_close p'
        change |W.old.τ_star p' - W.old.τ_p p'| < W.old.τ_min y' / 4 at h
        rw [hSharp.hτ_min_eq, hy_eq] at h; exact h
      have hstar_gt : r2bTauMin Sel y / 2 < |W.old.τ_star p - W.old.τ_star p'| := by
        have htri : |W.old.τ_p p - W.old.τ_p p'| ≤
            |W.old.τ_p p - W.old.τ_star p| + |W.old.τ_star p - W.old.τ_star p'| + |W.old.τ_star p' - W.old.τ_p p'| := by
          have ha := abs_add_le (W.old.τ_p p - W.old.τ_star p) (W.old.τ_star p - W.old.τ_p p')
          have hb := abs_add_le (W.old.τ_star p - W.old.τ_star p') (W.old.τ_star p' - W.old.τ_p p')
          rw [sub_add_sub_cancel] at ha hb; linarith only [ha, hb]
        rw [abs_sub_comm (W.old.τ_p p) (W.old.τ_star p)] at htri
        linarith only [htri, hsep, hcl_p, hcl_p']
      linarith only [hstar_lt, hstar_gt, (r2bTauMin_bounds Sel y).1]
  · have h1 : (S1.t t'.1).torusMap t'.2.1 v' ∈ V.U_tor t' := V.hVinj_Utor t' ⟨v', hv'_V, rfl⟩
    have h2 : (S1.t t_y.1).torusMap t_y.2.1 (tr.H q) ∈ V.U_tor t_y := V.hVinj_Utor t_y ⟨tr.H q, htr_V, rfl⟩
    exact Set.disjoint_left.mp (V.hUtor_pw ht) h1 (hEq'.symm ▸ h2)

private lemma r2b_09d3_verticalSlab_clear_shell_cast
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V V0 : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
    (hV_eq : V = V0)
    (hSharp : R2BSharpShellBounds W.old)
    (hCaseA : ∀ q : S2BPuncIdx Sel, (Sel.partner q.1 q.2).1.2.1.isRight = false)
    (hWideV : ∀ (q : S2BPuncIdx Sel) (sgn : Bool),
      cdxUltra25_widePinchedA (W.old.τ_star q) (W.old.φ_star q) (W.old.s_star q)
        (W.old.ε_s q) (W.old.ε_t0 q) (W.old.ε_t1 q) sgn '' swarmFullThickTorus4D ⊆
        V.V_inj (s2bParBranchTorusIdx (Sel.partner q.1 q.2).1))
    (p : S2BPuncIdx Sel) (sgn_p : Bool)
    {y0 : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (hpy0 : (Sel.partner p.1 p.2).1 = y0)
    (tr : S2BCollarTransition
      ((S1.t (s2bParBranchTorusIdx y0).1).torusMap (s2bParBranchTorusIdx y0).2.1)
      (V0.V_inj (s2bParBranchTorusIdx y0)) (G.C (s2bOppBranch y0)) true)
    (q : Euc4) (hq_W : q ∈ tr.W_col)
    (hq_fb : |torusThickInvV (tr.H q) 1| ≤ 1 / 4)
    (hq_θ : |(torusThickInvTheta (tr.H q)) 1 + Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0)| <
      r2bTauMin Sel y0 / 32)
    (hq_snd : ‖euc4SndCLM q‖ < 15 / 16)
    (hq_slab : |(euc4SndCLM q) 0 - 8 * W.old.τ_star p| < r2bTauMin Sel y0)
    (hq_notOwn : tr.H q ∉
      s2bShellPinched false (W.old.τ_star p) (W.old.φ_star p) (W.old.s_star p)
        (W.old.ε_s p) (W.old.ε_t0 p) (W.old.ε_t1 p) sgn_p '' swarmFullThickTorus4D)
    (p' : S2BPuncIdx Sel) (sgn' : Bool) (hOwn : p' = p → sgn' = sgn_p) :
    (G.C (s2bOppBranch y0)).disc.extMap q ∉
      cdxUltra25_widePlanTEnd W.old p' sgn' '' swarmFullThickTorus4D := by
  subst hV_eq; subst hpy0
  exact r2b_09d3_verticalSlab_clear_shell hSharp hCaseA hWideV p sgn_p tr q
    hq_W hq_fb hq_θ hq_snd hq_slab hq_notOwn p' sgn' hOwn

end ThetaProxAndShellExclusion

/-! ## Section 2: Pre-`W` Case-A Corridor, Inner Clearances, ParRoom & Entry-Bundle Helpers -/

section CaseAPreCorridor

private lemma r2b_09d3_parTorus_target_finite
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (m : Qv.Q.S.κ) :
    {t : SwarmV5.SwarmStage1ParPunctureIdx S1 | S1.parTorusLabel t.1 t.2.1 t.2.2 = m}.Finite := by
  let K_m : Set M := (Qv.Q.cornerChart m).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4
  have hKm_cpt : IsCompact K_m :=
    (isCompact_closedBall (0 : Euc4) 4).image_of_continuousOn
      ((Qv.Q.cornerChart m).chart.scaledEmbed_contMDiffOn (Qv.Q.cornerChart m).scale_four.le).continuousOn
  have hKfin : {k : Qv.Q.S.κ | ((S1.T k).stage.toThickened.thickening ∩ K_m).Nonempty}.Finite :=
    extra05E_lf_finite_inter_compact (s2b_stage1_thickening_lf S1) hKm_cpt
  refine (hKfin.biUnion fun k _ => Set.finite_range
    (fun j : {j : Fin (S1.C k).g // S1.isParTorus k j} =>
      (⟨k, j⟩ : SwarmV5.SwarmStage1ParPunctureIdx S1))).subset ?_
  rintro ⟨k, j, hpar⟩ hm
  change S1.parTorusLabel k j hpar = m at hm
  refine mem_biUnion ?_ ⟨⟨j, hpar⟩, rfl⟩
  cases hk : S1.kind k j with
  | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  | parallelTorus l sgn α ρ hα hρ0 hρ hbasisA _ =>
    obtain ⟨hl, _, _, _⟩ := S1.parTorus_eq_of_kind k j hk hpar
    have hlm : l = m := hl.symm.trans hm; subst hlm
    have hpt_T : (S1.t k).torusMap j (torusBasisAMap extra05E_baseAttPt) ∈ (S1.T k).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq k]
      exact Or.inr (mem_iUnion.mpr ⟨j, torusBasisAMap extra05E_baseAttPt, extra05E_torusBasisAMap_baseAtt_mem, rfl⟩)
    have hpt_Km : (S1.t k).torusMap j (torusBasisAMap extra05E_baseAttPt) ∈ K_m := by
      have h4 : (S1.t k).torusMap j (torusBasisAMap extra05E_baseAttPt) =
          (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusBasisAMap extra05E_baseAttPt)) := by
        rw [hbasisA extra05E_baseAttPt,
          ← (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).basisA_eq extra05E_baseAttPt,
          (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap_eq]
      rw [h4]
      refine ⟨swarmParTorusMap sgn α ρ (torusBasisAMap extra05E_baseAttPt), ?_, rfl⟩
      rcases (modelPuncturedTorus4D_subset_swarmFullThickTorus4D extra05E_torusBasisAMap_baseAtt_mem) with
        ⟨θ, φ, v, hθ, hφ, hv, hEq⟩
      rw [hEq]
      have hv0 : |v 0| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans hv).trans_lt (by norm_num)
      have hv1 : |v 1| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans hv).trans_lt (by norm_num)
      exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0_cliffRhoSq_swarmParTorusMap sgn hα hρ0 hρ hθ hφ hv0 hv1).2)
    exact ⟨_, hpt_T, hpt_Km⟩

private lemma r2b_09d3_MB1_outer_clear_inner
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) {r_min : ℝ} (hr_min : r_min < 1) :
    ∃ (r_cl δ_in : ℝ), max r_min (3 / 4 : ℝ) ≤ r_cl ∧ r_cl < 1 ∧ 0 < δ_in ∧
      (∀ m : Qv.Q.S.κ,
        Disjoint
          ((sep.M_B1 l).disc.framing '' {p : StandardHandle | r_cl ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4})
          ((sep.M_B1 m).disc.core '' {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2})) ∧
      Disjoint
        ((sep.M_B1 l).disc.framing '' {p : StandardHandle | r_cl ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4})
        ((sep.M_B1 l).disc.framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(q.2 : Euc 2)‖ ≤ δ_in}) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let Z_in : Set M := ⋃ m : Qv.Q.S.κ, (sep.M_B1 m).disc.core '' {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2}
  have hZin_cl : IsClosed Z_in := by
    have hlf : LocallyFinite (fun m : Qv.Q.S.κ => (sep.M_B1 m).disc.core '' {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2}) :=
      (s2b_sep_MB1_lf sep).subset fun m => (Set.image_subset_range _ _).trans (sep.M_B1 m).disc.range_core_subset
    exact hlf.isClosed_iUnion fun m =>
      (((isClosed_le continuous_subtype_val.norm continuous_const).isCompact).image (sep.M_B1 m).disc.core.continuous).isClosed
  let C34 : Set ClosedD2 := {v : ClosedD2 | ‖(v : Euc 2)‖ ≤ 3 / 4}
  have hC34_cpt : IsCompact C34 := (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
  have hOuter : Disjoint ((sep.M_B1 l).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1 ∧ p.2 ∈ C34}) Z_in := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp1, _⟩, rfl⟩ hz
    obtain ⟨m, w, hw, hwEq⟩ := mem_iUnion.mp hz
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
    have hBdy : (sep.M_B1 l).disc.framing p ∈ v0AllCapBdy Qv :=
      mem_iUnion.mpr ⟨l, Or.inr ⟨q, ((sep.M_B1 l).disc.agrees_boundary q).symm⟩⟩
    exact Set.disjoint_left.mp (r2b_MB1_inner58_clear_capBdy sep m)
      ⟨w, (hw : ‖(w : Euc 2)‖ ≤ 1 / 2).trans (by norm_num : (1 / 2 : ℝ) ≤ 5 / 8), hwEq⟩ hBdy
  obtain ⟨r_cl, hrcl_ge, hrcl_lt1, hDisj_Zin⟩ :=
    cdx25p1_compact_normal_band_clear_closed (sep.M_B1 l) C34 hC34_cpt Z_in hZin_cl hOuter
      (max_lt hr_min (by norm_num : (3 / 4 : ℝ) < 1))
  let K_out : Set M := (sep.M_B1 l).disc.framing '' {p : StandardHandle | r_cl ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4}
  have hKout_cl : IsClosed K_out :=
    (((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const)).isCompact.image
      (sep.M_B1 l).disc.framing.continuous).isClosed
  have hDisj_m : ∀ m : Qv.Q.S.κ, Disjoint K_out ((sep.M_B1 m).disc.core '' {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2}) :=
    fun m => hDisj_Zin.mono_right (subset_iUnion (fun m' : Qv.Q.S.κ =>
      (sep.M_B1 m').disc.core '' {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2}) m)
  let B_bad : Set StandardHandle := (sep.M_B1 l).disc.framing ⁻¹' K_out ∩ {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 1 / 2}
  have hBbad_cl : IsClosed B_bad :=
    (hKout_cl.preimage (sep.M_B1 l).disc.framing.continuous).inter
      (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const)
  have hBbad_pos : ∀ q ∈ B_bad, 0 < ‖(q.2 : Euc 2)‖ := by
    intro q hq
    by_contra hle
    have hq0 : q.2 = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _)))
    have hcore : (sep.M_B1 l).disc.framing q = (sep.M_B1 l).disc.core q.1 := by
      change (sep.M_B1 l).disc.framing (q.1, q.2) = _; rw [hq0]; rfl
    exact Set.disjoint_left.mp (hDisj_m l) hq.1 ⟨q.1, hq.2, hcore.symm⟩
  obtain ⟨δ_in, hδin0, hDisj_self⟩ :
      ∃ δ_in : ℝ, 0 < δ_in ∧ Disjoint K_out ((sep.M_B1 l).disc.framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(q.2 : Euc 2)‖ ≤ δ_in}) := by
    by_cases hne : B_bad.Nonempty
    · obtain ⟨q₀, hq₀, hmin⟩ := hBbad_cl.isCompact.exists_isMinOn hne
        ((continuous_subtype_val.comp continuous_snd).norm.continuousOn :
          ContinuousOn (fun q : StandardHandle => ‖(q.2 : Euc 2)‖) B_bad)
      refine ⟨‖(q₀.2 : Euc 2)‖ / 2, half_pos (hBbad_pos q₀ hq₀), ?_⟩
      rw [Set.disjoint_left]
      rintro _ hK ⟨q, hq, rfl⟩
      have hle : ‖(q₀.2 : Euc 2)‖ ≤ ‖(q.2 : Euc 2)‖ := hmin ⟨hK, hq.1⟩
      linarith [hq.2, hBbad_pos q₀ hq₀]
    · refine ⟨1 / 4, by norm_num, ?_⟩
      rw [Set.disjoint_left]; rintro _ hK ⟨q, hq, rfl⟩; exact hne ⟨q, hK, hq.1⟩
  exact ⟨r_cl, δ_in, hrcl_ge, hrcl_lt1, hδin0, hDisj_m, hDisj_self⟩

private lemma r2b_09d3_generic_cores_clear_terminal_slab
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    (G : Cdx25p1CorridorGenericFamily sep) (m : Qv.Q.S.κ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧
      Disjoint ((sep.M_B1 m).disc.framing '' {p : StandardHandle |
        (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ |(p.2 : Euc 2) 1| ≤ δ})
        (⋃ z, Set.range (G.C z).disc.core) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let Z : Set M := ⋃ z, Set.range (G.C z).disc.core
  have hZcl : IsClosed Z :=
    (G.lf.subset fun z => (G.C z).disc.range_core_subset).isClosed_iUnion
      fun z => (isCompact_range (G.C z).disc.core.continuous).isClosed
  let B : Set StandardHandle := (sep.M_B1 m).disc.framing ⁻¹' Z ∩ {p | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}
  have hBcl : IsClosed B := (hZcl.preimage (sep.M_B1 m).disc.framing.continuous).inter
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm)
  have hP (p : StandardHandle) (hp : p ∈ B) : 0 < |(p.2 : Euc 2) 1| := by
    refine abs_pos.mpr fun he => ?_
    have hslab : (sep.M_B1 m).disc.framing p ∈ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) :=
      Or.inl (Or.inr ⟨p, ⟨hp.2, he⟩, rfl⟩)
    obtain ⟨z, hz⟩ := mem_iUnion.mp hp.1
    exact Set.disjoint_left.mp (G.core_disj z) hz (Or.inr (mem_iUnion.mpr ⟨m, Or.inr hslab⟩))
  by_cases hne : B.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hBcl.isCompact.exists_isMinOn hne
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)).abs.continuousOn
    let δ := min (1 / 8 : ℝ) (|(p.2 : Euc 2) 1| / 2)
    refine ⟨δ, lt_min (by norm_num) (half_pos (hP p hp)), min_le_left _ _, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ hqZ
    have hle : |(p.2 : Euc 2) 1| ≤ |(q.2 : Euc 2) 1| := hmin ⟨hqZ, hq.1⟩
    have hge : |(q.2 : Euc 2) 1| ≤ |(p.2 : Euc 2) 1| / 2 := hq.2.trans (min_le_right _ _)
    linarith [hP p hp]
  · refine ⟨1 / 8, by norm_num, le_rfl, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ hqZ; exact hne ⟨q, hqZ, hq.1⟩

private def r2bBNormalCorridor (lam δ : ℝ) : Set ClosedD2 :=
  {v | ‖(v : Euc 2)‖ ≤ 3 / 4 ∧ (lam ≤ (v : Euc 2) 0 ∨ |(v : Euc 2) 1| ≤ δ)}

private lemma r2bBNormalCorridor_compact (lam δ : ℝ) : IsCompact (r2bBNormalCorridor lam δ) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
    (continuous_subtype_val : Continuous (Subtype.val : ClosedD2 → Euc 2))
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
    (continuous_subtype_val : Continuous (Subtype.val : ClosedD2 → Euc 2))
  exact ((isClosed_le continuous_subtype_val.norm continuous_const).inter
    ((isClosed_le continuous_const h0).union (isClosed_le h1.abs continuous_const))).isCompact

private lemma r2b_09d3_oppBranch_inj
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1} :
    Function.Injective (s2bOppBranch (S1 := S1) (hG_eq := sep.hG_eq)) := by
  intro y₁ y₂ hEq
  have hinv (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : s2bOppBranch (s2bOppBranch y) = y := by
    rcases y with ⟨k, ⟨j | j, h⟩⟩ <;> rfl
  rw [← hinv y₁, ← hinv y₂, hEq]

private lemma r2b_09d3_isClosed_entryUnion
    {X : Type*} [TopologicalSpace X] [T2Space X] {Idx PIdx : Type}
    (partner : PIdx → Idx)
    (hfin : ∀ y : Idx, {p : PIdx | partner p = y}.Finite)
    (U : Idx → Set X) (hlf : LocallyFinite U)
    (Kp : PIdx → Set X) (hcpt : ∀ p, IsCompact (Kp p))
    (hsub : ∀ y : Idx, (⋃ p : {p : PIdx // partner p = y}, Kp p.1) ⊆ U y) :
    IsClosed (⋃ y : Idx, ⋃ p : {p : PIdx // partner p = y}, Kp p.1) := by
  refine (hlf.subset hsub).isClosed_iUnion fun y => ?_
  have : Finite {p : PIdx // partner p = y} := (hfin y).to_subtype
  exact (isCompact_iUnion fun p : {p : PIdx // partner p = y} => hcpt p.1).isClosed

private lemma r2b_09d3_parBdry_sub_stage1
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x).map ⊆ (S1.T x.1).stage.toThickened.thickening := by
  rintro _ ⟨q, rfl⟩
  rw [S1.stage1_thickening_eq x.1]
  right
  refine mem_iUnion.mpr ⟨(s2bParBranchTorusIdx x).2.1, ?_⟩
  rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩
  · exact ⟨torusBasisAMap q, s2bCollarOutPt_mem_model false q, rfl⟩
  · exact ⟨torusBasisBMap q, s2bCollarOutPt_mem_model true q, rfl⟩

private lemma r2b_09d3_parRoom_caseA
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (t_y : SwarmV5.SwarmStage1ParPunctureIdx S1)
    (s_val : ℝ) (hs_t : |s_val| ≤ 1 / 64) (δ_t_m : ℝ) (hδtm0 : 0 ≤ δ_t_m) (hδtm : δ_t_m ≤ 1 / 4) :
    let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
    let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
    let sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
    let o_y : ℝ := -(8 * α_y)
    let v1_s : ℝ := o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s_val)
    (∀ w : Euc 2, ‖w‖ < 15 / 16 →
      ‖(WithLp.toLp 2 ![ρ_y * w 0, o_y + (if sgn_y then -ρ_y else ρ_y) * w 1] : Euc 2)‖ ≤ 3 / 4) ∧
    (∀ w : Euc 2, ‖w‖ < 15 / 16 → o_y + (if sgn_y then -ρ_y else ρ_y) * w 1 < 0) ∧
    ((1 / 4 : ℝ) ^ 2 + max (v1_s ^ 2) (δ_t_m ^ 2) < (3 / 4 : ℝ) ^ 2) := by
  intro α_y ρ_y sgn_y o_y v1_s
  have hS1 := hClear.1 t_y
  have hα0 : 0 < α_y := hS1.1
  have hα200 : α_y ≤ 1 / 200 := hS1.2.1
  have hρ8 : ρ_y ≤ α_y / 8 := hS1.2.2.1
  have hρ0 : 0 < ρ_y := (S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2).2.1
  have hsgn_abs : |if sgn_y then -ρ_y else ρ_y| = ρ_y := by cases sgn_y <;> simp [abs_of_pos hρ0]
  refine ⟨fun w hw => ?_, fun w hw => ?_, ?_⟩
  · have hw0 : |w 0| ≤ 15 / 16 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw.le
    have hw1 : |w 1| ≤ 15 / 16 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw.le
    have h0 : |ρ_y * w 0| ≤ 1 / 1600 := by rw [abs_mul, abs_of_pos hρ0]; nlinarith
    have h1 : |o_y + (if sgn_y then -ρ_y else ρ_y) * w 1| ≤ 1 / 16 := by
      have ht := abs_add_le o_y ((if sgn_y then -ρ_y else ρ_y) * w 1)
      rw [abs_mul, hsgn_abs] at ht
      have ho : |o_y| = 8 * α_y := by dsimp only [o_y]; rw [abs_neg, abs_of_pos (by linarith)]
      nlinarith
    have hsq : ‖(WithLp.toLp 2 ![ρ_y * w 0, o_y + (if sgn_y then -ρ_y else ρ_y) * w 1] : Euc 2)‖ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
      nlinarith [abs_nonneg (ρ_y * w 0), abs_nonneg (o_y + (if sgn_y then -ρ_y else ρ_y) * w 1)]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![ρ_y * w 0, o_y + (if sgn_y then -ρ_y else ρ_y) * w 1] : Euc 2)]
  · have hw1 : |w 1| ≤ 15 / 16 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw.le
    have hm : |(if sgn_y then -ρ_y else ρ_y) * w 1| ≤ ρ_y := by rw [abs_mul, hsgn_abs]; nlinarith
    linarith [(abs_le.mp hm).2]
  · have hv1 : |v1_s| ≤ 1 / 16 := by
      have ht := abs_add_le o_y ((if sgn_y then -ρ_y else ρ_y) * (8 * s_val))
      rw [abs_mul, hsgn_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at ht
      have ho : |o_y| = 8 * α_y := by dsimp only [o_y]; rw [abs_neg, abs_of_pos (by linarith)]
      nlinarith
    have hv1_sq : v1_s ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [abs_le.mp hv1]
    have hδ_sq : δ_t_m ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
    have hmax : max (v1_s ^ 2) (δ_t_m ^ 2) ≤ (1 / 4 : ℝ) ^ 2 := max_le (hv1_sq.trans (by norm_num)) hδ_sq
    nlinarith

private def r2b_09d3_repackEntryBundle
    {T : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C : SmoothCap4D b} {isB : Bool} {tr : S2BCollarTransition T V_inj C (!isB)}
    {τ φ s ε_s ε_t0 ε_t1 : ℝ} {sgn : Bool} {r_n r_hi η₁ η₂ c₀ : ℝ}
    (E : R2BChildAEntryBundle (isB := isB) tr τ φ s ε_s ε_t0 ε_t1 sgn r_n r_hi η₁)
    (hc : E.c_Lam = c₀) (hη : η₁ ≤ η₂) :
    R2BChildAEntryBundle (isB := isB) tr τ φ s ε_s ε_t0 ε_t1 sgn r_n r_hi η₂ where
  c_Lam := c₀
  hc_pos := hc ▸ E.hc_pos
  hc_le_half := hc ▸ E.hc_le_half
  hc_le_gap := hc ▸ E.hc_le_gap
  U_Q := E.U_Q
  hUQ_open := E.hUQ_open
  hKent_UQ := E.hKent_UQ
  hQ_cd := hc ▸ E.hQ_cd
  hQ_bdy := hc ▸ E.hQ_bdy
  hQ_prod := hc ▸ E.hQ_prod
  hQ_bij := hc ▸ E.hQ_bij
  hQ_bounds := fun z h1 h2 h3 =>
    let hb := (hc ▸ E.hQ_bounds) z h1 h2 h3
    ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1.trans_le hη, hb.2.2.2.2⟩
  hQ_core_inj := hc ▸ E.hQ_core_inj
  hQ_core_gt := hc ▸ E.hQ_core_gt

private def r2b_09d3_transportEntryBundle
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Cdx25p1CorridorGenericFamily sep}
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    (tr_opp : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      S2BCollarTransition ((S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1)
        (V.V_inj (s2bParBranchTorusIdx y)) (G.C (s2bOppBranch y)) (!y.2.1.isRight))
    {y y' : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} (hy : y = y')
    {τ φ s ε_s ε_t0 ε_t1 : ℝ} {sgn : Bool} {r_n r_hi η₁ η₂ c₀ : ℝ}
    (E : R2BChildAEntryBundle (isB := y'.2.1.isRight) (tr_opp y') τ φ s ε_s ε_t0 ε_t1 sgn r_n r_hi η₁)
    (hc : E.c_Lam = c₀) (hη : η₁ ≤ η₂) :
    R2BChildAEntryBundle (isB := y.2.1.isRight) (tr_opp y) τ φ s ε_s ε_t0 ε_t1 sgn r_n r_hi η₂ := by
  subst hy
  exact r2b_09d3_repackEntryBundle E hc hη

private lemma r2b_09d3_transportEntryBundle_cLam
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Cdx25p1CorridorGenericFamily sep}
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    (tr_opp : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      S2BCollarTransition ((S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1)
        (V.V_inj (s2bParBranchTorusIdx y)) (G.C (s2bOppBranch y)) (!y.2.1.isRight))
    {y y' : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} (hy : y = y')
    {τ φ s ε_s ε_t0 ε_t1 : ℝ} {sgn : Bool} {r_n r_hi η₁ η₂ c₀ : ℝ}
    (E : R2BChildAEntryBundle (isB := y'.2.1.isRight) (tr_opp y') τ φ s ε_s ε_t0 ε_t1 sgn r_n r_hi η₁)
    (hc : E.c_Lam = c₀) (hη : η₁ ≤ η₂) :
    (r2b_09d3_transportEntryBundle tr_opp hy E hc hη).c_Lam = c₀ := by
  subst hy; rfl

private lemma r2b_09d3_extMap_straightEntry_eq_of_branch_eq
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Cdx25p1CorridorGenericFamily sep}
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    (tr_opp : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      S2BCollarTransition ((S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1)
        (V.V_inj (s2bParBranchTorusIdx y)) (G.C (s2bOppBranch y)) (!y.2.1.isRight))
    {y y' : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} (hy : y = y')
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (c_Lam : ℝ) (z : Euc4) :
    (G.C (s2bOppBranch y)).disc.extMap
      (r2b_09b_straightEntryMap (tr_opp y) τ φ s ε_s ε_t0 ε_t1 sgn c_Lam z) =
    (G.C (s2bOppBranch y')).disc.extMap
      (r2b_09b_straightEntryMap (tr_opp y') τ φ s ε_s ε_t0 ε_t1 sgn c_Lam z) := by
  subst hy; rfl

private lemma r2b_09d3_cast_tor_prop {α : Type*} {P : α → Prop} {a b : α} (h : a = b) (hp : P a) : P b :=
  h ▸ hp

private def r2b_09d3_transportEntryBundle_tor
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Cdx25p1CorridorGenericFamily sep}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    (tr_opp : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      S2BCollarTransition ((S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1)
        (V.V_inj (s2bParBranchTorusIdx y)) (G.C (s2bOppBranch y)) (!y.2.1.isRight))
    {t₁ t₂ : SwarmV5.SwarmStage1ParPunctureIdx S1} (ht : t₁ = t₂)
    {τ φ s ε_s ε_t0 ε_t1 : ℝ} {sgn : Bool} {r_n r_hi : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ}
    (E : R2BChildAEntryBundle (isB := (s2bBranchOfTor sep.hG_eq t₁ false).2.1.isRight)
      (tr_opp (s2bBranchOfTor sep.hG_eq t₁ false)) τ φ s ε_s ε_t0 ε_t1 sgn
      (r_n t₁) (r_hi t₁) (r2bTauMin Sel (s2bBranchOfTor sep.hG_eq t₁ false) / 4)) :
    R2BChildAEntryBundle (isB := (s2bBranchOfTor sep.hG_eq t₂ false).2.1.isRight)
      (tr_opp (s2bBranchOfTor sep.hG_eq t₂ false)) τ φ s ε_s ε_t0 ε_t1 sgn
      (r_n t₂) (r_hi t₂) (r2bTauMin Sel (s2bBranchOfTor sep.hG_eq t₂ false) / 4) := by
  subst ht; exact E

private lemma r2b_09d3_transportEntryBundle_tor_cLam
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Cdx25p1CorridorGenericFamily sep}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    (tr_opp : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      S2BCollarTransition ((S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1)
        (V.V_inj (s2bParBranchTorusIdx y)) (G.C (s2bOppBranch y)) (!y.2.1.isRight))
    {t₁ t₂ : SwarmV5.SwarmStage1ParPunctureIdx S1} (ht : t₁ = t₂)
    {τ φ s ε_s ε_t0 ε_t1 : ℝ} {sgn : Bool} {r_n r_hi : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ}
    (E : R2BChildAEntryBundle (isB := (s2bBranchOfTor sep.hG_eq t₁ false).2.1.isRight)
      (tr_opp (s2bBranchOfTor sep.hG_eq t₁ false)) τ φ s ε_s ε_t0 ε_t1 sgn
      (r_n t₁) (r_hi t₁) (r2bTauMin Sel (s2bBranchOfTor sep.hG_eq t₁ false) / 4)) :
    (r2b_09d3_transportEntryBundle_tor tr_opp ht E).c_Lam = E.c_Lam := by
  subst ht; rfl

end CaseAPreCorridor

/-! ## Section 3A: Pre-`W` Geometric Bundle (`R2B09D3PreWData`) -/

section ModularSelectedWideCaseA

set_option maxHeartbeats 2400000

/-- Flat, non-dependent pre-`W` data bundle (13 fields, free `η`, ZERO `Prop` fields). -/
private structure R2B09D3PreWData
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) where
  ρ_B : Qv.Q.S.κ → ℝ
  V : S2BParTorusVoronoiData η Qv hLift S1
  lam : Qv.Q.S.κ → ℝ
  r_col_max : Qv.Q.S.κ → ℝ
  r_cl : Qv.Q.S.κ → ℝ
  δ_in : Qv.Q.S.κ → ℝ
  δ_term : Qv.Q.S.κ → ℝ
  r_cor_lo : Qv.Q.S.κ → ℝ
  r_nT : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ
  r_hiT : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ
  c_LT : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ
  δ_entT : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ
  r_hi_lab : Qv.Q.S.κ → ℝ

private def r2b09D3ZPre
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (Pre : R2B09D3PreWData Qv hLift S1) : Set M :=
  ⋃ m : Qv.Q.S.κ, (sep.M_B1 m).disc.framing '' {p : StandardHandle |
    Pre.r_cor_lo m ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ Pre.r_hi_lab m ∧
    p.2 ∈ r2bBNormalCorridor (Pre.lam m / 2) (Pre.δ_term m)}

/-- Pure-`Prop` pre-`W` specification bundle (no `mk.injEq` / `noConfusion` generated). -/
private structure R2B09D3PreWProps
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCaps Qv hLift)
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Cdx25p1CorridorGenericFamily sep)
    (Sel : Extra05EPunctureSelection G)
    (Pre : R2B09D3PreWData Qv hLift S1) : Prop where
  hρB_cl : IsClosed (s2bThinCapBdyB Qv Pre.ρ_B)
  hρB_disj : ∀ k j, S1.isParTorus k j →
    Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv Pre.ρ_B)
  hlam_pos : ∀ m, 0 < Pre.lam m
  hlam_le : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, y.2.1.isRight = false →
    Pre.lam (r2bChildATargetLabel sep y) ≤
      S1.parTorusRho (s2bParBranchTorusIdx y).1 (s2bParBranchTorusIdx y).2.1 (s2bParBranchTorusIdx y).2.2 *
        (2 * r2bTauMin Sel y)
  hlam_le1024 : ∀ m, Pre.lam m ≤ 1 / 1024
  hrcol_le_max : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, y.2.1.isRight = false →
    G.r_col (s2bOppBranch y) ≤ Pre.r_col_max (r2bChildATargetLabel sep y)
  hrcl_ge : ∀ m, max (Pre.r_col_max m) (3 / 4 : ℝ) ≤ Pre.r_cl m
  hδin0 : ∀ m, 0 < Pre.δ_in m
  hNear_mB : ∀ l m,
    Disjoint
      ((sep.M_B1 l).disc.framing '' {p : StandardHandle | Pre.r_cl l ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4})
      ((sep.M_B1 m).disc.core '' {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2})
  hNear_self : ∀ l,
    Disjoint
      ((sep.M_B1 l).disc.framing '' {p : StandardHandle | Pre.r_cl l ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4})
      ((sep.M_B1 l).disc.framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(q.2 : Euc 2)‖ ≤ Pre.δ_in l})
  hδterm0 : ∀ m, 0 < Pre.δ_term m
  hδterm8 : ∀ m, Pre.δ_term m ≤ 1 / 8
  hrcorlo_ge : ∀ m, Pre.r_cl m ≤ Pre.r_cor_lo m
  hCorLo_disj : ∀ m,
    Disjoint ((sep.M_B1 m).disc.framing '' {p : StandardHandle |
      Pre.r_cor_lo m ≤ ‖(p.1 : Euc 2)‖ ∧ p.2 ∈ r2bBNormalCorridor (Pre.lam m / 2) (Pre.δ_term m)})
      (⋃ z, Set.range (G.C z).disc.core)
  hrnT_ge : ∀ t, Pre.r_cor_lo (r2bChildATargetLabel sep (s2bBranchOfTor sep.hG_eq t false)) ≤ Pre.r_nT t
  hrnT_lt : ∀ t, Pre.r_nT t < Pre.r_hiT t
  hrhiT_lt1 : ∀ t, Pre.r_hiT t < 1
  hcLT0 : ∀ t, 0 < Pre.c_LT t
  hcLT_half : ∀ t, Pre.c_LT t ≤ 1 / 2
  hcLT_gap : ∀ t, Pre.c_LT t ≤ Pre.r_hiT t - Pre.r_nT t
  hδentT0 : ∀ t, 0 < Pre.δ_entT t
  hθT : ∀ t (q : Euc4), Pre.r_nT t < ‖euc4FstCLM q‖ → ‖euc4FstCLM q‖ ≤ 1 → ‖euc4SndCLM q‖ ≤ 1 →
    let y := s2bBranchOfTor sep.hG_eq t false
    let tr := cdxAstra25_oppositeTransition (G := G) Pre.V y
    q ∈ tr.W_col ∧ |torusThickInvV (tr.H q) 1| < 1 / 4 ∧
    |(torusThickInvTheta (tr.H q)) 1 + Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0)| <
      r2bTauMin Sel y / 32
  hEntT : ∀ t {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
    |τ| ≤ 1 / 32 → |φ| ≤ 1 / 64 → |s| ≤ 1 / 64 → ε_s + 3 * ε_t0 < Pre.δ_entT t →
    ∀ sgn : Bool,
      let y := s2bBranchOfTor sep.hG_eq t false
      ∃ E : R2BChildAEntryBundle (isB := y.2.1.isRight) (cdxAstra25_oppositeTransition (G := G) Pre.V y)
        τ φ s ε_s ε_t0 ε_t1 sgn (Pre.r_nT t) (Pre.r_hiT t) (r2bTauMin Sel y / 4), E.c_Lam = Pre.c_LT t
  hrhilab_lt1 : ∀ m, Pre.r_hi_lab m < 1
  hrhiT_le_lab : ∀ t, max (Pre.r_hiT t) (1 - Pre.c_LT t / 64) ≤
    Pre.r_hi_lab (r2bChildATargetLabel sep (s2bBranchOfTor sep.hG_eq t false))
  hZpre_cl : IsClosed (r2b09D3ZPre sep Pre)
  hZpre_stage : ∀ k, Disjoint (r2b09D3ZPre sep Pre) (S1.T k).stage.toThickened.thickening
  hZpre_core : Disjoint (r2b09D3ZPre sep Pre) (cdxUltra25_genericCoreSeamUnion G)

private lemma r2b_09d3_exists_preWData
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Cdx25p1CorridorGenericFamily sep)
    (Sel : Extra05EPunctureSelection G) :
    ∃ Pre : R2B09D3PreWData Qv hLift S1, R2B09D3PreWProps outCaps sep G Sel Pre := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let TorIdx := SwarmV5.SwarmStage1ParPunctureIdx S1
  obtain ⟨ρ_B, _, hρB_cl, hρB_disj⟩ := s2b_exists_bB_thin_rho Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hClear.1
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  let tr_opp (y : Idx) : S2BCollarTransition
      ((S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1)
      (V.V_inj (s2bParBranchTorusIdx y)) (G.C (s2bOppBranch y)) (!y.2.1.isRight) :=
    cdxAstra25_oppositeTransition (G := G) V y
  let targFin (m : Qv.Q.S.κ) : Finset TorIdx :=
    (r2b_09d3_parTorus_target_finite Qv hLift S1 m).toFinset
  have htarg_mem (m : Qv.Q.S.κ) (t : TorIdx) : t ∈ targFin m ↔ S1.parTorusLabel t.1 t.2.1 t.2.2 = m :=
    (r2b_09d3_parTorus_target_finite Qv hLift S1 m).mem_toFinset
  let lam (m : Qv.Q.S.κ) : ℝ :=
    if hne : (targFin m).Nonempty then
      (targFin m).inf' hne (fun t =>
        S1.parTorusRho t.1 t.2.1 t.2.2 * (2 * r2bTauMin Sel (s2bBranchOfTor sep.hG_eq t false)))
    else 1 / 1024
  have hlam_pos (m : Qv.Q.S.κ) : 0 < lam m := by
    dsimp only [lam]; split_ifs with hne
    · rw [Finset.lt_inf'_iff hne]; intro t _
      exact mul_pos (S1.parTorus_bounds t.1 t.2.1 t.2.2).2.1
        (by linarith [(r2bTauMin_bounds Sel (s2bBranchOfTor sep.hG_eq t false)).1])
    · norm_num
  have hlam_le (y : Idx) (hyA : y.2.1.isRight = false) :
      lam (r2bChildATargetLabel sep y) ≤
        S1.parTorusRho (s2bParBranchTorusIdx y).1 (s2bParBranchTorusIdx y).2.1 (s2bParBranchTorusIdx y).2.2 *
          (2 * r2bTauMin Sel y) := by
    let t := s2bParBranchTorusIdx y
    let m := r2bChildATargetLabel sep y
    have ht_in : t ∈ targFin m := (htarg_mem m t).mpr rfl
    have hy_eq : s2bBranchOfTor sep.hG_eq t false = y := by
      have h := s2b_eq_branchOfTor_of_torusIdx (y := y) (t := t) rfl
      rw [hyA] at h; exact h.symm
    dsimp only [lam]; rw [dite_eq_left ⟨t, ht_in⟩]
    simpa only [hy_eq] using Finset.inf'_le
      (fun t' : TorIdx => S1.parTorusRho t'.1 t'.2.1 t'.2.2 * (2 * r2bTauMin Sel (s2bBranchOfTor sep.hG_eq t' false)))
      ht_in
  have hlam_le1024 (m : Qv.Q.S.κ) : lam m ≤ 1 / 1024 := by
    dsimp only [lam]; split_ifs with hne
    · obtain ⟨t, ht⟩ := hne
      refine (Finset.inf'_le _ ht).trans ?_
      have hρ := (S1.parTorus_bounds t.1 t.2.1 t.2.2).2
      have hτ := r2bTauMin_bounds Sel (s2bBranchOfTor sep.hG_eq t false)
      nlinarith
    · exact le_rfl
  let r_col_max (m : Qv.Q.S.κ) : ℝ :=
    if hne : (targFin m).Nonempty then
      (targFin m).sup' hne (fun t => G.r_col (s2bBranchOfTor sep.hG_eq t true))
    else 3 / 4
  have hrcolMax_lt1 (m : Qv.Q.S.κ) : r_col_max m < 1 := by
    dsimp only [r_col_max]; split_ifs with hne
    · exact (Finset.sup'_lt_iff hne).mpr fun t _ => (G.hr_col _).2
    · norm_num
  have hrcol_le_max (y : Idx) (hyA : y.2.1.isRight = false) :
      G.r_col (s2bOppBranch y) ≤ r_col_max (r2bChildATargetLabel sep y) := by
    let t := s2bParBranchTorusIdx y
    let m := r2bChildATargetLabel sep y
    have ht_in : t ∈ targFin m := (htarg_mem m t).mpr rfl
    have hy_opp : s2bOppBranch y = s2bBranchOfTor sep.hG_eq t true := by
      have h := s2b_eq_branchOfTor_of_torusIdx (y := y) (t := t) rfl
      rw [hyA] at h
      conv_lhs => rw [h]
      exact s2bOppBranch_branchOfTor sep.hG_eq t false
    dsimp only [r_col_max]; rw [dite_eq_left ⟨t, ht_in⟩, hy_opp]
    exact Finset.le_sup' (fun t' : TorIdx => G.r_col (s2bBranchOfTor sep.hG_eq t' true)) ht_in
  choose r_cl δ_in hrcl_ge hrcl_lt1 hδin0 hNear_mB hNear_self using fun m =>
    r2b_09d3_MB1_outer_clear_inner sep m (hrcolMax_lt1 m)
  choose δ_term hδterm0 hδterm8 hTerm_disj using fun m =>
    r2b_09d3_generic_cores_clear_terminal_slab G m
  have hCorLo_ex (m : Qv.Q.S.κ) :
      ∃ r_lo : ℝ, r_cl m ≤ r_lo ∧ r_lo < 1 ∧
        Disjoint ((sep.M_B1 m).disc.framing '' {p : StandardHandle |
          r_lo ≤ ‖(p.1 : Euc 2)‖ ∧ p.2 ∈ r2bBNormalCorridor (lam m / 2) (δ_term m)})
          (⋃ z, Set.range (G.C z).disc.core) := by
    let Z_cores : Set M := ⋃ z, Set.range (G.C z).disc.core
    have hZcores_cl : IsClosed Z_cores :=
      (G.lf.subset fun z => (G.C z).disc.range_core_subset).isClosed_iUnion
        fun z => (isCompact_range (G.C z).disc.core.continuous).isClosed
    have hPos := cdx25p1_B_normal_trace_clear_generic_cores (G := G) hFull m
      {v : ClosedD2 | lam m / 2 ≤ (v : Euc 2) 0}
      (fun _ _ _ v hv hv0 => by have hh : lam m / 2 ≤ (v : Euc 2) 0 := hv; linarith [hlam_pos m])
    have hBdy : Disjoint ((sep.M_B1 m).disc.framing ''
        {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1 ∧ p.2 ∈ r2bBNormalCorridor (lam m / 2) (δ_term m)}) Z_cores := by
      rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hp1, hpC⟩, rfl⟩ hz
      rcases hpC.2 with h0 | h1
      · exact Set.disjoint_left.mp hPos ⟨p, ⟨hp1, h0⟩, rfl⟩ hz
      · exact Set.disjoint_left.mp (hTerm_disj m) ⟨p, ⟨by linarith, h1⟩, rfl⟩ hz
    exact cdx25p1_compact_normal_band_clear_closed (sep.M_B1 m)
      (r2bBNormalCorridor (lam m / 2) (δ_term m)) (r2bBNormalCorridor_compact _ _)
      Z_cores hZcores_cl hBdy (hrcl_lt1 m)
  choose r_cor_lo hrcorlo_ge hrcorlo_lt1 hCorLo_disj using hCorLo_ex
  let yA (t : TorIdx) : Idx := s2bBranchOfTor sep.hG_eq t false
  have hyA_lab (t : TorIdx) : r2bChildATargetLabel sep (yA t) = S1.parTorusLabel t.1 t.2.1 t.2.2 := by
    have h := s2bParBranchTorusIdx_branchOfTor sep.hG_eq t false
    change S1.parTorusLabel (s2bParBranchTorusIdx (yA t)).1 (s2bParBranchTorusIdx (yA t)).2.1
      (s2bParBranchTorusIdx (yA t)).2.2 = _
    rw [h]
  have hTorGeom_ex (t : TorIdx) :
      ∃ (r_n r_hi c_L δ_ent : ℝ),
        r_cor_lo (r2bChildATargetLabel sep (yA t)) ≤ r_n ∧ r_n < r_hi ∧ r_hi < 1 ∧
        0 < c_L ∧ c_L ≤ 1 / 2 ∧ c_L ≤ r_hi - r_n ∧ 0 < δ_ent ∧
        (∀ q : Euc4, r_n < ‖euc4FstCLM q‖ → ‖euc4FstCLM q‖ ≤ 1 → ‖euc4SndCLM q‖ ≤ 1 →
          q ∈ (tr_opp (yA t)).W_col ∧ |torusThickInvV ((tr_opp (yA t)).H q) 1| < 1 / 4 ∧
          |(torusThickInvTheta ((tr_opp (yA t)).H q)) 1 + Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0)| <
            r2bTauMin Sel (yA t) / 32) ∧
        (∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
          |τ| ≤ 1 / 32 → |φ| ≤ 1 / 64 → |s| ≤ 1 / 64 → ε_s + 3 * ε_t0 < δ_ent →
          ∀ sgn : Bool,
            ∃ E : R2BChildAEntryBundle (isB := (yA t).2.1.isRight) (tr_opp (yA t)) τ φ s ε_s ε_t0 ε_t1 sgn
              r_n r_hi (r2bTauMin Sel (yA t) / 4), E.c_Lam = c_L) := by
    let m := r2bChildATargetLabel sep (yA t)
    have hrlo34 : (3 / 4 : ℝ) ≤ r_cor_lo m := (le_max_right _ _).trans ((hrcl_ge m).trans (hrcorlo_ge m))
    -- Note: `(yA t).2.1.isRight` is definitionally `false`, so `!(yA t).2.1.isRight` is definitionally `true`!
    obtain ⟨r_n, hrn_ge, hrn_lt1, hθ⟩ := r2b_09d3_exists_theta_prox_radius (tr_opp (yA t))
      (r_lo := r_cor_lo m) (η_θ := r2bTauMin Sel (yA t) / 32)
      (by linarith) (hrcorlo_lt1 m) (by linarith [(r2bTauMin_bounds Sel (yA t)).1])
    let r_hi : ℝ := (r_n + 1) / 2
    have hrn_lt_hi : r_n < r_hi := by dsimp only [r_hi]; linarith
    have hrhi_lt1 : r_hi < 1 := by dsimp only [r_hi]; linarith
    obtain ⟨c_max, hcmax0, hcmax_half, hMain⟩ :=
      r2b_09b_exists_straightened_entry (isB := false) (tr_opp (yA t)) (r_lo := r_n) (by linarith) hrn_lt1
    let c_L : ℝ := min c_max (r_hi - r_n)
    have hcL0 : 0 < c_L := lt_min hcmax0 (by linarith)
    have hcL_max : c_L ≤ c_max := min_le_left _ _
    have hcL_gap : c_L ≤ r_hi - r_n := min_le_right _ _
    have hcL_half : c_L ≤ 1 / 2 := hcL_max.trans hcmax_half
    obtain ⟨δ_ent, hδent0, _, hInst⟩ := hMain (c_Lam := c_L) (η_ext := r2bTauMin Sel (yA t) / 4)
      hcL0 hcL_max (by linarith [(r2bTauMin_bounds Sel (yA t)).1])
    refine ⟨r_n, r_hi, c_L, δ_ent, hrn_ge, hrn_lt_hi, hrhi_lt1, hcL0, hcL_half, hcL_gap, hδent0, hθ, ?_⟩
    intro τ φ s ε_s ε_t0 ε_t1 hp hτ hφ hs hε_lt sgn
    obtain ⟨⟨U_Q, hUQ_open, hKent_UQ, hQ_cd⟩, hQ_bdy, hQ_prod, hQ_bij, hQ_bounds, hQ_inj, hQ_gt⟩ :=
      hInst hp hτ hφ hs hε_lt sgn
    exact ⟨{
      c_Lam := c_L, hc_pos := hcL0, hc_le_half := hcL_half, hc_le_gap := hcL_gap
      U_Q := U_Q, hUQ_open := hUQ_open, hKent_UQ := hKent_UQ, hQ_cd := hQ_cd
      hQ_bdy := hQ_bdy
      hQ_prod := fun z h1 h2 h3 => hQ_prod z ⟨h1, by linarith, h3⟩ h2
      hQ_bij := fun z h1 h2 h3 => hQ_bij z ⟨h1, h2, h3⟩
      hQ_bounds := fun z h1 h2 h3 => hQ_bounds z ⟨h1, h2, h3⟩
      hQ_core_inj := hQ_inj, hQ_core_gt := hQ_gt }, rfl⟩
  choose r_nT r_hiT c_LT δ_entT hrnT_ge hrnT_lt hrhiT_lt1 hcLT0 hcLT_half hcLT_gap hδentT0 hθT hEntT using hTorGeom_ex
  let r_hi_lab (m : Qv.Q.S.κ) : ℝ :=
    if hne : (targFin m).Nonempty then
      max ((r_cor_lo m + 1) / 2) ((targFin m).sup' hne fun t => max (r_hiT t) (1 - c_LT t / 64))
    else (r_cor_lo m + 1) / 2
  have hrhilab_lt1 (m : Qv.Q.S.κ) : r_hi_lab m < 1 := by
    dsimp only [r_hi_lab]; split_ifs with hne
    · refine max_lt (by linarith [hrcorlo_lt1 m]) ((Finset.sup'_lt_iff hne).mpr fun t _ => ?_)
      exact max_lt (hrhiT_lt1 t) (by linarith [hcLT0 t])
    · linarith [hrcorlo_lt1 m]
  have hrhiT_le_lab (t : TorIdx) : max (r_hiT t) (1 - c_LT t / 64) ≤ r_hi_lab (r2bChildATargetLabel sep (yA t)) := by
    let m := r2bChildATargetLabel sep (yA t)
    have ht_in : t ∈ targFin m := (htarg_mem m t).mpr (hyA_lab t).symm
    dsimp only [r_hi_lab]; rw [dite_eq_left ⟨t, ht_in⟩]
    exact (Finset.le_sup' (fun t' : TorIdx => max (r_hiT t') (1 - c_LT t' / 64)) ht_in).trans (le_max_right _ _)
  let Z_pre_m (m : Qv.Q.S.κ) : Set M :=
    (sep.M_B1 m).disc.framing '' {p : StandardHandle |
      r_cor_lo m ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_hi_lab m ∧
      p.2 ∈ r2bBNormalCorridor (lam m / 2) (δ_term m)}
  let Z_pre : Set M := ⋃ m : Qv.Q.S.κ, Z_pre_m m
  have hZpre_cl : IsClosed Z_pre := by
    have hlf : LocallyFinite Z_pre_m := (s2b_sep_MB1_lf sep).subset fun m => Set.image_subset_range _ _
    refine hlf.isClosed_iUnion fun m => ?_
    have hS : IsCompact {p : StandardHandle |
        r_cor_lo m ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_hi_lab m ∧
        p.2 ∈ r2bBNormalCorridor (lam m / 2) (δ_term m)} :=
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
        ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
          ((r2bBNormalCorridor_compact _ _).isClosed.preimage continuous_snd))).isCompact
    exact (hS.image (sep.M_B1 m).disc.framing.continuous).isClosed
  have hZpre_stage (k : Qv.Q.S.κ) : Disjoint Z_pre (S1.T k).stage.toThickened.thickening := by
    refine disjoint_iUnion_left.mpr fun m => ?_
    rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hp0, hp1, _⟩, rfl⟩ hm
    have hp_half : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := by
      have h34 : (3 / 4 : ℝ) ≤ r_cor_lo m := (le_max_right _ _).trans ((hrcl_ge m).trans (hrcorlo_ge m))
      linarith
    have hp_open : (p.1 : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr (hp1.trans_lt (hrhilab_lt1 m))
    exact (r2b_10a_Mopp_outerOpen_clear_stage1_and_ext hClear.1 sep m false p hp_half hp_open).1 k hm
  have hZpre_core : Disjoint Z_pre (cdxUltra25_genericCoreSeamUnion G) := by
    rw [Set.disjoint_left]; intro z hz hC
    obtain ⟨m, hm⟩ := mem_iUnion.mp hz
    obtain ⟨x, hx⟩ := mem_iUnion.mp hC
    rcases hx with hc | hs
    · exact Set.disjoint_left.mp
        ((hCorLo_disj m).mono_left (Set.image_mono
          (show {p : StandardHandle | r_cor_lo m ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_hi_lab m ∧
              p.2 ∈ r2bBNormalCorridor (lam m / 2) (δ_term m)} ⊆
            {p : StandardHandle | r_cor_lo m ≤ ‖(p.1 : Euc 2)‖ ∧
              p.2 ∈ r2bBNormalCorridor (lam m / 2) (δ_term m)} from fun _ hp => ⟨hp.1, hp.2.2⟩)))
        hm (mem_iUnion.mpr ⟨x, hc⟩)
    · exact Set.disjoint_left.mp (hZpre_stage x.1) hz (r2b_09d3_parBdry_sub_stage1 sep x hs)
  exact ⟨{
    ρ_B := ρ_B, V := V, lam := lam, r_col_max := r_col_max, r_cl := r_cl, δ_in := δ_in
    δ_term := δ_term, r_cor_lo := r_cor_lo, r_nT := r_nT, r_hiT := r_hiT, c_LT := c_LT
    δ_entT := δ_entT, r_hi_lab := r_hi_lab }, {
    hρB_cl := hρB_cl, hρB_disj := hρB_disj
    hlam_pos := hlam_pos, hlam_le := hlam_le, hlam_le1024 := hlam_le1024
    hrcol_le_max := hrcol_le_max
    hrcl_ge := hrcl_ge, hδin0 := hδin0, hNear_mB := hNear_mB, hNear_self := hNear_self
    hδterm0 := hδterm0, hδterm8 := hδterm8
    hrcorlo_ge := hrcorlo_ge, hCorLo_disj := hCorLo_disj
    hrnT_ge := hrnT_ge, hrnT_lt := hrnT_lt, hrhiT_lt1 := hrhiT_lt1
    hcLT0 := hcLT0, hcLT_half := hcLT_half, hcLT_gap := hcLT_gap, hδentT0 := hδentT0
    hθT := hθT, hEntT := hEntT
    hrhilab_lt1 := hrhilab_lt1, hrhiT_le_lab := hrhiT_le_lab
    hZpre_cl := hZpre_cl, hZpre_stage := hZpre_stage, hZpre_core := hZpre_core }⟩

/-! ## Section 3B: Post-`W` Entry Reservation & Obstacle-Avoiding Wide Body (`R2B09D3PostWProps`) -/

private structure R2B09D3PostWProps
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCaps Qv hLift)
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Cdx25p1CorridorGenericFamily sep)
    (Sel : Extra05EPunctureSelection G)
    (Pre : R2B09D3PreWData Qv hLift S1)
    (Z_extra_res : Set M)
    (b_extra : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ)
    (D : CdxUltra25SelectedWideBodyData Sel)
    (K_entry_union : Set M) : Prop where
  hV_eq : D.V = Pre.V
  hρB_eq : D.ρ_B = Pre.ρ_B
  hSharp : R2BSharpShellBounds D.W.old
  hSmall_extra : ∀ p, D.W.old.ε_s p < b_extra (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)
  hWideV : ∀ (p : S2BPuncIdx Sel) (sgn : Bool),
    cdxUltra25_widePinchedA (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
      (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn '' swarmFullThickTorus4D ⊆
      D.V.V_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)
  hEp_ex : ∀ (p : S2BPuncIdx Sel) (sgn : Bool),
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let y := s2bBranchOfTor sep.hG_eq t false
    ∃ E : R2BChildAEntryBundle (isB := y.2.1.isRight) (cdxAstra25_oppositeTransition (G := G) Pre.V y)
      (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
      (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn
      (Pre.r_nT t) (Pre.r_hiT t) (r2bTauMin Sel y / 4), E.c_Lam = Pre.c_LT t
  hQp_slab : ∀ (p : S2BPuncIdx Sel) (sgn : Bool) (z : Euc4),
    29 / 32 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 → ‖euc4SndCLM z‖ ≤ 1 →
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let y := s2bBranchOfTor sep.hG_eq t false
    |(euc4SndCLM (r2b_09b_straightEntryMap (cdxAstra25_oppositeTransition (G := G) Pre.V y)
      (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
      (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn (Pre.c_LT t) z)) 0 -
      8 * D.W.old.τ_star p| < r2bTauMin Sel y
  hMem_Kentry : ∀ (p : S2BPuncIdx Sel) (sgn : Bool) (z : Euc4),
    29 / 32 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 → ‖euc4SndCLM z‖ ≤ 1 →
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let y := s2bBranchOfTor sep.hG_eq t false
    (G.C (s2bOppBranch y)).disc.extMap
      (r2b_09b_straightEntryMap (cdxAstra25_oppositeTransition (G := G) Pre.V y)
        (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
        (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn (Pre.c_LT t) z) ∈
      K_entry_union
  hKentry_clear_base_and_neck : ∀ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
    Disjoint K_entry_union ((D.B.branch z).C'.disc.framing '' {p : StandardHandle |
      ∀ k : Fin (D.B.branch z).g,
        (D.GN.glued ⟨z, (D.B.branch z).puncEquiv k⟩).r ≤ ‖(p.1 : Euc 2) - (((D.B.branch z).puncEquiv k).1 : Euc 2)‖}) ∧
    ∀ k : Fin (D.B.branch z).g, Disjoint K_entry_union (D.GN.glued ⟨z, (D.B.branch z).puncEquiv k⟩).K_neck
  hZpre_disj_body : Disjoint (r2b09D3ZPre sep Pre) (⋃ z, (D.Body.branch z).bodyEnv)
  hZres_disj_body : Disjoint Z_extra_res (⋃ z, (D.Body.branch z).bodyEnv)

private lemma r2b_09d3_exists_postWData
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Cdx25p1CorridorGenericFamily sep)
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (Pre : R2B09D3PreWData Qv hLift S1)
    (hPre : R2B09D3PreWProps outCaps sep G Sel Pre)
    (Z_extra_res : Set M) (hZres_cl : IsClosed Z_extra_res)
    (hZres_stage : ∀ k, Disjoint Z_extra_res (S1.T k).stage.toThickened.thickening)
    (hZres_core : Disjoint Z_extra_res (cdxUltra25_genericCoreSeamUnion G))
    (b_extra : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb_extra : ∀ t, 0 < b_extra t) :
    ∃ (D : CdxUltra25SelectedWideBodyData Sel) (K_entry_union : Set M),
      R2B09D3PostWProps outCaps sep G Sel Pre Z_extra_res b_extra D K_entry_union := by
  classical
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let TorIdx := SwarmV5.SwarmStage1ParPunctureIdx S1
  let yA (t : TorIdx) : Idx := s2bBranchOfTor sep.hG_eq t false
  let tr_opp (y : Idx) := cdxAstra25_oppositeTransition (G := G) Pre.V y
  let Z_pre : Set M := r2b09D3ZPre sep Pre
  have hy_eq_yA (p : S2BPuncIdx Sel) :
      (Sel.partner p.1 p.2).1 = yA (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) := by
    have h := s2b_eq_branchOfTor_of_torusIdx
      (y := (Sel.partner p.1 p.2).1) (t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) rfl
    rwa [hCaseA p] at h
  -- Step 5: Shell ceilings & sharp wide global plan `W₀`!
  choose a_Zpre haZpre hAvoidZpre using fun t =>
    cdx25p1_wide_shell_reserve_closed_off_stage1 Z_pre hPre.hZpre_cl hPre.hZpre_stage t
  choose a_Zres haZres hAvoidZres using fun t =>
    cdx25p1_wide_shell_reserve_closed_off_stage1 Z_extra_res hZres_cl hZres_stage t
  choose a_Vinj haVinj hInVinj using fun t =>
    cdx25p1_wide_shell_ceiling_in_open (Pre.V.V_inj t) (Pre.V.hVinj_open t) (Pre.V.hMod_Vinj t)
  let b_all (t : TorIdx) : ℝ :=
    min (min (a_Zpre t) (a_Zres t)) (min (a_Vinj t) (min (Pre.δ_entT t / 2) (b_extra t)))
  have hb_all (t : TorIdx) : 0 < b_all t :=
    lt_min (lt_min (haZpre t) (haZres t)) (lt_min (haVinj t) (lt_min (half_pos (hPre.hδentT0 t)) (hb_extra t)))
  obtain ⟨W₀, hSharp, hSmall, hOpenExt⟩ := r2b_09d2_exists_wideGlobalPlan_sharp_limitClear
    (Sel := Sel) (V := Pre.V) hFull subset_union_right hClear.1 hClear.2.1 hGuard hCaseA
    hPre.hρB_cl hPre.hρB_disj b_all hb_all
  have hWideV : ∀ (p : S2BPuncIdx Sel) (sgn : Bool),
      cdxUltra25_widePinchedA (W₀.old.τ_star p) (W₀.old.φ_star p) (W₀.old.s_star p)
        (W₀.old.ε_s p) (W₀.old.ε_t0 p) (W₀.old.ε_t1 p) sgn '' swarmFullThickTorus4D ⊆
        Pre.V.V_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) := fun p sgn =>
    hInVinj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (W₀.old.hp_params p) (W₀.tilt p)
      ((hSmall p).trans_le ((min_le_right _ _).trans (min_le_left _ _))) sgn
  have hShell_disj_Zpre : ∀ (p : S2BPuncIdx Sel) (sgn : Bool),
      Disjoint (cdxUltra25_widePlanTEnd W₀.old p sgn '' swarmParTorusOpenDom) Z_pre := fun p sgn =>
    hAvoidZpre (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (W₀.old.hp_params p) sgn (W₀.tilt p)
      ((hSmall p).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hShell_disj_Zres : ∀ (p : S2BPuncIdx Sel) (sgn : Bool),
      Disjoint (cdxUltra25_widePlanTEnd W₀.old p sgn '' swarmParTorusOpenDom) Z_extra_res := fun p sgn =>
    hAvoidZres (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (W₀.old.hp_params p) sgn (W₀.tilt p)
      ((hSmall p).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  -- Step 6: Entry bundles `E_p p sgn` and closed `K_entry_union`!
  have hEp_ex (p : S2BPuncIdx Sel) (sgn : Bool) :
      let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
      ∃ E : R2BChildAEntryBundle (isB := (yA t).2.1.isRight) (tr_opp (yA t))
          (W₀.old.τ_star p) (W₀.old.φ_star p) (W₀.old.s_star p)
          (W₀.old.ε_s p) (W₀.old.ε_t0 p) (W₀.old.ε_t1 p) sgn
          (Pre.r_nT t) (Pre.r_hiT t) (r2bTauMin Sel (yA t) / 4), E.c_Lam = Pre.c_LT t := by
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    have hεs_lt : W₀.old.ε_s p < Pre.δ_entT t / 2 :=
      (hSmall p).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hε3_lt : W₀.old.ε_s p + 3 * W₀.old.ε_t0 p < Pre.δ_entT t := by
      linarith [hSharp.hεt0_le8 p, (W₀.old.hp_params p).hεs0, hεs_lt]
    exact hPre.hEntT t (W₀.old.hp_params p) (hSharp.toTight.hτ_tight p)
      (hSharp.toTight.hφ_tight p) (hSharp.toTight.hs_tight p) hε3_lt sgn
  choose E_p hEp_cLam using hEp_ex
  let K_ent : Set Euc4 := {z : Euc4 | 29 / 32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
  have hKent_cpt : IsCompact K_ent := by
    have hsub : K_ent ⊆ Metric.closedBall (0 : Euc4) 2 := by
      intro z hz
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          euc4ToEuc2Prod, mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; ring
      nlinarith [norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z), hz.2.1, hz.2.2]
    have hcl : IsClosed K_ent :=
      (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    exact (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hcl hsub
  let Q_p (p : S2BPuncIdx Sel) (sgn : Bool) : Euc4 → Euc4 :=
    r2b_09b_straightEntryMap (tr_opp (yA (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)))
      (W₀.old.τ_star p) (W₀.old.φ_star p) (W₀.old.s_star p)
      (W₀.old.ε_s p) (W₀.old.ε_t0 p) (W₀.old.ε_t1 p) sgn
      (Pre.c_LT (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1))
  let K_entry_p (p : S2BPuncIdx Sel) : Set M :=
    ⋃ sgn : Bool, (G.C (s2bOppBranch (yA (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)))).disc.extMap ''
      (Q_p p sgn '' K_ent)
  have hKentry_p_cpt (p : S2BPuncIdx Sel) : IsCompact (K_entry_p p) := by
    refine isCompact_iUnion fun sgn => ?_
    have hQcd : ContDiffOn ℝ ∞ (Q_p p sgn) (E_p p sgn).U_Q := by
      simpa only [Q_p, hEp_cLam p sgn] using (E_p p sgn).hQ_cd
    exact (hKent_cpt.image_of_continuousOn (hQcd.continuousOn.mono (E_p p sgn).hKent_UQ)).image
      (G.C _).disc.contMDiff_extMap.continuous
  have hQp_slab : ∀ (p : S2BPuncIdx Sel) (sgn : Bool) (z : Euc4),
      29 / 32 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 → ‖euc4SndCLM z‖ ≤ 1 →
      let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
      |(euc4SndCLM (Q_p p sgn z)) 0 - 8 * W₀.old.τ_star p| < r2bTauMin Sel (yA t) := by
    intro p sgn z hz1 hz2 hz3 t
    have hQb_raw := (E_p p sgn).hQ_bounds z hz1 hz2 hz3
    have hQb4 : ‖Q_p p sgn z - r2b_09b_prodEntryMap (W₀.old.τ_star p) (W₀.old.φ_star p) (W₀.old.s_star p)
        (W₀.old.ε_t1 p) sgn (Pre.c_LT t) z‖ < r2bTauMin Sel (yA t) / 4 := by
      simpa only [Q_p, hEp_cLam p sgn] using hQb_raw.2.2.2.1
    have hdiff1 : |(euc4SndCLM (Q_p p sgn z)) 0 -
        (childA_wIn (W₀.old.τ_star p) (W₀.old.s_star p) (W₀.old.ε_t1 p) sgn (euc4SndCLM z)) 0| <
        r2bTauMin Sel (yA t) / 4 := by
      let d_vec := Q_p p sgn z - r2b_09b_prodEntryMap (W₀.old.τ_star p) (W₀.old.φ_star p)
        (W₀.old.s_star p) (W₀.old.ε_t1 p) sgn (Pre.c_LT t) z
      have h3 : ‖euc4SndCLM d_vec‖ ≤ ‖d_vec‖ := by
        have hsq : ‖d_vec‖ ^ 2 = ‖euc4FstCLM d_vec‖ ^ 2 + ‖euc4SndCLM d_vec‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
            euc4ToEuc2Prod, mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; ring
        nlinarith [norm_nonneg d_vec, norm_nonneg (euc4SndCLM d_vec), sq_nonneg ‖euc4FstCLM d_vec‖]
      have h3' : ‖euc4SndCLM (Q_p p sgn z) -
          childA_wIn (W₀.old.τ_star p) (W₀.old.s_star p) (W₀.old.ε_t1 p) sgn (euc4SndCLM z)‖ ≤ ‖d_vec‖ := by
        have hPs : euc4SndCLM (r2b_09b_prodEntryMap (W₀.old.τ_star p) (W₀.old.φ_star p)
            (W₀.old.s_star p) (W₀.old.ε_t1 p) sgn (Pre.c_LT t) z) =
            childA_wIn (W₀.old.τ_star p) (W₀.old.s_star p) (W₀.old.ε_t1 p) sgn (euc4SndCLM z) := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        simpa only [d_vec, map_sub, hPs] using h3
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (euc4SndCLM (Q_p p sgn z) -
        childA_wIn (W₀.old.τ_star p) (W₀.old.s_star p) (W₀.old.ε_t1 p) sgn (euc4SndCLM z)) (0 : Fin 2)).trans_lt
        (h3'.trans_lt hQb4)
    have hdiff2 : |(childA_wIn (W₀.old.τ_star p) (W₀.old.s_star p) (W₀.old.ε_t1 p) sgn (euc4SndCLM z)) 0 -
        8 * W₀.old.τ_star p| ≤ 8 * W₀.old.ε_t1 p := by
      rw [childA_wIn_apply0]
      have heq : 8 * (W₀.old.τ_star p + W₀.old.ε_t1 p * (if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
          else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1))) - 8 * W₀.old.τ_star p =
          8 * W₀.old.ε_t1 p * (if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
            else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)) := by ring
      rw [heq, abs_mul, abs_of_pos (by linarith [(W₀.old.hp_params p).hεt1_pos])]
      have h1 : |if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
          else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)| ≤ 1 := by
        split_ifs <;> simpa [abs_neg] using Real.abs_sin_le_one _
      nlinarith [(W₀.old.hp_params p).hεt1_pos]
    have hε16 : W₀.old.ε_t1 p ≤ r2bTauMin Sel (yA t) / 16 := by
      have h := hSharp.hεt1_le16 p; rw [hSharp.hτ_min_eq, hy_eq_yA p] at h; exact h
    have htri := abs_add_le
      ((euc4SndCLM (Q_p p sgn z)) 0 - (childA_wIn (W₀.old.τ_star p) (W₀.old.s_star p) (W₀.old.ε_t1 p) sgn (euc4SndCLM z)) 0)
      ((childA_wIn (W₀.old.τ_star p) (W₀.old.s_star p) (W₀.old.ε_t1 p) sgn (euc4SndCLM z)) 0 - 8 * W₀.old.τ_star p)
    rw [sub_add_sub_cancel] at htri
    linarith [htri, hdiff1, hdiff2, hε16, (r2bTauMin_bounds Sel (yA t)).1]
  let K_entry_y (y : Idx) : Set M :=
    ⋃ p : {p : S2BPuncIdx Sel // (Sel.partner p.1 p.2).1 = y}, K_entry_p p.1
  let K_entry_union : Set M := ⋃ y : Idx, K_entry_y y
  have hKentry_sub_G (y : Idx) : K_entry_y y ⊆ Set.range (G.C (s2bOppBranch y)).disc.framing := by
    rintro pt hpt
    obtain ⟨⟨p, hp⟩, hmp⟩ := mem_iUnion.mp hpt
    obtain ⟨sgn, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_iUnion.mp hmp
    have hyeq : yA (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) = y := (hy_eq_yA p).symm.trans hp
    have hQb_raw := (E_p p sgn).hQ_bounds z hz.1 hz.2.1 hz.2.2
    have hQb2 : ‖euc4FstCLM (Q_p p sgn z)‖ < 1 := by
      simpa only [Q_p, hEp_cLam p sgn] using hQb_raw.2.1
    have hQb3 : ‖euc4SndCLM (Q_p p sgn z)‖ < 15 / 16 := by
      simpa only [Q_p, hEp_cLam p sgn] using hQb_raw.2.2.1
    let p_h : StandardHandle :=
      (⟨euc4FstCLM (Q_p p sgn z), mem_closedBall_zero_iff.mpr hQb2.le⟩,
       ⟨euc4SndCLM (Q_p p sgn z), mem_closedBall_zero_iff.mpr (by linarith [hQb3])⟩)
    have hpeq : handleToEuc4 p_h = Q_p p sgn z := euc2ProdToEuc4_euc4ToEuc2Prod _
    refine ⟨p_h, ?_⟩
    rw [← (G.C (s2bOppBranch y)).disc.extMap_eq, hpeq, hyeq]
  have hKentry_cl : IsClosed K_entry_union :=
    r2b_09d3_isClosed_entryUnion (Idx := Idx) (PIdx := S2BPuncIdx Sel)
      (fun p => (Sel.partner p.1 p.2).1)
      (fun y => s2b_inPunc_finite Sel y)
      (fun y => Set.range (G.C (s2bOppBranch y)).disc.framing)
      (G.lf.comp_injective (r2b_09d3_oppBranch_inj (sep := sep)))
      K_entry_p hKentry_p_cpt hKentry_sub_G
  have hKentry_core : Disjoint K_entry_union (cdxUltra25_genericCoreSeamUnion G) := by
    rw [Set.disjoint_left]; intro pt hpt hC
    obtain ⟨y, hy⟩ := mem_iUnion.mp hpt
    obtain ⟨⟨p, hp⟩, hmp⟩ := mem_iUnion.mp hy
    obtain ⟨sgn, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_iUnion.mp hmp
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let m := r2bChildATargetLabel sep (yA t)
    have hQb_raw := (E_p p sgn).hQ_bounds z hz.1 hz.2.1 hz.2.2
    have hQb1 : Pre.r_nT t < ‖euc4FstCLM (Q_p p sgn z)‖ := by
      simpa only [Q_p, hEp_cLam p sgn] using hQb_raw.1
    have hQb2 : ‖euc4FstCLM (Q_p p sgn z)‖ < 1 := by
      simpa only [Q_p, hEp_cLam p sgn] using hQb_raw.2.1
    have hQb3 : ‖euc4SndCLM (Q_p p sgn z)‖ < 15 / 16 := by
      simpa only [Q_p, hEp_cLam p sgn] using hQb_raw.2.2.1
    have hrc_le : G.r_col (s2bOppBranch (yA t)) ≤ Pre.r_nT t :=
      (hPre.hrcol_le_max (yA t) rfl).trans
        ((le_max_left _ _).trans ((hPre.hrcl_ge m).trans ((hPre.hrcorlo_ge m).trans (hPre.hrnT_ge t))))
    have h34_le : (3 / 4 : ℝ) ≤ Pre.r_nT t :=
      (le_max_right _ _).trans ((hPre.hrcl_ge m).trans ((hPre.hrcorlo_ge m).trans (hPre.hrnT_ge t)))
    have hcol := r2b_09c_C_opp_extMap_eq_M_opp_A_par sep G (yA t) (q := Q_p p sgn z)
      (max_le (hrc_le.trans hQb1.le) (h34_le.trans hQb1.le)) hQb2.le (by linarith [hQb3])
    let t_y := s2bParBranchTorusIdx (yA t)
    let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
    let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
    let sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
    have hPR := (r2b_09d3_parRoom_caseA hClear.1 t_y (W₀.old.s_star p)
      (hSharp.toTight.hs_tight p) (1 / 4) (by norm_num) le_rfl).1 (euc4SndCLM (Q_p p sgn z)) hQb3
    let q_M_euc : Euc4 := childA_A_par sgn_y (if (yA t).2.1.isRight then 8 * α_y else -(8 * α_y)) ρ_y (Q_p p sgn z)
    have hqM_fst : ‖euc4FstCLM q_M_euc‖ = ‖euc4FstCLM (Q_p p sgn z)‖ := childA_A_par_fst_norm _ _ _ _
    have hqM_snd : ‖euc4SndCLM q_M_euc‖ ≤ 3 / 4 := by
      dsimp only [q_M_euc, childA_A_par]
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 3 / 4
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hyAF : (yA t).2.1.isRight = false := rfl
      rw [hyAF]
      dsimp only [α_y, ρ_y, sgn_y]
      simpa using hPR
    let p_M : StandardHandle :=
      (⟨euc4FstCLM q_M_euc, mem_closedBall_zero_iff.mpr (by rw [hqM_fst]; exact hQb2.le)⟩,
       ⟨euc4SndCLM q_M_euc, mem_closedBall_zero_iff.mpr (hqM_snd.trans (by norm_num))⟩)
    have hpM_eq : (G.C (s2bOppBranch (yA t))).disc.extMap (Q_p p sgn z) = (sep.M_B1 m).disc.framing p_M := by
      rw [← hcol]
      have hMB : (r2bChildAMOppCap sep m (yA t).2.1.isRight).disc.extMap q_M_euc = (sep.M_B1 m).disc.extMap q_M_euc := rfl
      rw [hMB, ← (sep.M_B1 m).disc.extMap_eq p_M]
      exact congrArg (sep.M_B1 m).disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod q_M_euc).symm
    obtain ⟨x, hx⟩ := mem_iUnion.mp hC
    rcases hx with hc | hs
    · have hslab := hQp_slab p sgn z hz.1 hz.2.1 hz.2.2
      have hτ_gt : (3 / 4 : ℝ) * r2bTauMin Sel (yA t) < W₀.old.τ_star p := by
        have h1 := (abs_lt.mp (hSharp.hτ_close p)).1
        have h2 := W₀.old.hτp_ge p
        rw [hSharp.hτ_min_eq, hy_eq_yA p] at h1 h2
        linarith
      have hq0_gt : 2 * r2bTauMin Sel (yA t) < (euc4SndCLM (Q_p p sgn z)) 0 := by
        have h1 := (abs_lt.mp hslab).1
        linarith [(r2bTauMin_bounds Sel (yA t)).1]
      have hpM_v0 : Pre.lam m / 2 ≤ (p_M.2 : Euc 2) 0 := by
        change Pre.lam m / 2 ≤ (euc4SndCLM q_M_euc) 0
        have heq0 : (euc4SndCLM q_M_euc) 0 = ρ_y * (euc4SndCLM (Q_p p sgn z)) 0 := by
          dsimp only [q_M_euc, childA_A_par]
          change ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) 0 = _
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
        rw [heq0]
        have hle := hPre.hlam_le (yA t) rfl
        have hρ0 : 0 < ρ_y := (S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2).2.1
        have hmul : ρ_y * (2 * r2bTauMin Sel (yA t)) < ρ_y * (euc4SndCLM (Q_p p sgn z)) 0 :=
          mul_lt_mul_of_pos_left hq0_gt hρ0
        linarith [hPre.hlam_pos m]
      have hpM_rlo : Pre.r_cor_lo m ≤ ‖(p_M.1 : Euc 2)‖ := by
        change Pre.r_cor_lo m ≤ ‖euc4FstCLM q_M_euc‖; rw [hqM_fst]; exact (hPre.hrnT_ge t).trans hQb1.le
      rw [hpM_eq] at hc
      exact Set.disjoint_left.mp (hPre.hCorLo_disj m) ⟨p_M, ⟨hpM_rlo, hqM_snd, Or.inl hpM_v0⟩, rfl⟩
        (mem_iUnion.mpr ⟨x, hc⟩)
    · rw [hpM_eq] at hs
      have hpM_half : (1 / 2 : ℝ) ≤ ‖(p_M.1 : Euc 2)‖ := by
        change (1 / 2 : ℝ) ≤ ‖euc4FstCLM q_M_euc‖; rw [hqM_fst]; linarith [h34_le, hQb1]
      have hpM_open : (p_M.1 : Euc 2) ∈ OpenD2 := by
        rw [mem_ball_zero_iff]; change ‖euc4FstCLM q_M_euc‖ < 1; rw [hqM_fst]; exact hQb2
      exact (r2b_10a_Mopp_outerOpen_clear_stage1_and_ext hClear.1 sep m false p_M hpM_half hpM_open).1
        x.1 (r2b_09d3_parBdry_sub_stage1 sep x hs)
  -- Step 7: Reserve `Z_all`, build `GN`, `B`, `D`!
  let Z_all : Set M := Z_pre ∪ K_entry_union ∪ Z_extra_res
  have hZall_cl : IsClosed Z_all := (hPre.hZpre_cl.union hKentry_cl).union hZres_cl
  have hZall_core : Disjoint Z_all (cdxUltra25_genericCoreSeamUnion G) :=
    (hPre.hZpre_core.union_left hKentry_core).union_left hZres_core
  let W : CdxUltra25WideGlobalPlan Sel Pre.V Pre.ρ_B := cdx25p1_widePlan_reserve W₀ Z_all hZall_cl hZall_core
  obtain ⟨GN⟩ := cdxUltra25_exists_wideGluedNeckAndOuterData Qv hLift hFull outCaps S1 sep G Sel Pre.V W hCaseA
  obtain ⟨B, hBase_disj_Zall⟩ := r2b_09d2_exists_wideBodyData_avoid Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hFull subset_union_right outCaps S1
    hClear.1 hClear.2.1 sep G Sel Pre.V hPre.hρB_cl hPre.hρB_disj W GN hCaseA Z_all hZall_cl hZall_core
  have hOuterExt (p : S2BPuncIdx Sel) :
      Disjoint (GN.outerShell p) (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1) :=
    (hOpenExt p (GN.glued p).sgnV1).mono_left
      ((GN.hOuter_sub_shell p).trans (Set.image_mono swarmFullThickTorus4D_subset_openDom))
  have hTight_D (p : S2BPuncIdx Sel) :
      0 < W.old.τ_star p ∧ |W.old.τ_star p| ≤ 1 / 32 ∧ |W.old.φ_star p| ≤ 1 / 64 ∧ |W.old.s_star p| ≤ 1 / 64 :=
    ⟨hSharp.toTight.hτ_pos p, hSharp.toTight.hτ_tight p, hSharp.toTight.hφ_tight p, hSharp.toTight.hs_tight p⟩
  obtain ⟨Body, hEnv, f, hSel⟩ := cdxUltra25_literal_wide_body_with_longitude_contained hCaseA hOuterExt B
    (fun p => (hTight_D p).2.1) (fun p => (hTight_D p).2.2.2)
  let D : CdxUltra25SelectedWideBodyData Sel := {
    V := Pre.V, ρ_B := Pre.ρ_B, W := W, hTight := hTight_D, hOpenExt := hOpenExt
    GN := GN, hOuterExt := hOuterExt, B := B, Body := Body, hEnv := hEnv, f := f, hSelected := hSel }
  have hZall_clear_base_and_neck (z : Idx) :
      Disjoint Z_all ((B.branch z).C'.disc.framing '' {p : StandardHandle | ∀ k : Fin (B.branch z).g,
        (GN.glued ⟨z, (B.branch z).puncEquiv k⟩).r ≤ ‖(p.1 : Euc 2) - (((B.branch z).puncEquiv k).1 : Euc 2)‖}) ∧
      ∀ k : Fin (B.branch z).g, Disjoint Z_all (GN.glued ⟨z, (B.branch z).puncEquiv k⟩).K_neck :=
    ⟨(hBase_disj_Zall z).symm,
     fun k => ((GN.hKneck_disj_highBand ⟨z, (B.branch z).puncEquiv k⟩).mono_right subset_union_right).symm⟩
  have hZpre_disj_body : Disjoint Z_pre (⋃ z : Idx, (Body.branch z).bodyEnv) := by
    refine disjoint_iUnion_right.mpr fun z => ?_
    rw [hEnv z, (B.branch z).hBody_eq]
    refine Disjoint.union_right
      ((hZall_clear_base_and_neck z).1.mono_left (subset_union_left.trans subset_union_left))
      (disjoint_iUnion_right.mpr fun k => ?_)
    let p' : S2BPuncIdx Sel := ⟨z, (B.branch z).puncEquiv k⟩
    refine (Disjoint.union_right
      (((hZall_clear_base_and_neck z).2 k).mono_left (subset_union_left.trans subset_union_left))
      ((hShell_disj_Zpre p' (GN.glued p').sgnV1).symm.mono_right
        ((GN.hOuter_sub_shell p').trans (Set.image_mono swarmFullThickTorus4D_subset_openDom)))).mono_right
      (GN.hTorus_sub_neck_outer p' (B.branch z).hρx0 ((B.branch z).hρx_le k))
  have hZres_disj_body : Disjoint Z_extra_res (⋃ z : Idx, (Body.branch z).bodyEnv) := by
    refine disjoint_iUnion_right.mpr fun z => ?_
    rw [hEnv z, (B.branch z).hBody_eq]
    refine Disjoint.union_right
      ((hZall_clear_base_and_neck z).1.mono_left subset_union_right)
      (disjoint_iUnion_right.mpr fun k => ?_)
    let p' : S2BPuncIdx Sel := ⟨z, (B.branch z).puncEquiv k⟩
    refine (Disjoint.union_right
      (((hZall_clear_base_and_neck z).2 k).mono_left subset_union_right)
      ((hShell_disj_Zres p' (GN.glued p').sgnV1).symm.mono_right
        ((GN.hOuter_sub_shell p').trans (Set.image_mono swarmFullThickTorus4D_subset_openDom)))).mono_right
      (GN.hTorus_sub_neck_outer p' (B.branch z).hρx0 ((B.branch z).hρx_le k))
  exact ⟨D, K_entry_union, {
    hV_eq := rfl, hρB_eq := rfl, hSharp := hSharp
    hSmall_extra := fun p => (hSmall p).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    hWideV := hWideV, hEp_ex := fun p sgn => ⟨E_p p sgn, hEp_cLam p sgn⟩, hQp_slab := hQp_slab
    hMem_Kentry := fun p sgn z h1 h2 h3 =>
      mem_iUnion.mpr ⟨(Sel.partner p.1 p.2).1, mem_iUnion.mpr ⟨⟨p, rfl⟩, mem_iUnion.mpr ⟨sgn,
        ⟨Q_p p sgn z, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩⟩⟩⟩
    hKentry_clear_base_and_neck := fun z =>
      ⟨(hZall_clear_base_and_neck z).1.mono_left (subset_union_right.trans subset_union_left),
       fun k => ((hZall_clear_base_and_neck z).2 k).mono_left (subset_union_right.trans subset_union_left)⟩
    hZpre_disj_body := hZpre_disj_body
    hZres_disj_body := hZres_disj_body }⟩

/-! ## Section 3C: Inhabiting `R2BSub25ChildAShellSpecV3 D.Body` & Closing `ChildA` (`k = 0`) -/

private def r2b_09d3_buildSpecV3
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Cdx25p1CorridorGenericFamily sep}
    {Sel : Extra05EPunctureSelection G}
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    {Z_extra_res : Set M} {b_extra : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ}
    (Pre : R2B09D3PreWData Qv hLift S1)
    (hPre : R2B09D3PreWProps outCaps sep G Sel Pre)
    (D : CdxUltra25SelectedWideBodyData Sel)
    (K_entry_union : Set M)
    (hPost : R2B09D3PostWProps outCaps sep G Sel Pre Z_extra_res b_extra D K_entry_union) :
    R2BSub25ChildAShellSpecV3 D.Body :=
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let TorIdx := SwarmV5.SwarmStage1ParPunctureIdx S1
  let yA (t : TorIdx) : Idx := s2bBranchOfTor sep.hG_eq t false
  let tr_opp (y : Idx) := cdxAstra25_oppositeTransition (G := G) Pre.V y
  let E_p (p : S2BPuncIdx Sel) (sgn : Bool) := Classical.choose (hPost.hEp_ex p sgn)
  have hEp_cLam : ∀ p sgn, (E_p p sgn).c_Lam = Pre.c_LT (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    fun p sgn => Classical.choose_spec (hPost.hEp_ex p sgn)
  let pOf (x : Idx) (j : Fin (D.Body.branch x).genus) : S2BPuncIdx Sel :=
    ⟨x, (D.B.branch x).puncEquiv (D.f x j)⟩
  have hy_eq_yA : ∀ p : S2BPuncIdx Sel,
      (Sel.partner p.1 p.2).1 = yA (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) := fun p => by
    have h := s2b_eq_branchOfTor_of_torusIdx
      (y := (Sel.partner p.1 p.2).1) (t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) rfl
    rwa [hCaseA p] at h
  have hTarg_eq : ∀ x (j : Fin (D.Body.branch x).genus),
      (D.Body.branch x).target j = (Sel.partner (pOf x j).1 (pOf x j).2).1 :=
    fun x j => (D.hSelected x j).2.2.1
  have hTarg_yA : ∀ x (j : Fin (D.Body.branch x).genus),
      (D.Body.branch x).target j = yA (s2bParBranchTorusIdx ((D.Body.branch x).target j)) := fun x j => by
    rw [hTarg_eq x j]; exact hy_eq_yA (pOf x j)
  have hTarg_isF : ∀ x (j : Fin (D.Body.branch x).genus), ((D.Body.branch x).target j).2.1.isRight = false :=
    fun x j => (D.hSelected x j).2.2.2.1
  -- Pre-build `entryBundleFn x j` via `r2b_09d3_transportEntryBundle` so `c_Lam = Pre.c_LT t` cleanly!
  let entryBundleFn (x : Idx) (j : Fin (D.Body.branch x).genus) :
      let y := (D.Body.branch x).target j
      let t := s2bParBranchTorusIdx y
      R2BChildAEntryBundle (isB := y.2.1.isRight) (tr_opp y)
        (D.W.old.τ_star (pOf x j)) (D.W.old.φ_star (pOf x j)) (D.W.old.s_star (pOf x j))
        (D.W.old.ε_s (pOf x j)) (D.W.old.ε_t0 (pOf x j)) (D.W.old.ε_t1 (pOf x j))
        (D.GN.glued (pOf x j)).sgnV1
        (Pre.r_nT t) (Pre.r_hiT t) ((r2bTauMin Sel y - 8 * D.W.old.ε_t1 (pOf x j)) / 2) :=
    let p := pOf x j
    let y := (D.Body.branch x).target j
    let t := s2bParBranchTorusIdx y
    have hpy : (Sel.partner p.1 p.2).1 = y := (hTarg_eq x j).symm
    have htp : s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t := congrArg s2bParBranchTorusIdx hpy
    have hη_le : r2bTauMin Sel (yA t) / 4 ≤ (r2bTauMin Sel y - 8 * D.W.old.ε_t1 p) / 2 := by
      have h := hPost.hSharp.hεt1_le16 p
      rw [hPost.hSharp.hτ_min_eq, hpy] at h
      rw [← hTarg_yA x j]; linarith
    r2b_09d3_transportEntryBundle tr_opp (hTarg_yA x j)
      (r2b_09d3_transportEntryBundle_tor tr_opp htp (E_p p (D.GN.glued p).sgnV1))
      ((r2b_09d3_transportEntryBundle_tor_cLam tr_opp htp _).trans
        ((hEp_cLam p (D.GN.glued p).sgnV1).trans (congrArg Pre.c_LT htp)))
      hη_le
  have hEntry_cLam : ∀ x (j : Fin (D.Body.branch x).genus),
      (entryBundleFn x j).c_Lam = Pre.c_LT (s2bParBranchTorusIdx ((D.Body.branch x).target j)) :=
    fun x j => r2b_09d3_transportEntryBundle_cLam tr_opp (hTarg_yA x j) _ _ _
  {
    hBody_union_cl := cdxUltra25_selectedWideBody_union_closed D
    V_inj := Pre.V.V_inj, hVinj_open := Pre.V.hVinj_open, hMod_Vinj := Pre.V.hMod_Vinj
    hVinj_dom := Pre.V.hVinj_dom, hVinj_inj := Pre.V.hVinj_inj
    tr_opp := tr_opp
    τ_star := fun x j => D.W.old.τ_star (pOf x j)
    φ_star := fun x j => D.W.old.φ_star (pOf x j)
    s_star := fun x j => D.W.old.s_star (pOf x j)
    ε_s := fun x j => D.W.old.ε_s (pOf x j)
    ε_t0 := fun x j => D.W.old.ε_t0 (pOf x j)
    ε_t1 := fun x j => D.W.old.ε_t1 (pOf x j)
    sgn := fun x j => (D.GN.glued (pOf x j)).sgnV1
    hp_params := fun x j => D.W.old.hp_params (pOf x j)
    hτ_pos := fun x j => hPost.hSharp.toTight.hτ_pos (pOf x j)
    hτ_tight := fun x j => hPost.hSharp.toTight.hτ_tight (pOf x j)
    hφ_tight := fun x j => hPost.hSharp.toTight.hφ_tight (pOf x j)
    hs_tight := fun x j => hPost.hSharp.toTight.hs_tight (pOf x j)
    hbA_shell := fun x j q => by
      dsimp only
      rw [(D.hSelected x j).1, (D.B.branch x).hbA_eq (D.f x j) q]
      have h1 := cdxUltra25_wideGlued_basisA_old_eq D.W D.GN (pOf x j) (hCaseA (pOf x j))
        (D.B.branch x).hρx0 ((D.B.branch x).hρx_le (D.f x j)) q
      have ht_eq : s2bParBranchTorusIdx ((D.Body.branch x).target j) =
          s2bParBranchTorusIdx (Sel.partner (pOf x j).1 (pOf x j).2).1 := by rw [hTarg_eq x j]
      rw [hTarg_isF x j]
      simp only [s2bPlanTEnd, hCaseA (pOf x j)] at h1
      exact h1.trans (r2b_09d3_torusMap_eq_of_idx_eq ht_eq.symm _)
    r_near := fun x j => Pre.r_nT (s2bParBranchTorusIdx ((D.Body.branch x).target j))
    r_cor_hi := fun x j => Pre.r_hiT (s2bParBranchTorusIdx ((D.Body.branch x).target j))
    c_bound := fun _ _ => 3 / 4
    c₀ := fun _ _ => 1 / 4
    δ_t_max := fun x j => Pre.δ_term (r2bChildATargetLabel sep ((D.Body.branch x).target j)) / 2
    δ_τ := fun x j => r2bTauMin Sel ((D.Body.branch x).target j)
    hr_near_bounds := fun x j => by
      let y := (D.Body.branch x).target j
      let t := s2bParBranchTorusIdx y
      let m := r2bChildATargetLabel sep y
      have hy : y = s2bBranchOfTor sep.hG_eq t false := hTarg_yA x j
      have hge_lo : Pre.r_cor_lo m ≤ Pre.r_nT t := by
        have h := hPre.hrnT_ge t; rwa [← hy] at h
      have hge1 : G.r_col (s2bOppBranch y) ≤ Pre.r_nT t :=
        (hPre.hrcol_le_max y (hTarg_isF x j)).trans
          ((le_max_left _ _).trans ((hPre.hrcl_ge m).trans ((hPre.hrcorlo_ge m).trans hge_lo)))
      have hge2 : (3 / 4 : ℝ) ≤ Pre.r_nT t :=
        (le_max_right _ _).trans ((hPre.hrcl_ge m).trans ((hPre.hrcorlo_ge m).trans hge_lo))
      exact ⟨max_le hge1 hge2, (hPre.hrnT_lt t).trans (hPre.hrhiT_lt1 t)⟩
    hr_cor_hi := fun x j => ⟨hPre.hrnT_lt _, hPre.hrhiT_lt1 _⟩
    hc_bounds := fun x j => by
      dsimp only
      rw [hTarg_isF x j]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨by norm_num, by norm_num, le_rfl, half_pos (hPre.hδterm0 _),
        by linarith [hPre.hδterm8 (r2bChildATargetLabel sep ((D.Body.branch x).target j))]⟩
    hδτ_gt := fun x j => by
      have h := hPost.hSharp.hεt1_le16 (pOf x j)
      rw [hPost.hSharp.hτ_min_eq, ← hTarg_eq x j] at h
      linarith [(r2bTauMin_bounds Sel ((D.Body.branch x).target j)).1]
    hv0_lt_c0 := fun x j => by
      let t := s2bParBranchTorusIdx ((D.Body.branch x).target j)
      have hρ := (S1.parTorus_bounds t.1 t.2.1 t.2.2).2
      have hτ := (abs_le.mp (hPost.hSharp.toTight.hτ_tight (pOf x j))).2
      nlinarith
    hNear_clear_inner := fun x j => by
      let y := (D.Body.branch x).target j
      let t := s2bParBranchTorusIdx y
      let m := r2bChildATargetLabel sep y
      have hy : y = s2bBranchOfTor sep.hG_eq t false := hTarg_yA x j
      have hrcl_le : Pre.r_cl m ≤ Pre.r_nT t :=
        (hPre.hrcorlo_ge m).trans (by have h := hPre.hrnT_ge t; rwa [← hy] at h)
      dsimp only; rw [hTarg_isF x j]
      have hSub : {p : StandardHandle | Pre.r_nT t ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4} ⊆
          {p : StandardHandle | Pre.r_cl m ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4} :=
        fun _ hp => ⟨hrcl_le.trans hp.1, hp.2⟩
      refine ⟨fun m' => (hPre.hNear_mB m m').mono_left (Set.image_mono hSub),
        Pre.δ_in m, hPre.hδin0 m, (hPre.hNear_self m).mono_left (Set.image_mono hSub)⟩
    entryBundle := entryBundleFn
    hParRoom := fun x j => by
      let y := (D.Body.branch x).target j
      let t := s2bParBranchTorusIdx y
      have hF := hTarg_isF x j
      have hPR := r2b_09d3_parRoom_caseA hClear t (D.W.old.s_star (pOf x j))
        (hPost.hSharp.toTight.hs_tight (pOf x j))
        (Pre.δ_term (r2bChildATargetLabel sep y) / 2) (half_pos (hPre.hδterm0 _)).le
        (by linarith [hPre.hδterm8 (r2bChildATargetLabel sep y)])
      dsimp only; simp only [hF, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hPR.1, fun _ => hPR.2.1, hPR.2.2⟩
    hCorridor_uniform := fun x j δ_t hδt0 hδt_lt => by
      let p := pOf x j
      let y := (D.Body.branch x).target j
      let t := s2bParBranchTorusIdx y
      let m := r2bChildATargetLabel sep y
      let α_y := S1.parTorusAlpha t.1 t.2.1 t.2.2
      let ρ_y := S1.parTorusRho t.1 t.2.1 t.2.2
      let sgn_y := S1.parTorusSgn t.1 t.2.1 t.2.2
      have hF := hTarg_isF x j
      have hy : y = s2bBranchOfTor sep.hG_eq t false := hTarg_yA x j
      let v0_s : ℝ := ρ_y * (8 * D.W.old.τ_star p)
      let v1_s : ℝ := -(8 * α_y) + (if sgn_y then -ρ_y else ρ_y) * (8 * D.W.old.s_star p)
      have hv1_abs : |v1_s| ≤ 1 / 16 := by
        have hS1 := hClear.1 t
        have hρ0 : 0 < ρ_y := (S1.parTorus_bounds t.1 t.2.1 t.2.2).2.1
        have hsgn_abs : |if sgn_y then -ρ_y else ρ_y| = ρ_y := by cases sgn_y <;> simp [abs_of_pos hρ0]
        have ht := abs_add_le (-(8 * α_y)) ((if sgn_y then -ρ_y else ρ_y) * (8 * D.W.old.s_star p))
        have ho : |-(8 * α_y)| = 8 * α_y := by rw [abs_neg, abs_of_pos (by linarith [hS1.1])]
        have h8 : |(8 : ℝ) * D.W.old.s_star p| = 8 * |D.W.old.s_star p| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        rw [ho, abs_mul, hsgn_abs, h8] at ht
        have hs_le : |D.W.old.s_star p| ≤ 1 / 64 := hPost.hSharp.toTight.hs_tight p
        change |-(8 * α_y) + (if sgn_y then -ρ_y else ρ_y) * (8 * D.W.old.s_star p)| ≤ 1 / 16
        nlinarith only [ht, hS1.1, hS1.2.1, hS1.2.2.1, hs_le, hρ0]
      have hτ_gt : (3 / 4 : ℝ) * r2bTauMin Sel y < D.W.old.τ_star p := by
        have h1 := (abs_lt.mp (hPost.hSharp.hτ_close p)).1
        have h2 := D.W.old.hτp_ge p
        rw [hPost.hSharp.hτ_min_eq, ← hTarg_eq x j] at h1 h2; linarith
      have hv0_gt : Pre.lam m < v0_s := by
        have hle := hPre.hlam_le y hF
        have hρ0 : 0 < ρ_y := (S1.parTorus_bounds t.1 t.2.1 t.2.2).2.1
        have hmul : ρ_y * (2 * r2bTauMin Sel y) < ρ_y * (8 * D.W.old.τ_star p) :=
          mul_lt_mul_of_pos_left (by linarith [(r2bTauMin_bounds Sel y).1]) hρ0
        linarith
      let δ_cor : ℝ := min (min (Pre.lam m / 2) (Pre.δ_term m / 2)) (1 / 8)
      have hδcor0 : 0 < δ_cor := lt_min (lt_min (half_pos (hPre.hlam_pos m)) (half_pos (hPre.hδterm0 m))) (by norm_num)
      dsimp only; rw [hF]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨δ_cor, hδcor0, hPost.hZpre_disj_body.mono_left ?_⟩
      unfold r2b09D3ZPre
      rintro _ ⟨q, ⟨hq_lo, hq_hi, hq_th⟩, rfl⟩
      refine mem_iUnion.mpr ⟨m, q, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
      · have hge_lo : Pre.r_cor_lo m ≤ Pre.r_nT t := by have h := hPre.hrnT_ge t; rwa [← hy] at h
        exact hge_lo.trans hq_lo.le
      · have hle_lab : max (Pre.r_hiT t) (1 - Pre.c_LT t / 64) ≤ Pre.r_hi_lab m := by
          have h := hPre.hrhiT_le_lab t; rwa [← hy] at h
        exact hq_hi.trans ((le_max_left _ _).trans hle_lab)
      · obtain ⟨w, hw, hdist⟩ := Metric.mem_thickening_iff.mp hq_th
        rw [dist_eq_norm] at hdist
        have hw_le : ‖w‖ ≤ 1 / 2 := by
          have hw_sq : ‖w‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
            have h0_le : |w 0| ≤ 1 / 4 := by
              rcases hw with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨hF', _⟩
              · rw [abs_le]; constructor <;> linarith [h0.1, h0.2, hPre.hlam_pos m, hv0_gt]
              · rw [h0]; norm_num
              · rw [abs_le]; constructor <;> linarith [h0.1, h0.2]
              · exact Bool.noConfusion hF'
            have h1_le : |w 1| ≤ 1 / 4 := by
              rcases hw with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨hF', _⟩
              · rw [h1]; linarith [hv1_abs]
              · simp only [Bool.false_eq_true, ↓reduceIte] at h1
                have hδ4 : δ_t ≤ 1 / 4 := by linarith [hδt_lt, hPre.hδterm8 m]
                have hlo : -(1 / 4 : ℝ) ≤ min v1_s (-δ_t) :=
                  le_min (by linarith [(abs_le.mp hv1_abs).1]) (by linarith)
                have hhi : max v1_s (-δ_t) ≤ 1 / 4 :=
                  max_le (by linarith [(abs_le.mp hv1_abs).2]) (by linarith)
                rw [abs_le]; exact ⟨hlo.trans h1.1, h1.2.trans hhi⟩
              · simp only [Bool.false_eq_true, ↓reduceIte] at h1
                rw [h1, abs_neg, abs_of_pos hδt0]; linarith [hδt_lt, hPre.hδterm8 m]
              · exact Bool.noConfusion hF'
            nlinarith [abs_nonneg (w 0), abs_nonneg (w 1)]
          nlinarith [norm_nonneg w]
        have htri := norm_le_norm_sub_add (q.2 : Euc 2) w
        have hδ8 : δ_cor ≤ 1 / 8 := min_le_right _ _
        linarith
      · obtain ⟨w, hw, hdist⟩ := Metric.mem_thickening_iff.mp hq_th
        rw [dist_eq_norm] at hdist
        have hd0 : |(q.2 : Euc 2) 0 - w 0| < δ_cor := by
          rw [← Real.norm_eq_abs]
          exact (PiLp.norm_apply_le ((q.2 : Euc 2) - w) (0 : Fin 2)).trans_lt hdist
        have hd1 : |(q.2 : Euc 2) 1 - w 1| < δ_cor := by
          rw [← Real.norm_eq_abs]
          exact (PiLp.norm_apply_le ((q.2 : Euc 2) - w) (1 : Fin 2)).trans_lt hdist
        have hδ_lam : δ_cor ≤ Pre.lam m / 2 := (min_le_left _ _).trans (min_le_left _ _)
        have hδ_term : δ_cor ≤ Pre.δ_term m / 2 := (min_le_left _ _).trans (min_le_right _ _)
        rcases hw with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨hF', _⟩
        · left; linarith [(abs_lt.mp hd0).1, h0.1, hv0_gt, hδ_lam]
        · left; linarith [(abs_lt.mp hd0).1, h0, hPre.hlam_le1024 m, hδ_lam]
        · right; simp only [Bool.false_eq_true, ↓reduceIte] at h1; rw [h1] at hd1
          have htri := abs_add_le ((q.2 : Euc 2) 1 - (-δ_t)) (-δ_t)
          rw [sub_add_cancel, abs_neg, abs_of_pos hδt0] at htri
          linarith [htri, hd1, hδt_lt, hδ_term]
        · exact Bool.noConfusion hF'
    hCompactSlab_clear_body := fun x j q hq_lo hq_hi hq_snd hq_slab => by
      let p := pOf x j
      let y := (D.Body.branch x).target j
      let t := s2bParBranchTorusIdx y
      let m := r2bChildATargetLabel sep y
      have hF := hTarg_isF x j
      have hy : y = s2bBranchOfTor sep.hG_eq t false := hTarg_yA x j
      have hpy : (Sel.partner p.1 p.2).1 = y := (hTarg_eq x j).symm
      have hq_hi' : ‖euc4FstCLM q‖ ≤ 1 - Pre.c_LT t / 64 := by
        simpa only [hEntry_cLam x j] using hq_hi
      have hge_lo : Pre.r_cor_lo m ≤ Pre.r_nT t := by
        have h := hPre.hrnT_ge t; rwa [← hy] at h
      have hrc_le : G.r_col (s2bOppBranch y) ≤ Pre.r_nT t :=
        (hPre.hrcol_le_max y hF).trans ((le_max_left _ _).trans ((hPre.hrcl_ge m).trans ((hPre.hrcorlo_ge m).trans hge_lo)))
      have h34_le : (3 / 4 : ℝ) ≤ Pre.r_nT t :=
        (le_max_right _ _).trans ((hPre.hrcl_ge m).trans ((hPre.hrcorlo_ge m).trans hge_lo))
      have hcol := r2b_09c_C_opp_extMap_eq_M_opp_A_par sep G y (q := q)
        (max_le (hrc_le.trans hq_lo.le) (h34_le.trans hq_lo.le))
        (hq_hi'.trans (by linarith [hPre.hcLT0 t])) (by linarith [hq_snd])
      let α_y := S1.parTorusAlpha t.1 t.2.1 t.2.2
      let ρ_y := S1.parTorusRho t.1 t.2.1 t.2.2
      let sgn_y := S1.parTorusSgn t.1 t.2.1 t.2.2
      have hPR := (r2b_09d3_parRoom_caseA hClear t (D.W.old.s_star p)
        (hPost.hSharp.toTight.hs_tight p) (1 / 4) (by norm_num) le_rfl).1 (euc4SndCLM q) hq_snd
      let q_M_euc : Euc4 := childA_A_par sgn_y (if y.2.1.isRight then 8 * α_y else -(8 * α_y)) ρ_y q
      have hqM_fst : ‖euc4FstCLM q_M_euc‖ = ‖euc4FstCLM q‖ := childA_A_par_fst_norm _ _ _ _
      have hqM_snd : ‖euc4SndCLM q_M_euc‖ ≤ 3 / 4 := by
        dsimp only [q_M_euc, childA_A_par]
        change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 3 / 4
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, hF]; simpa using hPR
      let p_M : StandardHandle :=
        (⟨euc4FstCLM q_M_euc, mem_closedBall_zero_iff.mpr (by rw [hqM_fst]; linarith [hq_hi', hPre.hcLT0 t])⟩,
         ⟨euc4SndCLM q_M_euc, mem_closedBall_zero_iff.mpr (hqM_snd.trans (by norm_num))⟩)
      have hpM_eq : (G.C (s2bOppBranch y)).disc.extMap q = (sep.M_B1 m).disc.framing p_M := by
        rw [← hcol]
        have hMB : (r2bChildAMOppCap sep m y.2.1.isRight).disc.extMap q_M_euc = (sep.M_B1 m).disc.extMap q_M_euc := by
          rw [hF]; rfl
        rw [hMB, ← (sep.M_B1 m).disc.extMap_eq p_M]
        exact congrArg (sep.M_B1 m).disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod q_M_euc).symm
      rw [hpM_eq]
      refine Set.disjoint_left.mp hPost.hZpre_disj_body ?_
      unfold r2b09D3ZPre
      refine mem_iUnion.mpr ⟨m, p_M, ⟨?_, ?_, hqM_snd, Or.inl ?_⟩, rfl⟩
      · change Pre.r_cor_lo m ≤ ‖euc4FstCLM q_M_euc‖; rw [hqM_fst]; exact hge_lo.trans hq_lo.le
      · change ‖euc4FstCLM q_M_euc‖ ≤ Pre.r_hi_lab m; rw [hqM_fst]
        exact hq_hi'.trans ((le_max_right _ _).trans (by have h := hPre.hrhiT_le_lab t; rwa [← hy] at h))
      · change Pre.lam m / 2 ≤ (euc4SndCLM q_M_euc) 0
        have heq0 : (euc4SndCLM q_M_euc) 0 = ρ_y * (euc4SndCLM q) 0 := by
          dsimp only [q_M_euc, childA_A_par]
          change ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) 0 = _
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
        rw [heq0]
        have hτ_gt : (3 / 4 : ℝ) * r2bTauMin Sel y < D.W.old.τ_star p := by
          have h1 := (abs_lt.mp (hPost.hSharp.hτ_close p)).1; have h2 := D.W.old.hτp_ge p
          rw [hPost.hSharp.hτ_min_eq, hpy] at h1 h2; linarith
        have hq0_gt : 2 * r2bTauMin Sel y < (euc4SndCLM q) 0 := by
          linarith [(abs_lt.mp hq_slab).1, (r2bTauMin_bounds Sel y).1]
        have hρ0 : 0 < ρ_y := (S1.parTorus_bounds t.1 t.2.1 t.2.2).2.1
        linarith [hPre.hlam_le y hF, mul_lt_mul_of_pos_left hq0_gt hρ0, hPre.hlam_pos m]
    hEntryImg_clear_body := fun x j z hz59 hz1 hzsnd => by
      let p := pOf x j
      let y := (D.Body.branch x).target j
      let t := s2bParBranchTorusIdx y
      have hy : y = yA t := hTarg_yA x j
      have hpy : (Sel.partner p.1 p.2).1 = y := (hTarg_eq x j).symm
      have htp : s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t := congrArg s2bParBranchTorusIdx hpy
      have hz29 : 29 / 32 ≤ ‖euc4FstCLM z‖ := by linarith
      let sgn_p := (D.GN.glued p).sgnV1
      let q_pt : Euc4 := r2b_09b_straightEntryMap (tr_opp (yA t))
        (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
        (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn_p (Pre.c_LT t) z
      have hQ_eq : (G.C (s2bOppBranch y)).disc.extMap
          (r2b_09b_straightEntryMap (tr_opp y) (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
            (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn_p (entryBundleFn x j).c_Lam z) =
          (G.C (s2bOppBranch (yA t))).disc.extMap q_pt := by
        rw [hEntry_cLam x j]
        exact r2b_09d3_extMap_straightEntry_eq_of_branch_eq tr_opp hy _ _ _ _ _ _ _ _ _
      rw [hQ_eq]
      have hMem_Ke : (G.C (s2bOppBranch (yA t))).disc.extMap q_pt ∈ K_entry_union :=
        r2b_09d3_cast_tor_prop
          (P := fun t' => (G.C (s2bOppBranch (yA t'))).disc.extMap
            (r2b_09b_straightEntryMap (tr_opp (yA t'))
              (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
              (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn_p (Pre.c_LT t') z) ∈ K_entry_union)
          htp (hPost.hMem_Kentry p sgn_p z hz29 hz1.le hzsnd)
      intro hInBody
      obtain ⟨z', hz'⟩ := mem_iUnion.mp hInBody
      rw [D.hEnv z', (D.B.branch z').hBody_eq] at hz'
      rcases hz' with hBase | hTor
      · exact Set.disjoint_left.mp (hPost.hKentry_clear_base_and_neck z').1 hMem_Ke hBase
      · obtain ⟨k', hk'⟩ := mem_iUnion.mp hTor
        let p' : S2BPuncIdx Sel := ⟨z', (D.B.branch z').puncEquiv k'⟩
        rcases D.GN.hTorus_sub_neck_outer p' (D.B.branch z').hρx0 ((D.B.branch z').hρx_le k') hk' with hNeck | hOuter
        · exact Set.disjoint_left.mp ((hPost.hKentry_clear_base_and_neck z').2 k') hMem_Ke hNeck
        · let hEp_t : R2BChildAEntryBundle (isB := (yA t).2.1.isRight) (tr_opp (yA t))
              (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
              (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn_p
              (Pre.r_nT t) (Pre.r_hiT t) (r2bTauMin Sel (yA t) / 4) :=
            r2b_09d3_transportEntryBundle_tor tr_opp htp (E_p p sgn_p)
          have hcl : hEp_t.c_Lam = Pre.c_LT t :=
            (r2b_09d3_transportEntryBundle_tor_cLam tr_opp htp _).trans
              ((hEp_cLam p sgn_p).trans (congrArg Pre.c_LT htp))
          have hQb_raw := hEp_t.hQ_bounds z hz29 hz1.le hzsnd
          have hQb1 : Pre.r_nT t < ‖euc4FstCLM q_pt‖ := by
            simpa only [q_pt, hcl] using hQb_raw.1
          have hQb2 : ‖euc4FstCLM q_pt‖ < 1 := by
            simpa only [q_pt, hcl] using hQb_raw.2.1
          have hQb3 : ‖euc4SndCLM q_pt‖ < 15 / 16 := by
            simpa only [q_pt, hcl] using hQb_raw.2.2.1
          have hnotOwn : (tr_opp (yA t)).H q_pt ∉
              s2bShellPinched false (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
                (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn_p '' swarmFullThickTorus4D := by
            have hyAF : (yA t).2.1.isRight = false := rfl
            simpa only [q_pt, hcl, hyAF] using ((hQb_raw.2.2.2.2 hz1).1 hz59).2
          have hθq := hPre.hθT t q_pt hQb1 hQb2.le (by linarith [hQb3])
          have hslab : |(euc4SndCLM q_pt) 0 - 8 * D.W.old.τ_star p| < r2bTauMin Sel (yA t) :=
            r2b_09d3_cast_tor_prop
              (P := fun t' => |(euc4SndCLM (r2b_09b_straightEntryMap (tr_opp (yA t'))
                  (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
                  (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn_p (Pre.c_LT t') z)) 0 -
                  8 * D.W.old.τ_star p| < r2bTauMin Sel (yA t'))
              htp (hPost.hQp_slab p sgn_p z hz29 hz1.le hzsnd)
          have hpyA : (Sel.partner p.1 p.2).1 = yA t := hpy.trans hy
          have hExcl : (G.C (s2bOppBranch (yA t))).disc.extMap q_pt ∉
              cdxUltra25_widePlanTEnd D.W.old p' (D.GN.glued p').sgnV1 '' swarmFullThickTorus4D :=
            r2b_09d3_verticalSlab_clear_shell_cast (W := D.W) hPost.hV_eq hPost.hSharp hCaseA hPost.hWideV p sgn_p
              hpyA (tr_opp (yA t)) q_pt hθq.1 hθq.2.1.le hθq.2.2 hQb3 hslab hnotOwn
              p' (D.GN.glued p').sgnV1 (fun h => by rw [h])
          exact hExcl (D.GN.hOuter_sub_shell p' hOuter) }

/-- **Master Selected-Wide Case-A `Body + ChildA` Closure with Optional Extra Reservation (`k = 0`)**:
For EVERY selected Case-A family `(sep, G, Sel)` under `hClear` + `hGuard`, AND any optional
additional closed reservation `Z_extra_res` (off Stage-1 and generic cores/seams) and positive
torus-indexed ceiling `b_extra`, constructs an ACTUAL selected-wide body
`D : CdxUltra25SelectedWideBodyData Sel` (over the ORIGINAL `G`!) simultaneously carrying:
1. `Sub25SealOutCorBodyCert D.Body`,
2. `R2BSub25ChildAShellSpecV3 D.Body`,
3. literal **`Extra05ESub25ChildAData D.Body`** (`k = 0`, zero assumed `ChildA` specs!),
4. direct wide core-entry caps `∀ x j, CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA j)`,
5. `∀ p, D.W.old.ε_s p < b_extra (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)`, and
6. `Disjoint Z_extra_res (⋃ x, (D.Body.branch x).bodyEnv)`! -/
theorem r2b_09d3_exists_selectedWide_caseA_body_and_childA_reserve
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Cdx25p1CorridorGenericFamily sep)
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (Z_extra_res : Set M) (hZres_cl : IsClosed Z_extra_res)
    (hZres_stage : ∀ k, Disjoint Z_extra_res (S1.T k).stage.toThickened.thickening)
    (hZres_core : Disjoint Z_extra_res (cdxUltra25_genericCoreSeamUnion G))
    (b_extra : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb_extra : ∀ t, 0 < b_extra t) :
    ∃ D : CdxUltra25SelectedWideBodyData Sel,
      Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
      Nonempty (R2BSub25ChildAShellSpecV3 D.Body) ∧
      Nonempty (Extra05ESub25ChildAData D.Body) ∧
      (∀ x (j : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA j)) ∧
      (∀ p, D.W.old.ε_s p < b_extra (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)) ∧
      Disjoint Z_extra_res (⋃ x, (D.Body.branch x).bodyEnv) := by
  obtain ⟨Pre, hPre⟩ := r2b_09d3_exists_preWData Qv hLift hFull outCaps probe S1 hClear sep G Sel
  obtain ⟨D, K_entry_union, hPost⟩ := r2b_09d3_exists_postWData Qv hLift hFull outCaps probe S1 hClear sep G Sel
    hCaseA hGuard Pre hPre Z_extra_res hZres_cl hZres_stage hZres_core b_extra hb_extra
  let SpecV3 : R2BSub25ChildAShellSpecV3 D.Body :=
    r2b_09d3_buildSpecV3 hClear.1 hCaseA Pre hPre D K_entry_union hPost
  obtain ⟨A⟩ := r2b_09d1b_sub25_childA_of_specV3 Qv hLift hFull outCaps probe hε hεA S1 hClear.1 sep G D.Body SpecV3
  exact ⟨D, cdx25p1_selectedWide_OutCor_cert D, ⟨SpecV3⟩, ⟨A⟩,
    cdxAstra25_wideChildA_of_literal D A, hPost.hSmall_extra, hPost.hZres_disj_body⟩

/-- **Unconditional Selected-Wide Case-A `Body + ChildA` Closure (`k = 0`, zero extra arguments)**. -/
theorem r2b_09d3_exists_selectedWide_caseA_body_and_childA
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Cdx25p1CorridorGenericFamily sep)
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hGuard : cdxUltra25_selectedLimitClear Sel) :
    ∃ D : CdxUltra25SelectedWideBodyData Sel,
      Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
      Nonempty (R2BSub25ChildAShellSpecV3 D.Body) ∧
      Nonempty (Extra05ESub25ChildAData D.Body) ∧
      (∀ x (j : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA j)) := by
  obtain ⟨D, hCert, hSpec, hA, hCoreA, _, _⟩ :=
    r2b_09d3_exists_selectedWide_caseA_body_and_childA_reserve Qv hLift hFull outCaps probe hε hεA S1 hClear
      sep G Sel hCaseA hGuard ∅ isClosed_empty (fun _ => empty_disjoint _) (empty_disjoint _)
      (fun _ => 1) (fun _ => one_pos)
  exact ⟨D, hCert, hSpec, hA, hCoreA⟩

/-- **Closed-Local-Fill Selected-Wide Case-A `Body + ChildA` Closure (`k = 0`)**:
Under `V0Stage1ClosedLocalFillClear S1`, `hGuard` is discharged automatically! -/
theorem r2b_09d3_selectedWide_caseA_body_and_childA_of_closedLoc
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hClosed : V0Stage1ClosedLocalFillClear S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Cdx25p1CorridorGenericFamily sep)
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    ∃ D : CdxUltra25SelectedWideBodyData Sel,
      Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
      Nonempty (R2BSub25ChildAShellSpecV3 D.Body) ∧
      Nonempty (Extra05ESub25ChildAData D.Body) ∧
      (∀ x (j : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA j)) :=
  r2b_09d3_exists_selectedWide_caseA_body_and_childA Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel
    hCaseA (cdxUltra25_selectedLimitClear_of_closedLoc hClosed)

/-- **Direct Round-1 Witness from Selected Case-A + `ChildB` Only (`ChildA` 100% Discharged!)**:
For any guarded selected Case-A family, given ONLY a direct-meridian provider (`ChildB`) on the
selected wide body `D`, builds the untouched frozen `V0Round1WitnessV3` with ZERO `ChildA` obligation! -/
theorem r2b_09d3_round1_of_selectedWide_caseA_and_direct_meridians
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Cdx25p1CorridorGenericFamily sep)
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hChildB : ∀ D : CdxUltra25SelectedWideBodyData Sel,
      ∀ x (j : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)) :
    ∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2) := by
  obtain ⟨D, _, _, _, hCoreA⟩ :=
    r2b_09d3_exists_selectedWide_caseA_body_and_childA Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel
      hCaseA hGuard
  obtain ⟨caps⟩ := cdxUltra25_directCaps_of_coreEntry D.B hCoreA (hChildB D)
  exact cdxUltra25_round1_of_wide_direct_caps probe hClear.1 D.B caps

end ModularSelectedWideCaseA

#print axioms Poincare4DModern.Core.r2b_09d3_exists_theta_prox_radius
#print axioms Poincare4DModern.Core.r2b_09d3_verticalSlab_clear_shell
#print axioms Poincare4DModern.Core.r2b_09d3_exists_selectedWide_caseA_body_and_childA_reserve
#print axioms Poincare4DModern.Core.r2b_09d3_exists_selectedWide_caseA_body_and_childA
#print axioms Poincare4DModern.Core.r2b_09d3_selectedWide_caseA_body_and_childA_of_closedLoc
#print axioms Poincare4DModern.Core.r2b_09d3_round1_of_selectedWide_caseA_and_direct_meridians

end Poincare4DModern.Core
