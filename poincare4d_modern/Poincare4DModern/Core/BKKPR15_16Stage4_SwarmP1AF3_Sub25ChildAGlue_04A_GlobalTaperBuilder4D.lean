import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_04A1_ModelTaperSetup4D

/-!
# Sub2.5 Concrete Case-A `ChildA` Gluing — Module 04A: Global Case-A Model-Taper Builder
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_04A_GlobalTaperBuilder4D`)

Constructs the global body-clear `C^∞` 4D `C`-curve continuation & collar-gluing map
`F_cap : Euc4 → Euc4` directly on any reserved Case-A wide body `B : CdxUltra25WideBodyData R.GN`
for every puncture `(x, j)` and every prescribed `0 < δ_t < (R.TG y hyA).δ_t_max`, `0 < δ_w ≤ 1/8`,
bypassing the unusable universal vertical-slab fields of `R2BSub25ChildAShellSpec`/`V2`:
- **Zone 1 (`‖x‖ ≤ 19/32`)**: exact central offset slice `(0, -δ_t)` of `sep.M_B1 l_y`.
- **Zone 2 (`19/32 < ‖x‖ ≤ 25/32`)**: 3-leg `C`-curve corridor cleared by `KC_res ⊆ R.Z_res`.
- **Zone 3 (`25/32 < ‖x‖ ≤ 29/32`)**: fiber-expansion annulus cleared by `KSlab (1 - c_Lam/64) ⊆ R.Z_res`.
- **Zone 4a (`29/32 < ‖x‖ ≤ 59/64`)**: inner entry annulus cleared by `KSlab (1 - c_Lam/64) ⊆ R.Z_res`.
- **Zone 4b (`59/64 ≤ ‖x‖ < 1`)**: outer entry annulus landing in `R.Z_obs`, clearing all
  kept bases and glued necks via `sub25ChildAGlue_wideBody_clear_Zobs_of_not_shell` and clearing
  EVERY outer shell `p'` (both `p' = p` and `p' ≠ p`) via `sub25ChildAGlue_verticalSlab_clear_shell`!
- **Boundary (`‖x‖ = 1`)**: exact agreement with `((B.branch x).bA j).map` via
  `cdxUltra25_wideGlued_basisA_old_eq` + `(R.entryB p).hQ_bdy` + `r2b_09c_C_opp_extMap_eq_M_opp_A_par`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 3000000 in
/-- **Master Global Case-A Model-Taper Builder (`sub25ChildAGlue_exists_caseA_modelTaper`)**:
For any reserved wide-plan + glued-neck package `R` and obstacle-clear wide body `B : CdxUltra25WideBodyData R.GN`,
constructs `Sub25ChildAGlueCaseAModelTaperData` for every puncture `(x, j)` and every prescribed
`0 < δ_t < (R.TG y hyA).δ_t_max`, `0 < δ_w ≤ 1 / 8`. -/
theorem sub25ChildAGlue_exists_caseA_modelTaper
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hS1_clear : P1AStage4Stage1Clear ε Z_extra S1)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false}
    {b_ext : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ}
    (R : Sub25ChildAGlueReservedPlanGNData Qv hLift S1 sep G Sel hCaseA b_ext)
    (B : CdxUltra25WideBodyData R.GN)
    (hBase_obs : ∀ z, Disjoint
      ((B.branch z).C'.disc.framing '' {q : StandardHandle | ∀ k : Fin (B.branch z).g,
        (R.GN.glued ⟨z, (B.branch z).puncEquiv k⟩).r ≤
          ‖(q.1 : Euc 2) - (((B.branch z).puncEquiv k).1 : Euc 2)‖})
      R.Z_obs)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    {δ_t δ_w : ℝ}
    (hδt0 : 0 < δ_t)
    (hδt_lt : δ_t < (R.TG (Sel.partner x ((B.branch x).puncEquiv j)).1
      (hCaseA ⟨x, (B.branch x).puncEquiv j⟩)).δ_t_max)
    (hδw0 : 0 < δ_w) (_hδw_le : δ_w ≤ 1 / 8) :
    Nonempty (Sub25ChildAGlueCaseAModelTaperData sep B x j
      (R.TG (Sel.partner x ((B.branch x).puncEquiv j)).1
        (hCaseA ⟨x, (B.branch x).puncEquiv j⟩)).r_near δ_t δ_w) := by
  let p : S2BPuncIdx Sel := ⟨x, (B.branch x).puncEquiv j⟩
  let y := (Sel.partner p.1 p.2).1
  have hyA : y.2.1.isRight = false := hCaseA p
  let y_opp := s2bOppBranch y
  let t_y := s2bParBranchTorusIdx y
  let l_y := r2bChildATargetLabel sep y
  let T := R.TG y hyA
  let EB := R.entryB p
  let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
  let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
  let sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
  let o_y : ℝ := -(8 * α_y)
  let τ := R.W.old.τ_star p
  let φ := R.W.old.φ_star p
  let s := R.W.old.s_star p
  let ε_s := R.W.old.ε_s p
  let ε_t0 := R.W.old.ε_t0 p
  let ε_t1 := R.W.old.ε_t1 p
  let sgn := (R.GN.glued p).sgnV1
  let v0_s : ℝ := ρ_y * (8 * τ)
  let v1_s : ℝ := o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s)
  let r_near := T.r_near
  let r_cor_hi := T.r_cor_hi
  let c_Lam := EB.c_Lam
  let Z_body : Set M := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (B.branch z).bodyEnv
  have hδt_lt' : δ_t < T.δ_t_max := hδt_lt
  have hp := R.W.old.hp_params p
  have hτ_gt : 3 / 4 * sub25ChildAGlue_tauMin Sel y < τ := R.hSlab.hτ_lower p
  have hτ_pos : 0 < τ := R.hSlab.hτ_pos p
  have hτ_tight : |τ| ≤ 1 / 32 := R.hSlab.hτ_tight p
  have hs_tight : |s| ≤ 1 / 64 := R.hSlab.hs_tight p
  have hεt1_le : ε_t1 ≤ 1 / 1024 := by linarith [hp.hεt1_le, hp.hεs_le]
  have hS1_ty := hS1_clear.1 t_y
  have hαy0 : 0 < α_y := hS1_ty.1
  have hαy200 : α_y ≤ 1 / 200 := hS1_ty.2.1
  have hρy8 : ρ_y ≤ α_y / 8 := hS1_ty.2.2.1
  have hρ0 : 0 < ρ_y := (S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2).2.1
  have hrn_34 : 3 / 4 ≤ r_near := (le_max_right _ _).trans T.hrn_ge
  have hrn_lt1 : r_near < 1 := T.hrn_lt_cor.trans T.hrcor_lt1
  have hcLam_pos : 0 < c_Lam := EB.hc_pos
  have hcLam_half : c_Lam ≤ 1 / 2 := EB.hc_le_half
  have hcLam_gap : c_Lam ≤ r_cor_hi - r_near := EB.hc_le_gap
  have hcLam_le1m : c_Lam ≤ 1 - r_near := by linarith [T.hrcor_lt1]
  have hcLam_eq : c_Lam = T.c_Lam := R.hEntry_cLam p
  have hv0_nn : 0 ≤ v0_s := by dsimp only [v0_s]; positivity
  obtain ⟨hApar_bd, hApar_negA, hv1_abs, hv1_negA, hv0_lt_c0⟩ :=
    sub25ChildAGlue_caseA_Apar_bounds sgn_y hαy0 hαy200 hρ0 hρy8 hτ_tight hs_tight
  change |v1_s| ≤ 8 * α_y + ρ_y / 8 at hv1_abs
  change v1_s < 0 at hv1_negA
  change v0_s < 3 / 8 at hv0_lt_c0
  -- Global `Z_res` clearance from `B` and compact thickening `δ_cor > 0` for the 3-leg `C`-curve!
  have hZres_disj_body : Disjoint R.Z_res Z_body :=
    sub25ChildAGlue_wideBody_disj_Zres B R.hZres_sub_Zobs R.hZobs_sub_WZ R.hRaw_disj_Zres hBase_obs
  have hv0_ge : ρ_y * (4 * sub25ChildAGlue_tauMin Sel y) ≤ v0_s := by
    dsimp only [v0_s]; nlinarith [hτ_gt, hρ0, (sub25ChildAGlue_tauMin_bounds Sel y).1]
  have h8s : |((if sgn_y then -ρ_y else ρ_y) * (8 * s))| ≤ ρ_y / 8 := by
    have hsgn : |if sgn_y then -ρ_y else ρ_y| = ρ_y := by cases sgn_y <;> simp [abs_of_pos hρ0]
    rw [abs_mul, hsgn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; nlinarith [hs_tight, hρ0]
  obtain ⟨δ_cor, hδcor0, hCor_disj⟩ := sub25ChildAGlue_corridor_thickening_clear_body_of_wide_disj
    (sep.M_B1 l_y) B.hBody_union_cl
    (y1_lo := -(8 * α_y) - ρ_y / 8) (v1_s := v1_s) (y1_hi := -(8 * α_y) + ρ_y / 8)
    (mul_pos hρ0 (by have := (sub25ChildAGlue_tauMin_bounds Sel y).1; positivity)) hv0_ge
    (by linarith [hρy8, hαy200]) (by dsimp only [v1_s, o_y]; linarith [(abs_le.mp h8s).1])
    (by dsimp only [v1_s, o_y]; linarith [(abs_le.mp h8s).2])
    (by linarith [hρy8, hαy0]) hδt0 hδt_lt' T.hδtmax4
    (hZres_disj_body.mono_left (R.hKC_sub_Zres y hyA))
  -- Strict margin `M_curve < 3/4` and inner fiber scale `σ_tiny ∈ (0, 1]`.
  let M_curve : ℝ := Real.sqrt ((3 / 8 : ℝ) ^ 2 + max (v1_s ^ 2) (δ_t ^ 2))
  have hMcurve_nn : 0 ≤ M_curve := Real.sqrt_nonneg _
  have hMcurve_lt : M_curve < 3 / 4 := by
    have hv1_lt : |v1_s| < 1 / 16 := by linarith [hv1_abs, hαy200, hρy8]
    have hv1_sq : v1_s ^ 2 < (1 / 16 : ℝ) ^ 2 := by nlinarith [abs_lt.mp hv1_lt]
    have hδ_sq : δ_t ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith [hδt0, hδt_lt', T.hδtmax4]
    have hmax_lt : max (v1_s ^ 2) (δ_t ^ 2) < (1 / 4 : ℝ) ^ 2 := max_lt (by linarith) hδ_sq
    have hsq_eq : M_curve ^ 2 = (3 / 8 : ℝ) ^ 2 + max (v1_s ^ 2) (δ_t ^ 2) := Real.sq_sqrt (by positivity)
    nlinarith only [hMcurve_nn, hsq_eq, hmax_lt]
  let m_negA : ℝ := min (-v1_s) δ_t
  have hmnegA_pos : 0 < m_negA := lt_min (by linarith [hv1_negA]) hδt0
  let σ_tiny : ℝ :=
    min 1 (min (δ_w / ρ_y) (min (δ_cor / ρ_y) (min ((3 / 4 - M_curve) / ρ_y) (m_negA / (2 * ρ_y)))))
  have hσ0 : 0 < σ_tiny :=
    lt_min zero_lt_one (lt_min (div_pos hδw0 hρ0)
      (lt_min (div_pos hδcor0 hρ0) (lt_min (div_pos (by linarith) hρ0) (div_pos hmnegA_pos (by positivity)))))
  have hσ1 : σ_tiny ≤ 1 := min_le_left _ _
  have hσ_dw : σ_tiny * ρ_y ≤ δ_w :=
    (le_div_iff₀ hρ0).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hσ_cor : σ_tiny * ρ_y ≤ δ_cor :=
    (le_div_iff₀ hρ0).mp ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hσ_cb : σ_tiny * ρ_y ≤ 3 / 4 - M_curve :=
    (le_div_iff₀ hρ0).mp ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hσ_negA : σ_tiny * ρ_y ≤ m_negA / 2 := by
    have h1 : σ_tiny ≤ m_negA / (2 * ρ_y) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * ρ_y)).mp h1]
  -- Glue `F_in` and `F_out := childA_A_par ∘ Q` on `U_full ⊇ K_H` and extend to global `F_cap`.
  let F_in : Euc4 → Euc4 :=
    r2b_09c_Fin false sgn_y sgn r_near c_Lam φ v0_s v1_s (3 / 8) δ_t σ_tiny ρ_y ε_t1
  let Q : Euc4 → Euc4 :=
    r2b_09b_straightEntryMap (isB := false) T.tr_opp τ φ s ε_s ε_t0 ε_t1 sgn c_Lam
  let F_out : Euc4 → Euc4 := fun z => childA_A_par sgn_y o_y ρ_y (Q z)
  let F_local : Euc4 → Euc4 := fun z => if ‖euc4FstCLM z‖ < 233 / 256 then F_in z else F_out z
  let U_in : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z‖ < 117 / 128}
  let U_out : Set Euc4 := EB.U_Q ∩ {z : Euc4 | 29 / 32 < ‖euc4FstCLM z‖}
  let U_full : Set Euc4 := U_in ∪ U_out
  have hUin_open : IsOpen U_in := isOpen_lt euc4FstCLM.continuous.norm continuous_const
  have hUout_open : IsOpen U_out := EB.hUQ_open.inter (isOpen_lt continuous_const euc4FstCLM.continuous.norm)
  have hOverlap : ∀ z : Euc4, 29 / 32 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 117 / 128 →
      F_in z = F_out z := fun z hr0 hr1 => by
    have h1 := r2b_09c_Fin_eq_A_par_prodEntryMap false sgn_y sgn (r_near := r_near) hcLam_pos hcLam_half
      φ o_y ρ_y τ s (3 / 8) δ_t σ_tiny ε_t1 (z := z) (by linarith) (by linarith)
    have h2 : Q z = r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z :=
      r2b_09b_straightEntryMap_eq_prod (isB := false) T.tr_opp τ φ s ε_s ε_t0 ε_t1 sgn c_Lam hr1
    dsimp only [F_in, F_out]; rw [h2]; exact h1
  have hFloc_in : ∀ z : Euc4, ‖euc4FstCLM z‖ < 117 / 128 → F_local z = F_in z := fun z hz => by
    dsimp only [F_local]
    split_ifs with hlt
    · rfl
    · exact (hOverlap z (by linarith) hz.le).symm
  have hFloc_out : ∀ z : Euc4, 29 / 32 < ‖euc4FstCLM z‖ → F_local z = F_out z := fun z hz => by
    dsimp only [F_local]
    split_ifs with hlt
    · exact hOverlap z hz.le (by linarith)
    · rfl
  have hKH_sub : {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} ⊆ U_full := by
    intro z hz; by_cases hlt : ‖euc4FstCLM z‖ < 117 / 128
    · exact Or.inl hlt
    · push Not at hlt
      exact Or.inr ⟨EB.hKent_UQ ⟨by linarith only [hlt], hz.1, hz.2⟩,
        by change 29 / 32 < ‖euc4FstCLM z‖; linarith only [hlt]⟩
  have hFloc_cd : ContDiffOn ℝ ∞ F_local U_full := by
    intro z hz; rcases hz with hzin | hzout
    · have hzin' : ‖euc4FstCLM z‖ < 117 / 128 := hzin
      have hev : F_local =ᶠ[𝓝 z] F_in := by
        filter_upwards [hUin_open.mem_nhds hzin] with z' hz'; exact hFloc_in z' hz'
      exact ((contDiffOn_r2b_09c_Fin false sgn_y sgn hcLam_pos hcLam_half φ v0_s v1_s (3 / 8) δ_t σ_tiny ρ_y ε_t1).contDiffAt
        ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds
          (by change ‖euc4FstCLM z‖ < 61 / 64; linarith only [hzin']))).congr_of_eventuallyEq hev |>.contDiffWithinAt
    · have hev : F_local =ᶠ[𝓝 z] F_out := by
        filter_upwards [hUout_open.mem_nhds hzout] with z' hz'; exact hFloc_out z' hz'.2
      exact ((contDiff_childA_A_par sgn_y o_y ρ_y).contDiffAt.comp z
        (EB.hQ_cd.contDiffAt (EB.hUQ_open.mem_nhds hzout.1))).congr_of_eventuallyEq hev |>.contDiffWithinAt
  obtain ⟨F_cap, U_eq, hFcap_cd, hUeq_open, hKH_Ueq, hFcap_eq⟩ :=
    r2b_09c_exists_global_extension (hUin_open.union hUout_open) hKH_sub hFloc_cd
  have hp_KH : ∀ q : StandardHandle, handleToEuc4 q ∈ {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} := fun q =>
    ⟨by rw [handleToEuc4, sub25ChildAGlue_fst_euc2Prod]; exact mem_closedBall_zero_iff.mp q.1.2,
     by rw [handleToEuc4, sub25ChildAGlue_snd_euc2Prod]; exact mem_closedBall_zero_iff.mp q.2.2⟩
  -- Helper: `M_B1 l_y` collar identity with `G.C y_opp`!
  have hCol_eq : ∀ q : Euc4, max (G.r_col y_opp) (3 / 4 : ℝ) ≤ ‖euc4FstCLM q‖ →
      ‖euc4FstCLM q‖ ≤ 1 → ‖euc4SndCLM q‖ ≤ 1 →
      (sep.M_B1 l_y).disc.extMap (childA_A_par sgn_y o_y ρ_y q) = (G.C y_opp).disc.extMap q := by
    intro q h1 h2 h3
    have hcol := r2b_09c_C_opp_extMap_eq_M_opp_A_par sep G y (q := q) h1 h2 h3
    dsimp only at hcol
    have hsub : ∀ (b : Bool), b = false →
        (r2bChildAMOppCap sep l_y b).disc.extMap
          (childA_A_par sgn_y (if b then 8 * α_y else -(8 * α_y)) ρ_y q) =
          (sep.M_B1 l_y).disc.extMap (childA_A_par sgn_y o_y ρ_y q) := by
      rintro _ rfl; rfl
    exact (hsub _ hyA).symm.trans hcol
  -- Assemble all 12 fields of `Sub25ChildAGlueCaseAModelTaperData`!
  refine ⟨{
    F_cap := F_cap
    θ_rot := φ + Real.pi
    ρ_rad := childA_rhoRad r_near c_Lam
    hF_cd := hFcap_cd
    hF_bij := fun q => by
      set z := handleToEuc4 q
      have hzKH := hp_KH q
      have hev_cap : F_cap =ᶠ[𝓝 z] F_local := by
        filter_upwards [hUeq_open.mem_nhds (hKH_Ueq hzKH)] with z' hz'; exact hFcap_eq z' hz'
      rw [hev_cap.fderiv_eq]
      by_cases hlt : ‖euc4FstCLM z‖ < 117 / 128
      · have hev : F_local =ᶠ[𝓝 z] F_in := by
          filter_upwards [hUin_open.mem_nhds hlt] with z' hz'; exact hFloc_in z' hz'
        rw [hev.fderiv_eq]
        exact r2b_09c_Fin_bijective_fderiv false sgn_y sgn hrn_34 hrn_lt1 hcLam_pos hcLam_le1m
          hσ0 hσ1 hρ0.ne' hp.hεt1_pos (by linarith) hzKH.2
      · push Not at hlt
        have hzout : z ∈ U_out := ⟨EB.hKent_UQ ⟨by linarith only [hlt], hzKH.1, hzKH.2⟩,
          by change 29 / 32 < ‖euc4FstCLM z‖; linarith only [hlt]⟩
        have hev : F_local =ᶠ[𝓝 z] F_out := by
          filter_upwards [hUout_open.mem_nhds hzout] with z' hz'; exact hFloc_out z' hz'.2
        rw [hev.fderiv_eq]
        have hQ_diff : DifferentiableAt ℝ Q z :=
          (EB.hQ_cd.contDiffAt (EB.hUQ_open.mem_nhds hzout.1)).differentiableAt (by simp)
        have hA_diff : DifferentiableAt ℝ (childA_A_par sgn_y o_y ρ_y) (Q z) :=
          (contDiff_childA_A_par sgn_y o_y ρ_y).differentiable (by simp) _
        change Function.Bijective (fderiv ℝ (childA_A_par sgn_y o_y ρ_y ∘ Q) z)
        rw [fderiv_comp z hA_diff hQ_diff]
        exact (childA_A_par_bijective_fderiv sgn_y o_y hρ0.ne' (Q z)).comp
          (EB.hQ_bij z (by linarith) hzKH.1 hzKH.2)
    hF_maps := fun q => by
      set z := handleToEuc4 q
      have hzKH := hp_KH q
      rw [hFcap_eq z (hKH_Ueq hzKH)]
      by_cases h29 : ‖euc4FstCLM z‖ ≤ 29 / 32
      · rw [hFloc_in z (by linarith)]
        dsimp only [F_in, r2b_09c_Fin]
        rw [sub25ChildAGlue_fst_euc2Prod, sub25ChildAGlue_snd_euc2Prod,
          norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith)]
        have hfst_lt : childA_rhoRad r_near c_Lam ‖euc4FstCLM z‖ < 1 := by
          have hmono := (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m).monotone h29
          rw [childA_rhoRad_eq_lam (r := 29 / 32) (by norm_num) (by norm_num),
            childA_lam_linear (c_Lam := c_Lam) (r := 29 / 32) (by norm_num)] at hmono
          linarith only [hmono, hcLam_pos]
        refine ⟨hfst_lt.le, ?_⟩
        by_cases h25 : ‖euc4FstCLM z‖ ≤ 25 / 32
        · rw [childA_sigmaProf_eq_tiny h25]
          have htri := norm_add_le (childA_cCurvePath false v0_s v1_s (3 / 8) δ_t ‖euc4FstCLM z‖)
            (σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z))
          have hc_le : ‖childA_cCurvePath false v0_s v1_s (3 / 8) δ_t ‖euc4FstCLM z‖‖ ≤ M_curve := by
            have hsq := childA_cCurvePath_norm_sq_le false (v1_s := v1_s) (by norm_num) hv0_nn hv0_lt_c0.le hδt0 ‖euc4FstCLM z‖
            have hMsq : M_curve ^ 2 = (3 / 8 : ℝ) ^ 2 + max (v1_s ^ 2) (δ_t ^ 2) := Real.sq_sqrt (by positivity)
            nlinarith only [hsq, hMsq, hMcurve_nn, norm_nonneg (childA_cCurvePath false v0_s v1_s (3 / 8) δ_t ‖euc4FstCLM z‖)]
          have hfib_lt : ‖σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)‖ < σ_tiny * ρ_y := by
            rw [norm_smul, Real.norm_of_nonneg hσ0.le]
            exact mul_lt_mul_of_pos_left (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2) hσ0
          linarith only [htri, hc_le, hfib_lt, hσ_cb]
        · push Not at h25
          have hsh := congrArg euc4SndCLM (r2b_09c_Fin_eq_A_par_shrink false sgn_y sgn r_near c_Lam φ
            o_y ρ_y τ s (3 / 8) δ_t σ_tiny ε_t1 h25.le)
          dsimp only [r2b_09c_Fin, childA_A_par] at hsh
          rw [sub25ChildAGlue_snd_euc2Prod, sub25ChildAGlue_snd_euc2Prod, sub25ChildAGlue_snd_euc2Prod] at hsh
          rw [hsh]
          have hσb := childA_sigmaProf_bounds hσ0 hσ1 ‖euc4FstCLM z‖
          exact (hApar_bd _ (sub25ChildAGlue_wC_bounds hτ_tight hs_tight hp.hεt1_pos hεt1_le
            (lt_of_lt_of_le hσ0 hσb.1) hσb.2 hzKH.2).1).trans (by norm_num)
      · push Not at h29
        rw [hFloc_out z h29]
        have hQb := EB.hQ_bounds z h29.le hzKH.1 hzKH.2
        refine ⟨by dsimp only [F_out]; rw [childA_A_par_fst_norm]; exact hQb.2.1.le, ?_⟩
        dsimp only [F_out, childA_A_par]; rw [sub25ChildAGlue_snd_euc2Prod]
        exact (hApar_bd _ hQb.2.2.1).trans (by norm_num)
    hF_open := fun q _ => by
      set z := handleToEuc4 q
      have hzKH := hp_KH q
      rw [hFcap_eq z (hKH_Ueq hzKH)]
      by_cases h29 : ‖euc4FstCLM z‖ ≤ 29 / 32
      · rw [hFloc_in z (by linarith)]
        dsimp only [F_in, r2b_09c_Fin]
        rw [sub25ChildAGlue_fst_euc2Prod, norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith)]
        have hmono := (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m).monotone h29
        rw [childA_rhoRad_eq_lam (r := 29 / 32) (by norm_num) (by norm_num),
          childA_lam_linear (c_Lam := c_Lam) (r := 29 / 32) (by norm_num)] at hmono
        linarith only [hmono, hcLam_pos]
      · push Not at h29
        rw [hFloc_out z h29]
        dsimp only [F_out]; rw [childA_A_par_fst_norm]
        exact (EB.hQ_bounds z h29.le hzKH.1 hzKH.2).2.1
    hF_bdy := fun q => by
      set z := handleToEuc4 q.1
      have hzKH := hp_KH q.1
      have hxn : ‖euc4FstCLM z‖ = 1 := by
        dsimp only [z, handleToEuc4]; rw [sub25ChildAGlue_fst_euc2Prod]; exact mem_sphere_zero_iff_norm.mp q.2
      rw [hFcap_eq z (hKH_Ueq hzKH), hFloc_out z (by linarith only [hxn])]
      have hQb := EB.hQ_bounds z (by linarith only [hxn]) hzKH.1 hzKH.2
      have hcol := hCol_eq (Q z) (T.hrn_ge.trans hQb.1.le) hQb.2.1.le (by linarith only [hQb.2.2.1])
      have hOld : ((S1.t t_y.1).torusMap t_y.2.1) (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap q)) =
          s2bPlanTEnd R.W.old p sgn (torusBasisAMap q) := by
        unfold s2bPlanTEnd; dsimp only [Function.comp_apply]; rw [hCaseA p]
      rw [hcol, EB.hQ_bdy q, hOld,
        ← cdxUltra25_wideGlued_basisA_old_eq R.W R.GN p hyA (B.branch x).hρx0 ((B.branch x).hρx_le j) q,
        ← (B.branch x).hbA_eq j q]
    hρ_id := fun _ _ hr => childA_rhoRad_eq_id hr
    hρ_strictMono := (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m).strictMonoOn _
    hρ_end := childA_rhoRad_at_19_32 r_near c_Lam
    hF_inner_core := fun u hu => by
      have hzKH : euc2ProdToEuc4 (u, 0) ∈ {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} :=
        ⟨by rw [sub25ChildAGlue_fst_euc2Prod]; linarith only [hu], by rw [sub25ChildAGlue_snd_euc2Prod, norm_zero]; norm_num⟩
      rw [hFcap_eq _ (hKH_Ueq hzKH), hFloc_in _ (by rw [sub25ChildAGlue_fst_euc2Prod]; linarith only [hu])]
      dsimp only [F_in, r2b_09c_Fin]
      rw [sub25ChildAGlue_fst_euc2Prod, sub25ChildAGlue_snd_euc2Prod,
        childA_H2D_eq_rot_of_le_25_32 (by linarith only [hu]),
        childA_cCurvePath_eq_cent false v0_s v1_s (3 / 8) δ_t hu,
        r2b_09b_fiberMap_zero, smul_zero, add_zero]
    hF_inner_fiber := fun q hq19 => by
      set z := handleToEuc4 q
      have hzKH := hp_KH q
      have hx19 : ‖euc4FstCLM z‖ ≤ 19 / 32 := by
        dsimp only [z, handleToEuc4]; rw [sub25ChildAGlue_fst_euc2Prod]; exact hq19
      rw [hFcap_eq z (hKH_Ueq hzKH), hFloc_in z (by linarith only [hx19])]
      dsimp only [F_in, r2b_09c_Fin]
      rw [sub25ChildAGlue_snd_euc2Prod, childA_cCurvePath_eq_cent false v0_s v1_s (3 / 8) δ_t hx19,
        childA_sigmaProf_eq_tiny (by linarith only [hx19]), add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg hσ0.le]
      exact (mul_le_mul_of_nonneg_left
        (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2).le hσ0.le).trans hσ_dw
    hF_taper_bounds := fun q hq19 => by
      set z := handleToEuc4 q
      have hzKH := hp_KH q
      have hx19 : 19 / 32 < ‖euc4FstCLM z‖ := by
        dsimp only [z, handleToEuc4]; rw [sub25ChildAGlue_fst_euc2Prod]; exact hq19
      rw [hFcap_eq z (hKH_Ueq hzKH)]
      by_cases h29 : ‖euc4FstCLM z‖ ≤ 29 / 32
      · rw [hFloc_in z (by linarith only [h29])]
        dsimp only [F_in, r2b_09c_Fin]
        rw [sub25ChildAGlue_fst_euc2Prod, sub25ChildAGlue_snd_euc2Prod,
          norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith only [h29])]
        have hr_gt : r_near < childA_rhoRad r_near c_Lam ‖euc4FstCLM z‖ :=
          (childA_rhoRad_at_19_32 r_near c_Lam).symm.trans_lt
            (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m hx19)
        refine ⟨hr_gt, ?_, ?_⟩
        · by_cases h25 : ‖euc4FstCLM z‖ ≤ 25 / 32
          · rw [childA_sigmaProf_eq_tiny h25]
            have htri := norm_add_le (childA_cCurvePath false v0_s v1_s (3 / 8) δ_t ‖euc4FstCLM z‖)
              (σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z))
            have hc_le : ‖childA_cCurvePath false v0_s v1_s (3 / 8) δ_t ‖euc4FstCLM z‖‖ ≤ M_curve := by
              have hsq := childA_cCurvePath_norm_sq_le false (v1_s := v1_s) (by norm_num) hv0_nn hv0_lt_c0.le hδt0 ‖euc4FstCLM z‖
              have hMsq : M_curve ^ 2 = (3 / 8 : ℝ) ^ 2 + max (v1_s ^ 2) (δ_t ^ 2) := Real.sq_sqrt (by positivity)
              nlinarith only [hsq, hMsq, hMcurve_nn, norm_nonneg (childA_cCurvePath false v0_s v1_s (3 / 8) δ_t ‖euc4FstCLM z‖)]
            have hfib_lt : ‖σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)‖ < σ_tiny * ρ_y := by
              rw [norm_smul, Real.norm_of_nonneg hσ0.le]
              exact mul_lt_mul_of_pos_left (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2) hσ0
            linarith only [htri, hc_le, hfib_lt, hσ_cb]
          · push Not at h25
            have hsh := congrArg euc4SndCLM (r2b_09c_Fin_eq_A_par_shrink false sgn_y sgn r_near c_Lam φ
              o_y ρ_y τ s (3 / 8) δ_t σ_tiny ε_t1 h25.le)
            dsimp only [r2b_09c_Fin, childA_A_par] at hsh
            rw [sub25ChildAGlue_snd_euc2Prod, sub25ChildAGlue_snd_euc2Prod, sub25ChildAGlue_snd_euc2Prod] at hsh
            rw [hsh]
            have hσb := childA_sigmaProf_bounds hσ0 hσ1 ‖euc4FstCLM z‖
            exact hApar_bd _ (sub25ChildAGlue_wC_bounds hτ_tight hs_tight hp.hεt1_pos hεt1_le
              (lt_of_lt_of_le hσ0 hσb.1) hσb.2 hzKH.2).1
        · by_cases h25 : ‖euc4FstCLM z‖ ≤ 25 / 32
          · rw [childA_sigmaProf_eq_tiny h25]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            have hc1 : (childA_cCurvePath false v0_s v1_s (3 / 8) δ_t ‖euc4FstCLM z‖) 1 ≤ max v1_s (-δ_t) :=
              childA_cCurvePath_snd_neg_of_false (v0_s := v0_s) (c₀ := 3 / 8) hv1_negA hδt0 ‖euc4FstCLM z‖
            have hfib1 : |σ_tiny * (r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)) 1| < σ_tiny * ρ_y := by
              rw [abs_mul, abs_of_pos hσ0]
              have h1 : |(r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)) 1| ≤
                  ‖r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)‖ :=
                Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)) 1
              exact mul_lt_mul_of_pos_left (h1.trans_lt (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2)) hσ0
            have hm_le : max v1_s (-δ_t) = -m_negA := by
              dsimp only [m_negA]
              rcases le_total v1_s (-δ_t) with hle | hle
              · rw [max_eq_right hle, min_eq_right (by linarith only [hle])]
              · rw [max_eq_left hle, min_eq_left (by linarith only [hle])]; ring
            linarith only [hc1, (abs_lt.mp hfib1).2, hσ_negA, hmnegA_pos, hm_le]
          · push Not at h25
            have hsh := congrArg euc4SndCLM (r2b_09c_Fin_eq_A_par_shrink false sgn_y sgn r_near c_Lam φ
              o_y ρ_y τ s (3 / 8) δ_t σ_tiny ε_t1 h25.le)
            dsimp only [r2b_09c_Fin, childA_A_par] at hsh
            rw [sub25ChildAGlue_snd_euc2Prod, sub25ChildAGlue_snd_euc2Prod, sub25ChildAGlue_snd_euc2Prod] at hsh
            rw [hsh]
            change o_y + (if sgn_y then -ρ_y else ρ_y) * _ < 0
            have hσb := childA_sigmaProf_bounds hσ0 hσ1 ‖euc4FstCLM z‖
            exact hApar_negA _ (sub25ChildAGlue_wC_bounds hτ_tight hs_tight hp.hεt1_pos hεt1_le
              (lt_of_lt_of_le hσ0 hσb.1) hσb.2 hzKH.2).1
      · push Not at h29
        rw [hFloc_out z h29]
        have hQb := EB.hQ_bounds z h29.le hzKH.1 hzKH.2
        refine ⟨by dsimp only [F_out]; rw [childA_A_par_fst_norm]; exact hQb.1,
          by dsimp only [F_out, childA_A_par]; rw [sub25ChildAGlue_snd_euc2Prod]; exact hApar_bd _ hQb.2.2.1, ?_⟩
        dsimp only [F_out, childA_A_par]; rw [sub25ChildAGlue_snd_euc2Prod]
        change o_y + (if sgn_y then -ρ_y else ρ_y) * _ < 0
        exact hApar_negA _ hQb.2.2.1
    hF_taper_core_inj := fun u₁ _ u₂ _ hEq => by
      have hz1 : euc2ProdToEuc4 (u₁.1, 0) ∈ {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} :=
        ⟨by rw [sub25ChildAGlue_fst_euc2Prod]; exact mem_closedBall_zero_iff.mp u₁.2,
         by rw [sub25ChildAGlue_snd_euc2Prod, norm_zero]; norm_num⟩
      have hz2 : euc2ProdToEuc4 (u₂.1, 0) ∈ {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} :=
        ⟨by rw [sub25ChildAGlue_fst_euc2Prod]; exact mem_closedBall_zero_iff.mp u₂.2,
         by rw [sub25ChildAGlue_snd_euc2Prod, norm_zero]; norm_num⟩
      dsimp only at hEq
      rw [hFcap_eq _ (hKH_Ueq hz1), hFcap_eq _ (hKH_Ueq hz2)] at hEq
      have hCross : ∀ a b : ClosedD2, ‖(a : Euc 2)‖ ≤ 29 / 32 → 29 / 32 < ‖(b : Euc 2)‖ →
          F_local (euc2ProdToEuc4 (a.1, 0)) = F_local (euc2ProdToEuc4 (b.1, 0)) → False := by
        intro a b ha hb hE
        rw [hFloc_in _ (by rw [sub25ChildAGlue_fst_euc2Prod]; linarith),
          hFloc_out _ (by rw [sub25ChildAGlue_fst_euc2Prod]; exact hb)] at hE
        have hn := congrArg (fun z : Euc4 => ‖euc4FstCLM z‖) hE
        dsimp only [F_in, F_out, r2b_09c_Fin] at hn
        rw [sub25ChildAGlue_fst_euc2Prod, sub25ChildAGlue_fst_euc2Prod,
          norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith only [ha]),
          childA_A_par_fst_norm] at hn
        have hle : childA_rhoRad r_near c_Lam ‖(a : Euc 2)‖ ≤ childA_lam c_Lam (29 / 32) := by
          have h1 := (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m).monotone ha
          rwa [childA_rhoRad_eq_lam (r := 29 / 32) (by norm_num) (by norm_num)] at h1
        have hgt := EB.hQ_core_gt b.1 hb (mem_closedBall_zero_iff.mp b.2)
        linarith only [hn, hle, hgt]
      by_cases h1 : ‖(u₁ : Euc 2)‖ ≤ 29 / 32
      · by_cases h2 : ‖(u₂ : Euc 2)‖ ≤ 29 / 32
        · rw [hFloc_in _ (by rw [sub25ChildAGlue_fst_euc2Prod]; linarith only [h1]),
            hFloc_in _ (by rw [sub25ChildAGlue_fst_euc2Prod]; linarith only [h2])] at hEq
          have hf := congrArg euc4FstCLM hEq
          dsimp only [F_in, r2b_09c_Fin] at hf; simp only [sub25ChildAGlue_fst_euc2Prod] at hf
          exact Subtype.ext (childA_H2D_injOn hrn_34 hrn_lt1 hcLam_pos hcLam_le1m
            (by change ‖(u₁ : Euc 2)‖ ≤ 61 / 64; linarith only [h1])
            (by change ‖(u₂ : Euc 2)‖ ≤ 61 / 64; linarith only [h2]) hf)
        · exact (hCross u₁ u₂ h1 (lt_of_not_ge h2) hEq).elim
      · by_cases h2 : ‖(u₂ : Euc 2)‖ ≤ 29 / 32
        · exact (hCross u₂ u₁ h2 (lt_of_not_ge h1) hEq.symm).elim
        · push Not at h1 h2
          rw [hFloc_out _ (by rw [sub25ChildAGlue_fst_euc2Prod]; exact h1),
            hFloc_out _ (by rw [sub25ChildAGlue_fst_euc2Prod]; exact h2)] at hEq
          have hQeq := childA_A_par_injective sgn_y o_y hρ0.ne' hEq
          exact Subtype.ext (EB.hQ_core_inj
            ⟨h1.le, mem_closedBall_zero_iff.mp u₁.2⟩ ⟨h2.le, mem_closedBall_zero_iff.mp u₂.2⟩ hQeq)
    hF_taper_clear_body := fun q hq19 hq1 => by
      set z := handleToEuc4 q
      have hzKH := hp_KH q
      have hx19 : 19 / 32 < ‖euc4FstCLM z‖ := by
        dsimp only [z, handleToEuc4]; rw [sub25ChildAGlue_fst_euc2Prod]; exact hq19
      have hx1 : ‖euc4FstCLM z‖ < 1 := by
        dsimp only [z, handleToEuc4]; rw [sub25ChildAGlue_fst_euc2Prod]; exact hq1
      change (sep.M_B1 l_y).disc.extMap (F_cap z) ∉ Z_body
      rw [hFcap_eq z (hKH_Ueq hzKH)]
      by_cases h25 : ‖euc4FstCLM z‖ ≤ 25 / 32
      · -- Zone 2 (`19/32 < ‖x‖ ≤ 25/32`): 3-leg `C`-curve corridor cleared by `KC_res ⊆ R.Z_res`!
        rw [hFloc_in z (by linarith only [h25])]
        have hF_u : r_near < ‖euc4FstCLM (F_in z)‖ ∧ ‖euc4FstCLM (F_in z)‖ ≤ r_cor_hi := by
          dsimp only [F_in, r2b_09c_Fin]
          rw [sub25ChildAGlue_fst_euc2Prod, norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith only [h25])]
          refine ⟨(childA_rhoRad_at_19_32 r_near c_Lam).symm.trans_lt
            (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m hx19), ?_⟩
          rw [childA_rhoRad_on_mid hx19.le h25]; nlinarith only [hx19, h25, hcLam_pos, hcLam_gap]
        have hF_v_le1 : ‖euc4SndCLM (F_in z)‖ ≤ 1 := by
          dsimp only [F_in, r2b_09c_Fin]; rw [sub25ChildAGlue_snd_euc2Prod, childA_sigmaProf_eq_tiny h25]
          have htri := norm_add_le (childA_cCurvePath false v0_s v1_s (3 / 8) δ_t ‖euc4FstCLM z‖)
            (σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z))
          have hc_le : ‖childA_cCurvePath false v0_s v1_s (3 / 8) δ_t ‖euc4FstCLM z‖‖ ≤ M_curve := by
            have hsq := childA_cCurvePath_norm_sq_le false (v1_s := v1_s) (by norm_num) hv0_nn hv0_lt_c0.le hδt0 ‖euc4FstCLM z‖
            have hMsq : M_curve ^ 2 = (3 / 8 : ℝ) ^ 2 + max (v1_s ^ 2) (δ_t ^ 2) := Real.sq_sqrt (by positivity)
            nlinarith only [hsq, hMsq, hMcurve_nn, norm_nonneg (childA_cCurvePath false v0_s v1_s (3 / 8) δ_t ‖euc4FstCLM z‖)]
          have hfib_lt : ‖σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)‖ < σ_tiny * ρ_y := by
            rw [norm_smul, Real.norm_of_nonneg hσ0.le]
            exact mul_lt_mul_of_pos_left (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2) hσ0
          linarith only [htri, hc_le, hfib_lt, hσ_cb]
        have hF_v_th : euc4SndCLM (F_in z) ∈ Metric.thickening δ_cor (r2bChildACCurve2D false v0_s v1_s (3 / 8) δ_t) := by
          rw [Metric.mem_thickening_iff]
          refine ⟨childA_cCurvePath false v0_s v1_s (3 / 8) δ_t ‖euc4FstCLM z‖,
            childA_cCurvePath_mem_curve false (v1_s := v1_s) (by norm_num) hv0_lt_c0.le hδt0 _, ?_⟩
          dsimp only [F_in, r2b_09c_Fin]
          rw [sub25ChildAGlue_snd_euc2Prod, childA_sigmaProf_eq_tiny h25, dist_eq_norm, add_sub_cancel_left,
            norm_smul, Real.norm_of_nonneg hσ0.le]
          exact (mul_lt_mul_of_pos_left (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2) hσ0).trans_le hσ_cor
        let p_img : StandardHandle :=
          (⟨euc4FstCLM (F_in z), mem_closedBall_zero_iff.mpr (hF_u.2.trans T.hrcor_lt1.le)⟩,
           ⟨euc4SndCLM (F_in z), mem_closedBall_zero_iff.mpr hF_v_le1⟩)
        have hpimg_eq : (sep.M_B1 l_y).disc.extMap (F_in z) = (sep.M_B1 l_y).disc.framing p_img := by
          rw [← (sep.M_B1 l_y).disc.extMap_eq p_img]
          exact congrArg (sep.M_B1 l_y).disc.extMap (sub25ChildAGlue_euc2Prod_fst_snd (F_in z)).symm
        rw [hpimg_eq]
        exact Set.disjoint_left.mp hCor_disj ⟨p_img, ⟨hF_u.1, hF_u.2, hF_v_th⟩, rfl⟩
      · push Not at h25
        by_cases h29 : ‖euc4FstCLM z‖ ≤ 29 / 32
        · -- Zone 3 (`25/32 < ‖x‖ ≤ 29/32`): lands in `T.KSlab (1 - T.c_Lam / 64) ⊆ R.Z_res`!
          rw [hFloc_in z (by linarith only [h29])]
          dsimp only [F_in]
          rw [r2b_09c_Fin_eq_A_par_shrink false sgn_y sgn r_near c_Lam φ o_y ρ_y τ s (3 / 8) δ_t σ_tiny ε_t1 h25.le]
          set q_C : Euc4 := euc2ProdToEuc4
            (swarmPuncDiskDiffeo2D.toEquiv.symm (childA_H2D r_near c_Lam φ (euc4FstCLM z)),
             WithLp.toLp 2 ![8 * τ, 8 * s] +
               childA_sigmaProf σ_tiny 1 ‖euc4FstCLM z‖ • r2b_09b_wInOff ε_t1 sgn (euc4SndCLM z))
          have hqC_fst : ‖euc4FstCLM q_C‖ = childA_rhoRad r_near c_Lam ‖euc4FstCLM z‖ := by
            dsimp only [q_C]; rw [sub25ChildAGlue_fst_euc2Prod]
            have h1 : ‖swarmPuncDiskDiffeo2D.toEquiv (swarmPuncDiskDiffeo2D.toEquiv.symm
                (childA_H2D r_near c_Lam φ (euc4FstCLM z)))‖ = ‖childA_H2D r_near c_Lam φ (euc4FstCLM z)‖ := by
              rw [swarmPuncDiskDiffeo2D.toEquiv.apply_symm_apply]
            rw [norm_swarmPuncDiskDiffeo2D] at h1
            rw [h1, norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith only [h29])]
          have hqC_gt : r_near < ‖euc4FstCLM q_C‖ := by
            rw [hqC_fst]; exact (childA_rhoRad_at_19_32 r_near c_Lam).symm.trans_lt
              (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m hx19)
          have hqC_le : ‖euc4FstCLM q_C‖ ≤ 1 - T.c_Lam / 64 := by
            rw [hqC_fst, ← hcLam_eq]
            have h1 := (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m).monotone h29
            rw [childA_rhoRad_eq_lam (r := 29 / 32) (by norm_num) (by norm_num),
              childA_lam_linear (c_Lam := c_Lam) (r := 29 / 32) (by norm_num)] at h1
            linarith only [h1, hcLam_pos]
          have hσb := childA_sigmaProf_bounds hσ0 hσ1 ‖euc4FstCLM z‖
          have hwC := sub25ChildAGlue_wC_bounds (sgn := sgn) hτ_tight hs_tight hp.hεt1_pos hεt1_le
            (lt_of_lt_of_le hσ0 hσb.1) hσb.2 hzKH.2
          have hqC_snd : euc4SndCLM q_C = WithLp.toLp 2 ![8 * τ, 8 * s] +
              childA_sigmaProf σ_tiny 1 ‖euc4FstCLM z‖ • r2b_09b_wInOff ε_t1 sgn (euc4SndCLM z) := by
            dsimp only [q_C]; exact sub25ChildAGlue_snd_euc2Prod _ _
          rw [hCol_eq q_C (T.hrn_ge.trans hqC_gt.le)
            (by linarith [hqC_le, T.hcLam0]) (by rw [hqC_snd]; linarith only [hwC.1])]
          have hqC_0 : 4 * sub25ChildAGlue_tauMin Sel y ≤ (euc4SndCLM q_C) 0 := by
            rw [hqC_snd]
            have h8ε : 8 * ε_t1 < sub25ChildAGlue_tauMin Sel y / 4 := by
              have h1 := R.hEps_tau p; linarith only [hp.hεt1_le, h1]
            linarith [(abs_le.mp hwC.2).1, hτ_gt, h8ε, (sub25ChildAGlue_tauMin_bounds Sel y).1]
          have hInRes : (G.C y_opp).disc.extMap q_C ∈ R.Z_res :=
            R.hKSlabIn_sub_Zres y hyA ⟨q_C, ⟨hqC_gt.le, hqC_le, by rw [hqC_snd]; exact hwC.1.le, hqC_0⟩, rfl⟩
          exact Set.disjoint_left.mp hZres_disj_body hInRes
        · -- Zone 4 (`29/32 < ‖x‖ < 1`): split on Zone 4a (`≤ 59/64`, in `Z_res`) vs Zone 4b (`≥ 59/64`, in `Z_obs` + shell-clear)!
          push Not at h29
          rw [hFloc_out z h29]
          dsimp only [F_out]
          have hQb := EB.hQ_bounds z h29.le hzKH.1 hzKH.2
          rw [hCol_eq (Q z) (T.hrn_ge.trans hQb.1.le) hQb.2.1.le (by linarith only [hQb.2.2.1])]
          have hτ_slab : |(euc4SndCLM (Q z)) 0 - 8 * τ| < sub25ChildAGlue_tauMin Sel y :=
            sub25ChildAGlue_entry_tauSlab_bound hp.hεt1_pos (by have h1 := R.hEps_tau p; linarith only [hp.hεt1_le, h1])
              (sub25ChildAGlue_tauMin_bounds Sel y).1 hQb.2.2.2.1
          by_cases h59 : 59 / 64 ≤ ‖euc4FstCLM z‖
          · -- Zone 4b (`59/64 ≤ ‖x‖ < 1`): in `R.Z_obs` AND clears EVERY wide outer shell `p'`!
            have hInObs : (G.C y_opp).disc.extMap (Q z) ∈ R.Z_obs :=
              R.hEntry_sub_Zobs p z h29.le hzKH.1 hzKH.2
            have hNotShell : ∀ p' : S2BPuncIdx Sel, (G.C y_opp).disc.extMap (Q z) ∉ R.GN.outerShell p' := by
              intro p' hOut
              have hInWide := R.GN.hOuter_sub_shell p' hOut
              have hProx := T.hTheta_prox (Q z) hQb.1 hQb.2.1.le (by linarith only [hQb.2.2.1])
              exact sub25ChildAGlue_verticalSlab_clear_shell R.hSlab hCaseA R.hEps_tau R.hWideV
                p sgn T.tr_opp (Q z) hProx.1 hProx.2.1.le hProx.2.2 hQb.2.2.1 hτ_slab
                ((hQb.2.2.2.2 hx1).1 h59).2 p' (R.GN.glued p').sgnV1 (fun heq => by subst heq; rfl) hInWide
            exact sub25ChildAGlue_wideBody_clear_Zobs_of_not_shell B R.hZobs_sub_WZ hBase_obs hInObs hNotShell
          · -- Zone 4a (`29/32 < ‖x‖ < 59/64`): lands in `T.KSlab (1 - T.c_Lam / 64) ⊆ R.Z_res`!
            have hQle : ‖euc4FstCLM (Q z)‖ ≤ 1 - T.c_Lam / 64 := by
              rw [← hcLam_eq]; exact (hQb.2.2.2.2 hx1).2 (le_of_not_ge h59)
            have hQ0 : 4 * sub25ChildAGlue_tauMin Sel y ≤ (euc4SndCLM (Q z)) 0 := by
              linarith [(abs_lt.mp hτ_slab).1, hτ_gt, (sub25ChildAGlue_tauMin_bounds Sel y).1]
            have hInRes : (G.C y_opp).disc.extMap (Q z) ∈ R.Z_res :=
              R.hKSlabIn_sub_Zres y hyA ⟨Q z, ⟨hQb.1.le, hQle, hQb.2.2.1.le, hQ0⟩, rfl⟩
            exact Set.disjoint_left.mp hZres_disj_body hInRes
  }⟩

#print axioms Poincare4DModern.Core.sub25ChildAGlue_exists_caseA_modelTaper

end Poincare4DModern.Core
