import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_03B_WideBodyReserve4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellGluedLongitude4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Sub2.5 Concrete Case-A `ChildA` Gluing — Module 04A1: Model-Taper Data & Coordinate Bounds
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_04A1_ModelTaperSetup4D`)

Defines the free-radius Case-A model-taper interface `Sub25ChildAGlueCaseAModelTaperData` and
elementary coordinate/slab bounds (`sub25ChildAGlue_wC_bounds`, `sub25ChildAGlue_caseA_Apar_bounds`,
`sub25ChildAGlue_entry_tauSlab_bound`) consumed by `Sub25ChildAGlue_04A_GlobalTaperBuilder4D`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

lemma sub25ChildAGlue_fst_euc2Prod (a b : Euc 2) :
    euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).1 = a
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

lemma sub25ChildAGlue_snd_euc2Prod (a b : Euc 2) :
    euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).2 = b
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

lemma sub25ChildAGlue_euc2Prod_fst_snd (u : Euc4) :
    euc2ProdToEuc4 (euc4FstCLM u, euc4SndCLM u) = u :=
  euc2ProdToEuc4_euc4ToEuc2Prod u

/-- Free-radius Case-A 4D model-taper data for a single puncture `(x, j)` on a wide body `B`. -/
structure Sub25ChildAGlueCaseAModelTaperData
    {η η_cap η_pre2 η_sep η_tor η_branch η_arm η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    {W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B}
    {GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W}
    (B : CdxUltra25WideBodyDataGen η_body GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    (r_near δ_t δ_w : ℝ) where
  F_cap : Euc4 → Euc4
  θ_rot : ℝ
  ρ_rad : ℝ → ℝ
  hF_cd : ContDiff ℝ ∞ F_cap
  hF_bij : ∀ p : StandardHandle, Function.Bijective (fderiv ℝ F_cap (handleToEuc4 p))
  hF_maps : ∀ p : StandardHandle,
    ‖euc4FstCLM (F_cap (handleToEuc4 p))‖ ≤ 1 ∧ ‖euc4SndCLM (F_cap (handleToEuc4 p))‖ ≤ 1
  hF_open : ∀ p : StandardHandle, (p.1 : Euc 2) ∈ OpenD2 →
    ‖euc4FstCLM (F_cap (handleToEuc4 p))‖ < 1
  hF_bdy : ∀ q : attachingRegion,
    (sep.M_B1 (r2bChildATargetLabel sep (Sel.partner x ((B.branch x).puncEquiv j)).1)).disc.extMap
      (F_cap (handleToEuc4 q.1)) = ((B.branch x).bA j).map q
  hρ_id : ∀ t : ℝ, 0 ≤ t → t ≤ 9 / 16 → ρ_rad t = t
  hρ_strictMono : StrictMonoOn ρ_rad (Set.Icc (0 : ℝ) (19 / 32))
  hρ_end : ρ_rad (19 / 32) = r_near
  hF_inner_core : ∀ u : Euc 2, ‖u‖ ≤ 19 / 32 →
    F_cap (euc2ProdToEuc4 (u, 0)) =
      euc2ProdToEuc4
        (if u = 0 then (0 : Euc 2) else (ρ_rad ‖u‖ / ‖u‖) • rotAngle2D θ_rot u,
         r2bChildACentralVec false δ_t)
  hF_inner_fiber : ∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ ≤ 19 / 32 →
    ‖euc4SndCLM (F_cap (handleToEuc4 p)) - r2bChildACentralVec false δ_t‖ ≤ δ_w
  hF_taper_bounds : ∀ p : StandardHandle, 19 / 32 < ‖(p.1 : Euc 2)‖ →
    r_near < ‖euc4FstCLM (F_cap (handleToEuc4 p))‖ ∧
    ‖euc4SndCLM (F_cap (handleToEuc4 p))‖ ≤ 3 / 4 ∧
    (euc4SndCLM (F_cap (handleToEuc4 p))) 1 < 0
  hF_taper_core_inj :
    Set.InjOn (fun u : ClosedD2 => F_cap (euc2ProdToEuc4 (u.1, 0)))
      {u : ClosedD2 | 19 / 32 < ‖(u : Euc 2)‖}
  hF_taper_clear_body : ∀ p : StandardHandle,
    19 / 32 < ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
    (sep.M_B1 (r2bChildATargetLabel sep (Sel.partner x ((B.branch x).puncEquiv j)).1)).disc.extMap
      (F_cap (handleToEuc4 p)) ∉
        ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (B.branch z).bodyEnv

/-- Bound on shrunk `C_opp` normal coordinate `w_C` over the fiber-expansion annulus `[25/32, 29/32]`. -/
lemma sub25ChildAGlue_wC_bounds
    {τ s ε_t1 σ : ℝ} {sgn : Bool} {y' : Euc 2}
    (hτ : |τ| ≤ 1 / 32) (hs : |s| ≤ 1 / 64) (hε1_pos : 0 < ε_t1) (hε1_le : ε_t1 ≤ 1 / 1024)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hy' : ‖y'‖ ≤ 1) :
    let w_C := WithLp.toLp 2 ![8 * τ, 8 * s] + σ • r2b_09b_wInOff ε_t1 sgn y'
    ‖w_C‖ < 15 / 16 ∧ |w_C 0 - 8 * τ| ≤ 8 * ε_t1 := by
  intro w_C
  have hy0 : |y' 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y' 0).trans hy'
  have hy1 : |y' 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y' 1).trans hy'
  have hsin1 : |Real.sin ((1 / 8 : ℝ) * y' 1)| ≤ 1 := Real.abs_sin_le_one _
  have hwOff0 : |(r2b_09b_wInOff ε_t1 sgn y') 0| ≤ 8 * ε_t1 := by
    change |childA_wIn 0 0 ε_t1 sgn y' 0| ≤ 8 * ε_t1
    rw [childA_wIn_apply0, zero_add, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_mul, abs_of_pos hε1_pos]
    have h1 : |if !sgn then Real.sin ((1 / 8 : ℝ) * y' 1) else -Real.sin ((1 / 8 : ℝ) * y' 1)| ≤ 1 := by
      split_ifs <;> simpa [abs_neg] using hsin1
    nlinarith only [h1, hε1_pos]
  have hwOff1 : |(r2b_09b_wInOff ε_t1 sgn y') 1| ≤ 5 / 8 := by
    change |childA_wIn 0 0 ε_t1 sgn y' 1| ≤ 5 / 8
    rw [childA_wIn_apply1, zero_add, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    set t : ℝ := (1 / 8 : ℝ) * y' 0
    have ht_abs : |t| ≤ 1 / 8 := by
      dsimp only [t]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith only [hy0]
    have hpos_bound : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 8 → |u - (1 / 2 : ℝ) * Real.sin u| ≤ 5 / 64 := by
      intro u hu0 hu1
      rcases eq_or_lt_of_le hu0 with rfl | hup
      · simp; norm_num
      · have hs_le : Real.sin u ≤ u := Real.sin_le hu0
        have hs_gt : u - u ^ 3 / 6 < Real.sin u := Real.sin_gt_sub_cube hup
        rw [abs_of_nonneg (by linarith only [hs_le, hu0])]
        nlinarith only [hu0, hu1, hs_gt, sq_nonneg u]
    have hbound : |t - (1 / 2 : ℝ) * Real.sin t| ≤ 5 / 64 := by
      rcases le_total 0 t with ht0 | ht0
      · exact hpos_bound t ht0 (by rwa [abs_of_nonneg ht0] at ht_abs)
      · have heq : t - (1 / 2 : ℝ) * Real.sin t = -((-t) - (1 / 2 : ℝ) * Real.sin (-t)) := by
          rw [Real.sin_neg]; ring
        rw [heq, abs_neg]
        exact hpos_bound (-t) (by linarith only [ht0]) (by rwa [abs_of_nonpos ht0] at ht_abs)
    linarith only [hbound]
  have hwC0_sub : |w_C 0 - 8 * τ| ≤ 8 * ε_t1 := by
    have heq : w_C 0 - 8 * τ = σ * (r2b_09b_wInOff ε_t1 sgn y') 0 := by
      dsimp only [w_C]; simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul]; ring
    rw [heq, abs_mul, abs_of_pos hσ0]
    nlinarith only [hσ0, hσ1, hwOff0, abs_nonneg ((r2b_09b_wInOff ε_t1 sgn y') 0)]
  have hwC0_abs : |w_C 0| ≤ 33 / 128 := by
    have h1 : |w_C 0| ≤ |8 * τ| + |w_C 0 - 8 * τ| := by
      have := abs_add_le (8 * τ) (w_C 0 - 8 * τ); rwa [add_sub_cancel] at this
    have h2 : |8 * τ| ≤ 1 / 4 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hτ]
    linarith only [h1, h2, hwC0_sub, hε1_le]
  have hwC1_abs : |w_C 1| ≤ 3 / 4 := by
    have heq : w_C 1 = 8 * s + σ * (r2b_09b_wInOff ε_t1 sgn y') 1 := by
      dsimp only [w_C]; simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
    rw [heq]
    have h1 := abs_add_le (8 * s) (σ * (r2b_09b_wInOff ε_t1 sgn y') 1)
    have h2 : |8 * s| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hs]
    have hσm : |σ * (r2b_09b_wInOff ε_t1 sgn y') 1| = σ * |(r2b_09b_wInOff ε_t1 sgn y') 1| := by
      rw [abs_mul, abs_of_pos hσ0]
    rw [hσm] at h1
    nlinarith only [h1, h2, hσ0, hσ1, hwOff1, abs_nonneg ((r2b_09b_wInOff ε_t1 sgn y') 1)]
  have hsq : ‖w_C‖ ^ 2 < (15 / 16 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
    nlinarith only [hwC0_abs, hwC1_abs, abs_nonneg (w_C 0), abs_nonneg (w_C 1)]
  exact ⟨by nlinarith only [hsq, norm_nonneg w_C], hwC0_sub⟩

/-- Elementary Case-A `A_par` normal-coordinate bounds from `α_y ≤ 1/200` and `0 < ρ_y ≤ α_y / 8`. -/
lemma sub25ChildAGlue_caseA_Apar_bounds
    {α_y ρ_y τ s : ℝ} (sgn_y : Bool)
    (hαy0 : 0 < α_y) (hαy200 : α_y ≤ 1 / 200) (hρ0 : 0 < ρ_y) (hρy8 : ρ_y ≤ α_y / 8)
    (hτ_tight : |τ| ≤ 1 / 32) (hs_tight : |s| ≤ 1 / 64) :
    let o_y : ℝ := -(8 * α_y)
    let v1_s : ℝ := o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s)
    (∀ w : Euc 2, ‖w‖ < 15 / 16 →
      ‖(WithLp.toLp 2 ![ρ_y * w 0, o_y + (if sgn_y then -ρ_y else ρ_y) * w 1] : Euc 2)‖ ≤ 3 / 4) ∧
    (∀ w : Euc 2, ‖w‖ < 15 / 16 → o_y + (if sgn_y then -ρ_y else ρ_y) * w 1 < 0) ∧
    |v1_s| ≤ 8 * α_y + ρ_y / 8 ∧ v1_s < 0 ∧ ρ_y * (8 * τ) < 3 / 8 := by
  intro o_y v1_s
  have hoy : |o_y| = 8 * α_y := by dsimp only [o_y]; rw [abs_neg, abs_of_pos (by positivity)]
  have hsgn : |if sgn_y then -ρ_y else ρ_y| = ρ_y := by cases sgn_y <;> simp [abs_of_pos hρ0]
  have hBd : ∀ w : Euc 2, ‖w‖ < 15 / 16 →
      ‖(WithLp.toLp 2 ![ρ_y * w 0, o_y + (if sgn_y then -ρ_y else ρ_y) * w 1] : Euc 2)‖ ≤ 3 / 4 := by
    intro w hw
    have hw0 : |w 0| ≤ 15 / 16 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw.le
    have hw1 : |w 1| ≤ 15 / 16 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw.le
    have ha0 : |ρ_y * w 0| ≤ 1 / 16 := by rw [abs_mul, abs_of_pos hρ0]; nlinarith [hρy8, hαy200, hw0]
    have ha1 : |o_y + (if sgn_y then -ρ_y else ρ_y) * w 1| ≤ 1 / 16 := by
      have h1 := abs_add_le o_y ((if sgn_y then -ρ_y else ρ_y) * w 1)
      rw [hoy, abs_mul, hsgn] at h1; nlinarith [h1, hρy8, hαy200, hw1, hρ0]
    have hsq : ‖(WithLp.toLp 2 ![ρ_y * w 0, o_y + (if sgn_y then -ρ_y else ρ_y) * w 1] : Euc 2)‖ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
      nlinarith [ha0, ha1, abs_nonneg (ρ_y * w 0), abs_nonneg (o_y + (if sgn_y then -ρ_y else ρ_y) * w 1)]
    nlinarith [hsq, norm_nonneg (WithLp.toLp 2 ![ρ_y * w 0, o_y + (if sgn_y then -ρ_y else ρ_y) * w 1] : Euc 2)]
  have hNeg : ∀ w : Euc 2, ‖w‖ < 15 / 16 → o_y + (if sgn_y then -ρ_y else ρ_y) * w 1 < 0 := by
    intro w hw
    have hw1 : |w 1| ≤ 15 / 16 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw.le
    have hprod : |(if sgn_y then -ρ_y else ρ_y) * w 1| ≤ ρ_y := by rw [abs_mul, hsgn]; nlinarith [hw1, hρ0]
    linarith [(abs_le.mp hprod).2, hρy8, hαy0]
  have hv1_abs : |v1_s| ≤ 8 * α_y + ρ_y / 8 := by
    have h1 := abs_add_le o_y ((if sgn_y then -ρ_y else ρ_y) * (8 * s))
    rw [hoy, abs_mul, hsgn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h1
    nlinarith only [h1, hs_tight, hρ0]
  have hv1_neg : v1_s < 0 := by
    have hwn : ‖(WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)‖ < 15 / 16 := by
      have hsq : ‖(WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)‖ ^ 2 < (15 / 16 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
        have h0 : |8 * τ| ≤ 1 / 4 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hτ_tight]
        have h1 : |8 * s| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hs_tight]
        nlinarith only [h0, h1, abs_nonneg (8 * τ), abs_nonneg (8 * s)]
      nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)]
    simpa [v1_s] using hNeg _ hwn
  refine ⟨hBd, hNeg, hv1_abs, hv1_neg, ?_⟩
  have hτ1 : τ ≤ 1 / 32 := (le_abs_self τ).trans hτ_tight
  nlinarith [hρ0, hρy8, hαy200, hτ1]

/-- Vertical `τ`-slab bound `|(snd (Q z)) 0 - 8 * τ| < τ_min` on Zone 4 (`29/32 < ‖fst z‖ ≤ 1`). -/
lemma sub25ChildAGlue_entry_tauSlab_bound
    {τ φ s ε_t1 c_Lam τ_min : ℝ} {sgn : Bool} {qz z : Euc4}
    (hε1_pos : 0 < ε_t1) (h8ε : 8 * ε_t1 < τ_min / 4) (hτmin0 : 0 < τ_min)
    (hProx : ‖qz - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z‖ < τ_min / 4) :
    |(euc4SndCLM qz) 0 - 8 * τ| < τ_min := by
  have hdiff1 : |(euc4SndCLM qz) 0 - (childA_wIn τ s ε_t1 sgn (euc4SndCLM z)) 0| < τ_min / 4 := by
    have h3 : ‖euc4SndCLM (qz - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z)‖ ≤
        ‖qz - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z‖ := by
      have hsq : ‖qz - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z‖ ^ 2 =
          ‖euc4FstCLM (qz - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z)‖ ^ 2 +
          ‖euc4SndCLM (qz - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          euc4ToEuc2Prod, mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        ring
      nlinarith only [hsq, norm_nonneg (qz - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z),
        norm_nonneg (euc4SndCLM (qz - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z)),
        sq_nonneg ‖euc4FstCLM (qz - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z)‖]
    rw [map_sub, show euc4SndCLM (r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z) =
      childA_wIn τ s ε_t1 sgn (euc4SndCLM z) from sub25ChildAGlue_snd_euc2Prod _ _] at h3
    have h0 : |(euc4SndCLM qz - childA_wIn τ s ε_t1 sgn (euc4SndCLM z)) 0| ≤
        ‖euc4SndCLM qz - childA_wIn τ s ε_t1 sgn (euc4SndCLM z)‖ :=
      Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
    exact (h0.trans h3).trans_lt hProx
  have hdiff2 : |(childA_wIn τ s ε_t1 sgn (euc4SndCLM z)) 0 - 8 * τ| ≤ 8 * ε_t1 := by
    rw [childA_wIn_apply0]
    have heq : 8 * (τ + ε_t1 * (if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
        else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1))) - 8 * τ =
        8 * ε_t1 * (if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
          else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)) := by ring
    rw [heq, abs_mul, abs_of_pos (by linarith : 0 < 8 * ε_t1)]
    have h1 : |if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
        else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)| ≤ 1 := by
      split_ifs <;> simpa [abs_neg] using Real.abs_sin_le_one _
    nlinarith only [h1, hε1_pos]
  have htri := abs_add_le
    ((euc4SndCLM qz) 0 - (childA_wIn τ s ε_t1 sgn (euc4SndCLM z)) 0)
    ((childA_wIn τ s ε_t1 sgn (euc4SndCLM z)) 0 - 8 * τ)
  rw [sub_add_sub_cancel] at htri
  linarith only [htri, hdiff1, hdiff2, h8ε, hτmin0]

#print axioms Poincare4DModern.Core.sub25ChildAGlue_wC_bounds
#print axioms Poincare4DModern.Core.sub25ChildAGlue_caseA_Apar_bounds
#print axioms Poincare4DModern.Core.sub25ChildAGlue_entry_tauSlab_bound

end Poincare4DModern.Core
