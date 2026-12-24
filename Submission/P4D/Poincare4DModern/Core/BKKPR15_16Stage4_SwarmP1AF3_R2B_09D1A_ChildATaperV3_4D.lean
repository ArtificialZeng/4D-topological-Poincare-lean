import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09C_CloseChildAConcrete4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildA` — Module R2B_09D1A: Inhabitable Shell Spec V3 & Model-Taper Closure (`k = 0`)
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_09D1A_ChildATaperV3_4D`)

Defines the clean, 100%-inhabitable concrete Stage-2 shell certificate `R2BSub25ChildAShellSpecV3 Body`
and proves unconditional model-taper existence `r2b_09d1a_childA_modelTaper_of_specV3` (`k = 0`),
dropping ONLY the two over-strong unused fields of V1/V2 (`R2B_09A` / `R2B_09C`):
1. Drops `toV1.hEntry_and_corridor_clear_body.2.1` (unused in `R2B_08C` and `R2B_09C`; fails on any
   actual body at `snd q = 0` because `(G.C y_opp).disc.core (fst q) ∈ Z_body`).
2. Replaces unbounded `‖fst q‖ < 1` in `hVerticalSlab_clear_body` (which fails as `‖fst q‖ → 1⁻`
   against `(B.branch y_opp).C'` since `thinNormalScale ρ' r₀ r → 1` as `r → 1⁻`) with the EXACT
   two compact clearance obligations genuinely evaluated by Zones 3–4:
   - `hCompactSlab_clear_body`: compact vertical `τ`-slab over `r_near < ‖fst q‖ ≤ 1 - c_Lam / 64`,
   - `hEntryImg_clear_body`: actual entry image `(G.C y_opp).disc.extMap (Q z)` over
     `59 / 64 ≤ ‖fst z‖ < 1, ‖snd z‖ ≤ 1` (where `‖fst (Q z)‖` is strictly bounded below `1`!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SpecV3AndModelTaper

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma r2b_09d1a_fst_euc2Prod (a b : Euc 2) :
    euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).1 = a
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma r2b_09d1a_snd_euc2Prod (a b : Euc 2) :
    euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).2 = b
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma r2b_09d1a_euc2Prod_fst_snd (u : Euc4) :
    euc2ProdToEuc4 (euc4FstCLM u, euc4SndCLM u) = u :=
  euc2ProdToEuc4_euc4ToEuc2Prod u

/-- **Inhabitable Concrete Stage-2 Shell Body Certificate V3 (`R2BSub25ChildAShellSpecV3`)**:
Contains ONLY the exact geometric fields genuinely needed by the `ChildA` taper and `SmoothCap4D`
construction, with compact radial bounds (`‖fst q‖ ≤ 1 - c_Lam / 64` for the vertical `τ`-slab
and actual `Q z` for `59/64 ≤ ‖fst z‖ < 1`), unconditionally inhabited on actual Case-A selected
wide bodies in `R2B_09D3`. -/
structure R2BSub25ChildAShellSpecV3
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G) where
  hBody_union_cl : IsClosed (⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv)
  V_inj : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set Euc4
  hVinj_open : ∀ t, IsOpen (V_inj t)
  hMod_Vinj : ∀ t, modelPuncturedTorus4D ⊆ V_inj t
  hVinj_dom : ∀ t, V_inj t ⊆ (S1.t t.1).torusOpenDom t.2.1
  hVinj_inj : ∀ t, Set.InjOn ((S1.t t.1).torusMap t.2.1) (V_inj t)
  tr_opp : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
    S2BCollarTransition
      ((S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1)
      (V_inj (s2bParBranchTorusIdx y))
      (G.C (s2bOppBranch y))
      (!y.2.1.isRight)
  τ_star : ∀ x, Fin (Body.branch x).genus → ℝ
  φ_star : ∀ x, Fin (Body.branch x).genus → ℝ
  s_star : ∀ x, Fin (Body.branch x).genus → ℝ
  ε_s : ∀ x, Fin (Body.branch x).genus → ℝ
  ε_t0 : ∀ x, Fin (Body.branch x).genus → ℝ
  ε_t1 : ∀ x, Fin (Body.branch x).genus → ℝ
  sgn : ∀ x, Fin (Body.branch x).genus → Bool
  hp_params : ∀ x j, S2BShellParams (τ_star x j) (φ_star x j) (s_star x j) (ε_s x j) (ε_t0 x j) (ε_t1 x j)
  hτ_pos : ∀ x j, 0 < τ_star x j
  hτ_tight : ∀ x j, |τ_star x j| ≤ 1 / 32
  hφ_tight : ∀ x j, |φ_star x j| ≤ 1 / 64
  hs_tight : ∀ x j, |s_star x j| ≤ 1 / 64
  hbA_shell : ∀ x j (q : attachingRegion),
    let y := (Body.branch x).target j
    let t := s2bParBranchTorusIdx y
    ((Body.branch x).bA j).map q =
      (S1.t t.1).torusMap t.2.1
        (s2bShellPinched y.2.1.isRight (τ_star x j) (φ_star x j) (s_star x j)
          (ε_s x j) (ε_t0 x j) (ε_t1 x j) (sgn x j) (torusBasisAMap q))
  r_near : ∀ x, Fin (Body.branch x).genus → ℝ
  r_cor_hi : ∀ x, Fin (Body.branch x).genus → ℝ
  c_bound : ∀ x, Fin (Body.branch x).genus → ℝ
  c₀ : ∀ x, Fin (Body.branch x).genus → ℝ
  δ_t_max : ∀ x, Fin (Body.branch x).genus → ℝ
  δ_τ : ∀ x, Fin (Body.branch x).genus → ℝ
  hr_near_bounds : ∀ x j,
    let y := (Body.branch x).target j
    max (G.r_col (s2bOppBranch y)) (3 / 4 : ℝ) ≤ r_near x j ∧ r_near x j < 1
  hr_cor_hi : ∀ x j, r_near x j < r_cor_hi x j ∧ r_cor_hi x j < 1
  hc_bounds : ∀ x j,
    let y := (Body.branch x).target j
    let l_y := r2bChildATargetLabel sep y
    0 < c₀ x j ∧ c₀ x j < c_bound x j ∧
    c_bound x j ≤ (if y.2.1.isRight then outCaps.toF3S2.deltaInjA l_y else 3 / 4) ∧
    0 < δ_t_max x j ∧ δ_t_max x j ≤ 1 / 4
  hδτ_gt : ∀ x j, 8 * ε_t1 x j < δ_τ x j
  hv0_lt_c0 : ∀ x j,
    let y := (Body.branch x).target j
    let t_y := s2bParBranchTorusIdx y
    S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2 * (8 * τ_star x j) < c₀ x j
  hNear_clear_inner : ∀ x j,
    let y := (Body.branch x).target j
    let l_y := r2bChildATargetLabel sep y
    let M_opp := r2bChildAMOppCap sep l_y y.2.1.isRight
    (∀ m : Qv.Q.S.κ,
      Disjoint
        (M_opp.disc.framing '' {p : StandardHandle | r_near x j ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ c_bound x j})
        ((sep.M_B1 m).disc.core '' {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2})) ∧
    ∃ δ_in : ℝ, 0 < δ_in ∧
      Disjoint
        (M_opp.disc.framing '' {p : StandardHandle | r_near x j ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ c_bound x j})
        (M_opp.disc.framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(q.2 : Euc 2)‖ ≤ δ_in})
  entryBundle : ∀ x j,
    let y := (Body.branch x).target j
    R2BChildAEntryBundle (tr_opp y)
      (τ_star x j) (φ_star x j) (s_star x j)
      (ε_s x j) (ε_t0 x j) (ε_t1 x j) (sgn x j)
      (r_near x j) (r_cor_hi x j) ((δ_τ x j - 8 * ε_t1 x j) / 2)
  hParRoom : ∀ x j,
    let y := (Body.branch x).target j
    let t_y := s2bParBranchTorusIdx y
    let isB := y.2.1.isRight
    let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
    let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
    let sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
    let o_y : ℝ := if isB then 8 * α_y else -(8 * α_y)
    let v1_s : ℝ := o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s_star x j)
    (∀ w : Euc 2, ‖w‖ < 15 / 16 →
      ‖(WithLp.toLp 2 ![ρ_y * w 0, o_y + (if sgn_y then -ρ_y else ρ_y) * w 1] : Euc 2)‖ ≤ c_bound x j) ∧
    (isB = false → ∀ w : Euc 2, ‖w‖ < 15 / 16 →
      o_y + (if sgn_y then -ρ_y else ρ_y) * w 1 < 0) ∧
    (c₀ x j ^ 2 + max (v1_s ^ 2) (δ_t_max x j ^ 2) < c_bound x j ^ 2)
  hCorridor_uniform : ∀ x j (δ_t : ℝ), 0 < δ_t → δ_t < δ_t_max x j →
    let y := (Body.branch x).target j
    let t_y := s2bParBranchTorusIdx y
    let l_y := r2bChildATargetLabel sep y
    let isB := y.2.1.isRight
    let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
    let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
    let sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
    let o_y : ℝ := if isB then 8 * α_y else -(8 * α_y)
    let v0_s : ℝ := ρ_y * (8 * τ_star x j)
    let v1_s : ℝ := o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s_star x j)
    let M_opp := r2bChildAMOppCap sep l_y isB
    let Z_body : Set M := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv
    ∃ δ_cor : ℝ, 0 < δ_cor ∧
      Disjoint
        (M_opp.disc.framing '' {p : StandardHandle |
          r_near x j < ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_cor_hi x j ∧
          (p.2 : Euc 2) ∈ Metric.thickening δ_cor (r2bChildACCurve2D isB v0_s v1_s (c₀ x j) δ_t)})
        Z_body
  /-- Compact vertical `τ`-slab clearance over `r_near < ‖fst q‖ ≤ 1 - c_Lam / 64`. -/
  hCompactSlab_clear_body : ∀ x j (q : Euc4),
    let y := (Body.branch x).target j
    let y_opp := s2bOppBranch y
    let Z_body : Set M := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv
    r_near x j < ‖euc4FstCLM q‖ →
    ‖euc4FstCLM q‖ ≤ 1 - (entryBundle x j).c_Lam / 64 →
    ‖euc4SndCLM q‖ < 15 / 16 →
    |(euc4SndCLM q) 0 - 8 * τ_star x j| < δ_τ x j →
    (G.C y_opp).disc.extMap q ∉ Z_body
  /-- Actual straightened entry-image clearance over `59 / 64 ≤ ‖fst z‖ < 1, ‖snd z‖ ≤ 1`. -/
  hEntryImg_clear_body : ∀ x j (z : Euc4),
    let y := (Body.branch x).target j
    let y_opp := s2bOppBranch y
    let Z_body : Set M := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv
    59 / 64 ≤ ‖euc4FstCLM z‖ →
    ‖euc4FstCLM z‖ < 1 →
    ‖euc4SndCLM z‖ ≤ 1 →
    (G.C y_opp).disc.extMap
      (r2b_09b_straightEntryMap (tr_opp y) (τ_star x j) (φ_star x j) (s_star x j)
        (ε_s x j) (ε_t0 x j) (ε_t1 x j) (sgn x j) (entryBundle x j).c_Lam z) ∉ Z_body

/-- Model-taper output for `R2BSub25ChildAShellSpecV3`. -/
structure R2BChildAModelTaperDataV3
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Body : Extra05ESub25BodyData G}
    (Spec : R2BSub25ChildAShellSpecV3 Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (δ_t δ_w : ℝ) where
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
    let y := (Body.branch x).target j
    let l_y := r2bChildATargetLabel sep y
    (r2bChildAMOppCap sep l_y y.2.1.isRight).disc.extMap (F_cap (handleToEuc4 q.1)) =
      ((Body.branch x).bA j).map q
  hρ_id : ∀ t : ℝ, 0 ≤ t → t ≤ 9 / 16 → ρ_rad t = t
  hρ_strictMono : StrictMonoOn ρ_rad (Set.Icc (0 : ℝ) (19 / 32))
  hρ_end : ρ_rad (19 / 32) = Spec.r_near x j
  hF_inner_core : ∀ u : Euc 2, ‖u‖ ≤ 19 / 32 →
    let y := (Body.branch x).target j
    let u_img : Euc 2 := if u = 0 then 0 else (ρ_rad ‖u‖ / ‖u‖) • rotAngle2D θ_rot u
    F_cap (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u_img, r2bChildACentralVec y.2.1.isRight δ_t)
  hF_inner_fiber : ∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ ≤ 19 / 32 →
    let y := (Body.branch x).target j
    ‖euc4SndCLM (F_cap (handleToEuc4 p)) - r2bChildACentralVec y.2.1.isRight δ_t‖ ≤ δ_w
  hF_taper_bounds : ∀ p : StandardHandle, 19 / 32 < ‖(p.1 : Euc 2)‖ →
    let y := (Body.branch x).target j
    Spec.r_near x j < ‖euc4FstCLM (F_cap (handleToEuc4 p))‖ ∧
    ‖euc4SndCLM (F_cap (handleToEuc4 p))‖ ≤ Spec.c_bound x j ∧
    (y.2.1.isRight = false → (euc4SndCLM (F_cap (handleToEuc4 p))) 1 < 0)
  hF_taper_core_inj :
    Set.InjOn (fun u : ClosedD2 => F_cap (euc2ProdToEuc4 (u.1, 0)))
      {u : ClosedD2 | 19 / 32 < ‖(u : Euc 2)‖}
  hF_taper_clear_body : ∀ p : StandardHandle,
    19 / 32 < ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
    let y := (Body.branch x).target j
    let l_y := r2bChildATargetLabel sep y
    (r2bChildAMOppCap sep l_y y.2.1.isRight).disc.extMap (F_cap (handleToEuc4 p)) ∉
      (⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv)

set_option maxHeartbeats 1200000 in
/-- **Unconditional `ModelTaperDataV3` Constructor (`r2b_09d1a_childA_modelTaper_of_specV3`)**:
Builds `R2BChildAModelTaperDataV3 Spec x j δ_t δ_w` from `R2BSub25ChildAShellSpecV3 Body` with ZERO
remaining sublemmas (`k = 0`)! -/
theorem r2b_09d1a_childA_modelTaper_of_specV3
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Body : Extra05ESub25BodyData G}
    (Spec : R2BSub25ChildAShellSpecV3 Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    {δ_t δ_w : ℝ}
    (hδt0 : 0 < δ_t) (hδt_lt : δ_t < Spec.δ_t_max x j)
    (hδw0 : 0 < δ_w) (_hδw_le : δ_w ≤ 1 / 8) :
    Nonempty (R2BChildAModelTaperDataV3 Spec x j δ_t δ_w) := by
  set y := (Body.branch x).target j
  set y_opp := s2bOppBranch y
  set t_y := s2bParBranchTorusIdx y
  set l_y := r2bChildATargetLabel sep y
  set isB := y.2.1.isRight
  set M_opp := r2bChildAMOppCap sep l_y isB
  set α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
  set ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
  set sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
  set o_y : ℝ := if isB then 8 * α_y else -(8 * α_y)
  set τ := Spec.τ_star x j
  set φ := Spec.φ_star x j
  set s := Spec.s_star x j
  set ε_s := Spec.ε_s x j
  set ε_t0 := Spec.ε_t0 x j
  set ε_t1 := Spec.ε_t1 x j
  set sgn := Spec.sgn x j
  set v0_s : ℝ := ρ_y * (8 * τ)
  set v1_s : ℝ := o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s)
  set r_near := Spec.r_near x j
  set r_cor_hi := Spec.r_cor_hi x j
  set c_bound := Spec.c_bound x j
  set c₀ := Spec.c₀ x j
  set δ_t_max := Spec.δ_t_max x j
  set δ_τ := Spec.δ_τ x j
  set B := Spec.entryBundle x j
  set c_Lam := B.c_Lam
  set Z_body : Set M := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv
  have hp := Spec.hp_params x j
  have hτ_pos : 0 < τ := Spec.hτ_pos x j
  have hτ_tight : |τ| ≤ 1 / 32 := Spec.hτ_tight x j
  have hs_tight : |s| ≤ 1 / 64 := Spec.hs_tight x j
  have hεt1_le : ε_t1 ≤ 1 / 1024 := by linarith [hp.hεt1_le, hp.hεs_le]
  have hρ_b := S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2
  have hρ0 : 0 < ρ_y := hρ_b.2.1
  have hrn_b := Spec.hr_near_bounds x j
  have hrn_34 : 3 / 4 ≤ r_near := (le_max_right _ _).trans hrn_b.1
  have hrn_lt1 : r_near < 1 := hrn_b.2
  have hrcor_b := Spec.hr_cor_hi x j
  have hc_b := Spec.hc_bounds x j
  have hcb_le1 : c_bound ≤ 1 := by
    have h1 : c_bound ≤ if isB = true then outCaps.toF3S2.deltaInjA l_y else 3 / 4 := hc_b.2.2.1
    by_cases hB : isB = true
    · simp only [hB, ↓reduceIte] at h1
      exact h1.trans ((outCaps.toF3S2.deltaInjA_le l_y).trans (by norm_num))
    · rw [ite_eq_right_iff.mpr (fun ht => (hB ht).elim)] at h1
      linarith only [h1]
  have hcLam_pos : 0 < c_Lam := B.hc_pos
  have hcLam_half : c_Lam ≤ 1 / 2 := B.hc_le_half
  have hcLam_gap : c_Lam ≤ r_cor_hi - r_near := B.hc_le_gap
  have hcLam_le1m : c_Lam ≤ 1 - r_near := by linarith [hrcor_b.2]
  have hv0_nn : 0 ≤ v0_s := by dsimp only [v0_s]; positivity
  have hv0_lt_c0 : v0_s < c₀ := Spec.hv0_lt_c0 x j
  obtain ⟨hApar_bd, hApar_negA, hCurve_sq⟩ := Spec.hParRoom x j
  obtain ⟨δ_cor, hδcor0, hCor_disj⟩ := Spec.hCorridor_uniform x j δ_t hδt0 hδt_lt
  have hδτ_gt : 8 * ε_t1 < δ_τ := Spec.hδτ_gt x j
  have hv1_negA : isB = false → v1_s < 0 := fun hBf => by
    have hwn : ‖(WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)‖ < 15 / 16 := by
      have hsq : ‖(WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)‖ ^ 2 < (15 / 16 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
        have h0 : |8 * τ| ≤ 1 / 4 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hτ_tight]
        have h1 : |8 * s| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hs_tight]
        nlinarith only [h0, h1, abs_nonneg (8 * τ), abs_nonneg (8 * s)]
      nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)]
    simpa [v1_s] using hApar_negA hBf _ hwn
  set M_curve : ℝ := Real.sqrt (c₀ ^ 2 + max (v1_s ^ 2) (δ_t ^ 2))
  have hMcurve_nn : 0 ≤ M_curve := Real.sqrt_nonneg _
  have hMcurve_lt : M_curve < c_bound := by
    have hδsq : δ_t ^ 2 ≤ δ_t_max ^ 2 := by nlinarith only [hδt0, hδt_lt]
    have hmax_le : max (v1_s ^ 2) (δ_t ^ 2) ≤ max (v1_s ^ 2) (δ_t_max ^ 2) := max_le_max_left _ hδsq
    have hlt_sq : c₀ ^ 2 + max (v1_s ^ 2) (δ_t ^ 2) < c_bound ^ 2 :=
      lt_of_le_of_lt (by linarith only [hmax_le]) hCurve_sq
    have hcb0 : 0 < c_bound := lt_trans hc_b.1 hc_b.2.1
    have hsq_eq : M_curve ^ 2 = c₀ ^ 2 + max (v1_s ^ 2) (δ_t ^ 2) := Real.sq_sqrt (by positivity)
    nlinarith only [hMcurve_nn, hcb0, hsq_eq, hlt_sq]
  set m_negA : ℝ := if isB = false then min (-v1_s) δ_t else 1
  have hmnegA_pos : 0 < m_negA := by
    dsimp only [m_negA]
    split_ifs with hBf
    · exact lt_min (by linarith [hv1_negA hBf]) hδt0
    · norm_num
  set σ_tiny : ℝ :=
    min 1 (min (δ_w / ρ_y) (min (δ_cor / ρ_y) (min ((c_bound - M_curve) / ρ_y) (m_negA / (2 * ρ_y)))))
  have hσ0 : 0 < σ_tiny :=
    lt_min zero_lt_one (lt_min (div_pos hδw0 hρ0)
      (lt_min (div_pos hδcor0 hρ0) (lt_min (div_pos (by linarith) hρ0) (div_pos hmnegA_pos (by positivity)))))
  have hσ1 : σ_tiny ≤ 1 := min_le_left _ _
  have hσ_dw : σ_tiny * ρ_y ≤ δ_w :=
    (le_div_iff₀ hρ0).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hσ_cor : σ_tiny * ρ_y ≤ δ_cor :=
    (le_div_iff₀ hρ0).mp ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hσ_cb : σ_tiny * ρ_y ≤ c_bound - M_curve :=
    (le_div_iff₀ hρ0).mp ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hσ_negA : σ_tiny * ρ_y ≤ m_negA / 2 := by
    have h1 : σ_tiny ≤ m_negA / (2 * ρ_y) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * ρ_y)).mp h1
    linarith
  set F_in : Euc4 → Euc4 :=
    r2b_09c_Fin isB sgn_y sgn r_near c_Lam φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1
  set Q : Euc4 → Euc4 :=
    r2b_09b_straightEntryMap (Spec.tr_opp y) τ φ s ε_s ε_t0 ε_t1 sgn c_Lam
  set F_out : Euc4 → Euc4 := fun z => childA_A_par sgn_y o_y ρ_y (Q z)
  let F_local : Euc4 → Euc4 := fun z => if ‖euc4FstCLM z‖ < 233 / 256 then F_in z else F_out z
  let U_in : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z‖ < 117 / 128}
  let U_out : Set Euc4 := B.U_Q ∩ {z : Euc4 | 29 / 32 < ‖euc4FstCLM z‖}
  let U_full : Set Euc4 := U_in ∪ U_out
  have hUin_open : IsOpen U_in := isOpen_lt euc4FstCLM.continuous.norm continuous_const
  have hUout_open : IsOpen U_out := B.hUQ_open.inter (isOpen_lt continuous_const euc4FstCLM.continuous.norm)
  have hUfull_open : IsOpen U_full := hUin_open.union hUout_open
  have hOverlap : ∀ z : Euc4, 29 / 32 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 117 / 128 →
      F_in z = F_out z := by
    intro z hr0 hr1
    have h1 := r2b_09c_Fin_eq_A_par_prodEntryMap isB sgn_y sgn (r_near := r_near) hcLam_pos hcLam_half
      φ o_y ρ_y τ s c₀ δ_t σ_tiny ε_t1 (z := z) (by linarith) (by linarith)
    have h2 : Q z = r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z :=
      r2b_09b_straightEntryMap_eq_prod (Spec.tr_opp y) τ φ s ε_s ε_t0 ε_t1 sgn c_Lam hr1
    dsimp only [F_in, F_out]
    rw [h2]; exact h1
  have hFloc_in : ∀ z : Euc4, ‖euc4FstCLM z‖ < 117 / 128 → F_local z = F_in z := by
    intro z hz
    dsimp only [F_local]
    split_ifs with hlt
    · rfl
    · exact (hOverlap z (by linarith) hz.le).symm
  have hFloc_out : ∀ z : Euc4, 29 / 32 < ‖euc4FstCLM z‖ → F_local z = F_out z := by
    intro z hz
    dsimp only [F_local]
    split_ifs with hlt
    · exact hOverlap z hz.le (by linarith)
    · rfl
  have hKH_sub : {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} ⊆ U_full := by
    intro z hz
    by_cases hlt : ‖euc4FstCLM z‖ < 117 / 128
    · exact Or.inl hlt
    · push Not at hlt
      exact Or.inr ⟨B.hKent_UQ ⟨by linarith only [hlt], hz.1, hz.2⟩,
        by change 29 / 32 < ‖euc4FstCLM z‖; linarith only [hlt]⟩
  have hFloc_cd : ContDiffOn ℝ ∞ F_local U_full := by
    intro z hz
    rcases hz with hzin | hzout
    · have hzin' : ‖euc4FstCLM z‖ < 117 / 128 := hzin
      have hev : F_local =ᶠ[𝓝 z] F_in := by
        filter_upwards [hUin_open.mem_nhds hzin] with z' hz'
        exact hFloc_in z' hz'
      have hcd : ContDiffAt ℝ ∞ F_in z :=
        (contDiffOn_r2b_09c_Fin isB sgn_y sgn hcLam_pos hcLam_half φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1).contDiffAt
          ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds
            (by change ‖euc4FstCLM z‖ < 61 / 64; linarith only [hzin']))
      exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hev : F_local =ᶠ[𝓝 z] F_out := by
        filter_upwards [hUout_open.mem_nhds hzout] with z' hz'
        exact hFloc_out z' hz'.2
      have hcd : ContDiffAt ℝ ∞ F_out z :=
        (contDiff_childA_A_par sgn_y o_y ρ_y).contDiffAt.comp z (B.hQ_cd.contDiffAt (B.hUQ_open.mem_nhds hzout.1))
      exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  obtain ⟨F_cap, U_eq, hFcap_cd, hUeq_open, hKH_Ueq, hFcap_eq⟩ :=
    r2b_09c_exists_global_extension hUfull_open hKH_sub hFloc_cd
  have hp_KH : ∀ p : StandardHandle, handleToEuc4 p ∈ {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} := fun p =>
    ⟨by rw [handleToEuc4, r2b_09d1a_fst_euc2Prod]; exact mem_closedBall_zero_iff.mp p.1.2,
     by rw [handleToEuc4, r2b_09d1a_snd_euc2Prod]; exact mem_closedBall_zero_iff.mp p.2.2⟩
  have hwC_bounds : ∀ {σ : ℝ} {y' : Euc 2}, 0 < σ → σ ≤ 1 → ‖y'‖ ≤ 1 →
      let w_C := WithLp.toLp 2 ![8 * τ, 8 * s] + σ • r2b_09b_wInOff ε_t1 sgn y'
      ‖w_C‖ < 15 / 16 ∧ |w_C 0 - 8 * τ| ≤ 8 * ε_t1 := by
    intro σ y' hσ_p hσ_l hy' w_C
    have hy0 : |y' 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y' 0).trans hy'
    have hsin1 : |Real.sin ((1 / 8 : ℝ) * y' 1)| ≤ 1 := Real.abs_sin_le_one _
    have hwOff0 : |(r2b_09b_wInOff ε_t1 sgn y') 0| ≤ 8 * ε_t1 := by
      change |childA_wIn 0 0 ε_t1 sgn y' 0| ≤ 8 * ε_t1
      rw [childA_wIn_apply0, zero_add, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_mul, abs_of_pos hp.hεt1_pos]
      have h1 : |if !sgn then Real.sin ((1 / 8 : ℝ) * y' 1) else -Real.sin ((1 / 8 : ℝ) * y' 1)| ≤ 1 := by
        split_ifs <;> simpa [abs_neg] using hsin1
      nlinarith only [h1, hp.hεt1_pos]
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
      rw [heq, abs_mul, abs_of_pos hσ_p]
      nlinarith only [hσ_p, hσ_l, hwOff0, abs_nonneg ((r2b_09b_wInOff ε_t1 sgn y') 0)]
    have hwC0_abs : |w_C 0| ≤ 33 / 128 := by
      have h1 : |w_C 0| ≤ |8 * τ| + |w_C 0 - 8 * τ| := by
        have := abs_add_le (8 * τ) (w_C 0 - 8 * τ); rwa [add_sub_cancel] at this
      have h2 : |8 * τ| ≤ 1 / 4 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hτ_tight]
      linarith only [h1, h2, hwC0_sub, hεt1_le]
    have hwC1_abs : |w_C 1| ≤ 3 / 4 := by
      have heq : w_C 1 = 8 * s + σ * (r2b_09b_wInOff ε_t1 sgn y') 1 := by
        dsimp only [w_C]; simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
      rw [heq]
      have h1 := abs_add_le (8 * s) (σ * (r2b_09b_wInOff ε_t1 sgn y') 1)
      have h2 : |8 * s| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hs_tight]
      have hσm : |σ * (r2b_09b_wInOff ε_t1 sgn y') 1| = σ * |(r2b_09b_wInOff ε_t1 sgn y') 1| := by
        rw [abs_mul, abs_of_pos hσ_p]
      rw [hσm] at h1
      nlinarith only [h1, h2, hσ_p, hσ_l, hwOff1, abs_nonneg ((r2b_09b_wInOff ε_t1 sgn y') 1)]
    have hsq : ‖w_C‖ ^ 2 < (15 / 16 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs]
      nlinarith only [hwC0_abs, hwC1_abs, abs_nonneg (w_C 0), abs_nonneg (w_C 1)]
    exact ⟨by nlinarith only [hsq, norm_nonneg w_C], hwC0_sub⟩
  refine ⟨{
    F_cap := F_cap
    θ_rot := φ + Real.pi
    ρ_rad := childA_rhoRad r_near c_Lam
    hF_cd := hFcap_cd
    hF_bij := by
      intro p
      set z := handleToEuc4 p
      have hzKH := hp_KH p
      have hev_cap : F_cap =ᶠ[𝓝 z] F_local := by
        filter_upwards [hUeq_open.mem_nhds (hKH_Ueq hzKH)] with z' hz'
        exact hFcap_eq z' hz'
      rw [hev_cap.fderiv_eq]
      by_cases hlt : ‖euc4FstCLM z‖ < 117 / 128
      · have hev : F_local =ᶠ[𝓝 z] F_in := by
          filter_upwards [hUin_open.mem_nhds hlt] with z' hz'
          exact hFloc_in z' hz'
        rw [hev.fderiv_eq]
        exact r2b_09c_Fin_bijective_fderiv isB sgn_y sgn hrn_34 hrn_lt1 hcLam_pos hcLam_le1m
          hσ0 hσ1 hρ0.ne' hp.hεt1_pos (by linarith) hzKH.2
      · push Not at hlt
        have hzout : z ∈ U_out := ⟨B.hKent_UQ ⟨by linarith only [hlt], hzKH.1, hzKH.2⟩,
          by change 29 / 32 < ‖euc4FstCLM z‖; linarith only [hlt]⟩
        have hev : F_local =ᶠ[𝓝 z] F_out := by
          filter_upwards [hUout_open.mem_nhds hzout] with z' hz'
          exact hFloc_out z' hz'.2
        rw [hev.fderiv_eq]
        have hQ_diff : DifferentiableAt ℝ Q z :=
          (B.hQ_cd.contDiffAt (B.hUQ_open.mem_nhds hzout.1)).differentiableAt (by simp)
        have hA_diff : DifferentiableAt ℝ (childA_A_par sgn_y o_y ρ_y) (Q z) :=
          (contDiff_childA_A_par sgn_y o_y ρ_y).differentiable (by simp) _
        change Function.Bijective (fderiv ℝ (childA_A_par sgn_y o_y ρ_y ∘ Q) z)
        rw [fderiv_comp z hA_diff hQ_diff]
        exact (childA_A_par_bijective_fderiv sgn_y o_y hρ0.ne' (Q z)).comp
          (B.hQ_bij z (by linarith) hzKH.1 hzKH.2)
    hF_maps := by
      intro p
      set z := handleToEuc4 p
      have hzKH := hp_KH p
      rw [hFcap_eq z (hKH_Ueq hzKH)]
      by_cases h29 : ‖euc4FstCLM z‖ ≤ 29 / 32
      · rw [hFloc_in z (by linarith)]
        dsimp only [F_in, r2b_09c_Fin]
        rw [r2b_09d1a_fst_euc2Prod, r2b_09d1a_snd_euc2Prod, norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith)]
        have hfst_lt : childA_rhoRad r_near c_Lam ‖euc4FstCLM z‖ < 1 := by
          have hmono := (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m).monotone h29
          rw [childA_rhoRad_eq_lam (r := 29 / 32) (by norm_num) (by norm_num),
            childA_lam_linear (c_Lam := c_Lam) (r := 29 / 32) (by norm_num)] at hmono
          linarith only [hmono, hcLam_pos]
        refine ⟨hfst_lt.le, ?_⟩
        by_cases h25 : ‖euc4FstCLM z‖ ≤ 25 / 32
        · rw [childA_sigmaProf_eq_tiny h25]
          have htri := norm_add_le (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖)
            (σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z))
          have hc_le : ‖childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖‖ ≤ M_curve := by
            have hsq := childA_cCurvePath_norm_sq_le isB (v1_s := v1_s) hc_b.1 hv0_nn hv0_lt_c0.le hδt0 ‖euc4FstCLM z‖
            have hMsq : M_curve ^ 2 = c₀ ^ 2 + max (v1_s ^ 2) (δ_t ^ 2) := Real.sq_sqrt (by positivity)
            nlinarith only [hsq, hMsq, hMcurve_nn, norm_nonneg (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖)]
          have hfib_lt : ‖σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)‖ < σ_tiny * ρ_y := by
            rw [norm_smul, Real.norm_of_nonneg hσ0.le]
            exact mul_lt_mul_of_pos_left (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2) hσ0
          linarith only [htri, hc_le, hfib_lt, hσ_cb, hcb_le1]
        · push Not at h25
          have hsh := congrArg euc4SndCLM (r2b_09c_Fin_eq_A_par_shrink isB sgn_y sgn r_near c_Lam φ
            o_y ρ_y τ s c₀ δ_t σ_tiny ε_t1 h25.le)
          dsimp only [r2b_09c_Fin, childA_A_par] at hsh
          rw [r2b_09d1a_snd_euc2Prod, r2b_09d1a_snd_euc2Prod, r2b_09d1a_snd_euc2Prod] at hsh
          rw [hsh]
          have hσb := childA_sigmaProf_bounds hσ0 hσ1 ‖euc4FstCLM z‖
          have hw := (hwC_bounds (lt_of_lt_of_le hσ0 hσb.1) hσb.2 hzKH.2).1
          exact (hApar_bd _ hw).trans hcb_le1
      · push Not at h29
        rw [hFloc_out z h29]
        have hQb := B.hQ_bounds z h29.le hzKH.1 hzKH.2
        refine ⟨?_, ?_⟩
        · dsimp only [F_out]; rw [childA_A_par_fst_norm]; exact hQb.2.1.le
        · dsimp only [F_out, childA_A_par]; rw [r2b_09d1a_snd_euc2Prod]
          exact (hApar_bd _ hQb.2.2.1).trans hcb_le1
    hF_open := by
      intro p _hp_open
      set z := handleToEuc4 p
      have hzKH := hp_KH p
      rw [hFcap_eq z (hKH_Ueq hzKH)]
      by_cases h29 : ‖euc4FstCLM z‖ ≤ 29 / 32
      · rw [hFloc_in z (by linarith)]
        dsimp only [F_in, r2b_09c_Fin]
        rw [r2b_09d1a_fst_euc2Prod, norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith)]
        have hmono := (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m).monotone h29
        rw [childA_rhoRad_eq_lam (r := 29 / 32) (by norm_num) (by norm_num),
          childA_lam_linear (c_Lam := c_Lam) (r := 29 / 32) (by norm_num)] at hmono
        linarith only [hmono, hcLam_pos]
      · push Not at h29
        rw [hFloc_out z h29]
        dsimp only [F_out]; rw [childA_A_par_fst_norm]
        exact (B.hQ_bounds z h29.le hzKH.1 hzKH.2).2.1
    hF_bdy := by
      intro q
      set z := handleToEuc4 q.1
      have hzKH := hp_KH q.1
      have hxn : ‖euc4FstCLM z‖ = 1 := by
        dsimp only [z, handleToEuc4]; rw [r2b_09d1a_fst_euc2Prod]; exact mem_sphere_zero_iff_norm.mp q.2
      rw [hFcap_eq z (hKH_Ueq hzKH), hFloc_out z (by linarith only [hxn])]
      have hQb := B.hQ_bounds z (by linarith only [hxn]) hzKH.1 hzKH.2
      have hcol := r2b_09c_C_opp_extMap_eq_M_opp_A_par sep G y (q := Q z)
        (hrn_b.1.trans hQb.1.le) hQb.2.1.le (by linarith only [hQb.2.2.1])
      exact hcol.trans ((B.hQ_bdy q).trans (Spec.hbA_shell x j q).symm)
    hρ_id := fun _ _ hr => childA_rhoRad_eq_id hr
    hρ_strictMono := (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m).strictMonoOn _
    hρ_end := childA_rhoRad_at_19_32 r_near c_Lam
    hF_inner_core := by
      intro u hu
      have hzKH : euc2ProdToEuc4 (u, 0) ∈ {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} :=
        ⟨by rw [r2b_09d1a_fst_euc2Prod]; linarith only [hu], by rw [r2b_09d1a_snd_euc2Prod, norm_zero]; norm_num⟩
      rw [hFcap_eq _ (hKH_Ueq hzKH), hFloc_in _ (by rw [r2b_09d1a_fst_euc2Prod]; linarith only [hu])]
      dsimp only [F_in, r2b_09c_Fin]
      rw [r2b_09d1a_fst_euc2Prod, r2b_09d1a_snd_euc2Prod,
        childA_H2D_eq_rot_of_le_25_32 (by linarith only [hu]),
        childA_cCurvePath_eq_cent isB v0_s v1_s c₀ δ_t hu,
        r2b_09b_fiberMap_zero, smul_zero, add_zero]
    hF_inner_fiber := by
      intro p hp19
      set z := handleToEuc4 p
      have hzKH := hp_KH p
      have hx19 : ‖euc4FstCLM z‖ ≤ 19 / 32 := by
        dsimp only [z, handleToEuc4]; rw [r2b_09d1a_fst_euc2Prod]; exact hp19
      rw [hFcap_eq z (hKH_Ueq hzKH), hFloc_in z (by linarith only [hx19])]
      dsimp only [F_in, r2b_09c_Fin]
      rw [r2b_09d1a_snd_euc2Prod, childA_cCurvePath_eq_cent isB v0_s v1_s c₀ δ_t hx19,
        childA_sigmaProf_eq_tiny (by linarith only [hx19]), add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg hσ0.le]
      exact (mul_le_mul_of_nonneg_left
        (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2).le hσ0.le).trans hσ_dw
    hF_taper_bounds := by
      intro p hp19
      set z := handleToEuc4 p
      have hzKH := hp_KH p
      have hx19 : 19 / 32 < ‖euc4FstCLM z‖ := by
        dsimp only [z, handleToEuc4]; rw [r2b_09d1a_fst_euc2Prod]; exact hp19
      rw [hFcap_eq z (hKH_Ueq hzKH)]
      by_cases h29 : ‖euc4FstCLM z‖ ≤ 29 / 32
      · rw [hFloc_in z (by linarith only [h29])]
        dsimp only [F_in, r2b_09c_Fin]
        rw [r2b_09d1a_fst_euc2Prod, r2b_09d1a_snd_euc2Prod,
          norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith only [h29])]
        have hr_gt : r_near < childA_rhoRad r_near c_Lam ‖euc4FstCLM z‖ :=
          (childA_rhoRad_at_19_32 r_near c_Lam).symm.trans_lt
            (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m hx19)
        refine ⟨hr_gt, ?_, ?_⟩
        · by_cases h25 : ‖euc4FstCLM z‖ ≤ 25 / 32
          · rw [childA_sigmaProf_eq_tiny h25]
            have htri := norm_add_le (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖)
              (σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z))
            have hc_le : ‖childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖‖ ≤ M_curve := by
              have hsq := childA_cCurvePath_norm_sq_le isB (v1_s := v1_s) hc_b.1 hv0_nn hv0_lt_c0.le hδt0 ‖euc4FstCLM z‖
              have hMsq : M_curve ^ 2 = c₀ ^ 2 + max (v1_s ^ 2) (δ_t ^ 2) := Real.sq_sqrt (by positivity)
              nlinarith only [hsq, hMsq, hMcurve_nn, norm_nonneg (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖)]
            have hfib_lt : ‖σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)‖ < σ_tiny * ρ_y := by
              rw [norm_smul, Real.norm_of_nonneg hσ0.le]
              exact mul_lt_mul_of_pos_left (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2) hσ0
            linarith only [htri, hc_le, hfib_lt, hσ_cb]
          · push Not at h25
            have hsh := congrArg euc4SndCLM (r2b_09c_Fin_eq_A_par_shrink isB sgn_y sgn r_near c_Lam φ
              o_y ρ_y τ s c₀ δ_t σ_tiny ε_t1 h25.le)
            dsimp only [r2b_09c_Fin, childA_A_par] at hsh
            rw [r2b_09d1a_snd_euc2Prod, r2b_09d1a_snd_euc2Prod, r2b_09d1a_snd_euc2Prod] at hsh
            rw [hsh]
            have hσb := childA_sigmaProf_bounds hσ0 hσ1 ‖euc4FstCLM z‖
            exact hApar_bd _ (hwC_bounds (lt_of_lt_of_le hσ0 hσb.1) hσb.2 hzKH.2).1
        · intro hBf
          by_cases h25 : ‖euc4FstCLM z‖ ≤ 25 / 32
          · rw [childA_sigmaProf_eq_tiny h25]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            have hc1 : (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖) 1 ≤ max v1_s (-δ_t) := by
              have h := childA_cCurvePath_snd_neg_of_false (v0_s := v0_s) (c₀ := c₀) (hv1_negA hBf) hδt0 ‖euc4FstCLM z‖
              rw [show isB = false from hBf]; exact h
            have hfib1 : |σ_tiny * (r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)) 1| < σ_tiny * ρ_y := by
              rw [abs_mul, abs_of_pos hσ0]
              have h1 : |(r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)) 1| ≤
                  ‖r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)‖ :=
                Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1
              exact mul_lt_mul_of_pos_left (h1.trans_lt (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2)) hσ0
            have hm_le : max v1_s (-δ_t) = -m_negA := by
              dsimp only [m_negA]; rw [show isB = false from hBf]; simp only [↓reduceIte]
              rcases le_total v1_s (-δ_t) with hle | hle
              · rw [max_eq_right hle, min_eq_right (by linarith only [hle])]
              · rw [max_eq_left hle, min_eq_left (by linarith only [hle])]; ring
            linarith only [hc1, (abs_lt.mp hfib1).2, hσ_negA, hmnegA_pos, hm_le]
          · push Not at h25
            have hsh := congrArg euc4SndCLM (r2b_09c_Fin_eq_A_par_shrink isB sgn_y sgn r_near c_Lam φ
              o_y ρ_y τ s c₀ δ_t σ_tiny ε_t1 h25.le)
            dsimp only [r2b_09c_Fin, childA_A_par] at hsh
            rw [r2b_09d1a_snd_euc2Prod, r2b_09d1a_snd_euc2Prod, r2b_09d1a_snd_euc2Prod] at hsh
            rw [hsh]
            change o_y + (if sgn_y then -ρ_y else ρ_y) * _ < 0
            have hσb := childA_sigmaProf_bounds hσ0 hσ1 ‖euc4FstCLM z‖
            exact hApar_negA hBf _ (hwC_bounds (lt_of_lt_of_le hσ0 hσb.1) hσb.2 hzKH.2).1
      · push Not at h29
        rw [hFloc_out z h29]
        have hQb := B.hQ_bounds z h29.le hzKH.1 hzKH.2
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [F_out]; rw [childA_A_par_fst_norm]; exact hQb.1
        · dsimp only [F_out, childA_A_par]; rw [r2b_09d1a_snd_euc2Prod]
          exact hApar_bd _ hQb.2.2.1
        · intro hBf
          dsimp only [F_out, childA_A_par]; rw [r2b_09d1a_snd_euc2Prod]
          change o_y + (if sgn_y then -ρ_y else ρ_y) * _ < 0
          exact hApar_negA hBf _ hQb.2.2.1
    hF_taper_core_inj := by
      intro u₁ _hu₁ u₂ _hu₂ hEq
      have hz1 : euc2ProdToEuc4 (u₁.1, 0) ∈ {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} :=
        ⟨by rw [r2b_09d1a_fst_euc2Prod]; exact mem_closedBall_zero_iff.mp u₁.2,
         by rw [r2b_09d1a_snd_euc2Prod, norm_zero]; norm_num⟩
      have hz2 : euc2ProdToEuc4 (u₂.1, 0) ∈ {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} :=
        ⟨by rw [r2b_09d1a_fst_euc2Prod]; exact mem_closedBall_zero_iff.mp u₂.2,
         by rw [r2b_09d1a_snd_euc2Prod, norm_zero]; norm_num⟩
      dsimp only at hEq
      rw [hFcap_eq _ (hKH_Ueq hz1), hFcap_eq _ (hKH_Ueq hz2)] at hEq
      have hCross : ∀ a b : ClosedD2, ‖(a : Euc 2)‖ ≤ 29 / 32 → 29 / 32 < ‖(b : Euc 2)‖ →
          F_local (euc2ProdToEuc4 (a.1, 0)) = F_local (euc2ProdToEuc4 (b.1, 0)) → False := by
        intro a b ha hb hE
        rw [hFloc_in _ (by rw [r2b_09d1a_fst_euc2Prod]; linarith),
          hFloc_out _ (by rw [r2b_09d1a_fst_euc2Prod]; exact hb)] at hE
        have hn := congrArg (fun z : Euc4 => ‖euc4FstCLM z‖) hE
        dsimp only [F_in, F_out, r2b_09c_Fin] at hn
        rw [r2b_09d1a_fst_euc2Prod, r2b_09d1a_fst_euc2Prod,
          norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith only [ha]),
          childA_A_par_fst_norm] at hn
        have hle : childA_rhoRad r_near c_Lam ‖(a : Euc 2)‖ ≤ childA_lam c_Lam (29 / 32) := by
          have h1 := (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m).monotone ha
          rwa [childA_rhoRad_eq_lam (r := 29 / 32) (by norm_num) (by norm_num)] at h1
        have hgt := B.hQ_core_gt b.1 hb (mem_closedBall_zero_iff.mp b.2)
        linarith only [hn, hle, hgt]
      by_cases h1 : ‖(u₁ : Euc 2)‖ ≤ 29 / 32
      · by_cases h2 : ‖(u₂ : Euc 2)‖ ≤ 29 / 32
        · rw [hFloc_in _ (by rw [r2b_09d1a_fst_euc2Prod]; linarith only [h1]),
            hFloc_in _ (by rw [r2b_09d1a_fst_euc2Prod]; linarith only [h2])] at hEq
          have hf := congrArg euc4FstCLM hEq
          dsimp only [F_in, r2b_09c_Fin] at hf
          simp only [r2b_09d1a_fst_euc2Prod] at hf
          exact Subtype.ext (childA_H2D_injOn hrn_34 hrn_lt1 hcLam_pos hcLam_le1m
            (by change ‖(u₁ : Euc 2)‖ ≤ 61 / 64; linarith only [h1])
            (by change ‖(u₂ : Euc 2)‖ ≤ 61 / 64; linarith only [h2]) hf)
        · exact (hCross u₁ u₂ h1 (lt_of_not_ge h2) hEq).elim
      · by_cases h2 : ‖(u₂ : Euc 2)‖ ≤ 29 / 32
        · exact (hCross u₂ u₁ h2 (lt_of_not_ge h1) hEq.symm).elim
        · push Not at h1 h2
          rw [hFloc_out _ (by rw [r2b_09d1a_fst_euc2Prod]; exact h1),
            hFloc_out _ (by rw [r2b_09d1a_fst_euc2Prod]; exact h2)] at hEq
          have hQeq : Q (euc2ProdToEuc4 (u₁.1, 0)) = Q (euc2ProdToEuc4 (u₂.1, 0)) :=
            childA_A_par_injective sgn_y o_y hρ0.ne' hEq
          exact Subtype.ext (B.hQ_core_inj
            ⟨h1.le, mem_closedBall_zero_iff.mp u₁.2⟩ ⟨h2.le, mem_closedBall_zero_iff.mp u₂.2⟩ hQeq)
    hF_taper_clear_body := by
      intro p hp19 hp1
      set z := handleToEuc4 p
      have hzKH := hp_KH p
      have hx19 : 19 / 32 < ‖euc4FstCLM z‖ := by
        dsimp only [z, handleToEuc4]; rw [r2b_09d1a_fst_euc2Prod]; exact hp19
      have hx1 : ‖euc4FstCLM z‖ < 1 := by
        dsimp only [z, handleToEuc4]; rw [r2b_09d1a_fst_euc2Prod]; exact hp1
      change M_opp.disc.extMap (F_cap z) ∉ Z_body
      rw [hFcap_eq z (hKH_Ueq hzKH)]
      by_cases h25 : ‖euc4FstCLM z‖ ≤ 25 / 32
      · rw [hFloc_in z (by linarith only [h25])]
        have hF_u : r_near < ‖euc4FstCLM (F_in z)‖ ∧ ‖euc4FstCLM (F_in z)‖ ≤ r_cor_hi := by
          dsimp only [F_in, r2b_09c_Fin]
          rw [r2b_09d1a_fst_euc2Prod, norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith only [h25])]
          constructor
          · exact (childA_rhoRad_at_19_32 r_near c_Lam).symm.trans_lt
              (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m hx19)
          · rw [childA_rhoRad_on_mid hx19.le h25]
            nlinarith only [hx19, h25, hcLam_pos, hcLam_gap]
        have hF_v_le1 : ‖euc4SndCLM (F_in z)‖ ≤ 1 := by
          dsimp only [F_in, r2b_09c_Fin]; rw [r2b_09d1a_snd_euc2Prod, childA_sigmaProf_eq_tiny h25]
          have htri := norm_add_le (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖)
            (σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z))
          have hc_le : ‖childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖‖ ≤ M_curve := by
            have hsq := childA_cCurvePath_norm_sq_le isB (v1_s := v1_s) hc_b.1 hv0_nn hv0_lt_c0.le hδt0 ‖euc4FstCLM z‖
            have hMsq : M_curve ^ 2 = c₀ ^ 2 + max (v1_s ^ 2) (δ_t ^ 2) := Real.sq_sqrt (by positivity)
            nlinarith only [hsq, hMsq, hMcurve_nn, norm_nonneg (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖)]
          have hfib_lt : ‖σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)‖ < σ_tiny * ρ_y := by
            rw [norm_smul, Real.norm_of_nonneg hσ0.le]
            exact mul_lt_mul_of_pos_left (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2) hσ0
          linarith only [htri, hc_le, hfib_lt, hσ_cb, hcb_le1]
        have hF_v_th : euc4SndCLM (F_in z) ∈ Metric.thickening δ_cor (r2bChildACCurve2D isB v0_s v1_s c₀ δ_t) := by
          rw [Metric.mem_thickening_iff]
          refine ⟨childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖,
            childA_cCurvePath_mem_curve isB (v1_s := v1_s) hc_b.1 hv0_lt_c0.le hδt0 _, ?_⟩
          dsimp only [F_in, r2b_09c_Fin]
          rw [r2b_09d1a_snd_euc2Prod, childA_sigmaProf_eq_tiny h25, dist_eq_norm, add_sub_cancel_left,
            norm_smul, Real.norm_of_nonneg hσ0.le]
          exact (mul_lt_mul_of_pos_left (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2) hσ0).trans_le hσ_cor
        let p_img : StandardHandle :=
          (⟨euc4FstCLM (F_in z), mem_closedBall_zero_iff.mpr (hF_u.2.trans hrcor_b.2.le)⟩,
           ⟨euc4SndCLM (F_in z), mem_closedBall_zero_iff.mpr hF_v_le1⟩)
        have hpimg_eq : M_opp.disc.extMap (F_in z) = M_opp.disc.framing p_img := by
          rw [← M_opp.disc.extMap_eq p_img]
          exact congrArg M_opp.disc.extMap (r2b_09d1a_euc2Prod_fst_snd (F_in z)).symm
        rw [hpimg_eq]
        exact Set.disjoint_left.mp hCor_disj ⟨p_img, ⟨hF_u.1, hF_u.2, hF_v_th⟩, rfl⟩
      · push Not at h25
        by_cases h29 : ‖euc4FstCLM z‖ ≤ 29 / 32
        · rw [hFloc_in z (by linarith only [h29])]
          dsimp only [F_in]
          rw [r2b_09c_Fin_eq_A_par_shrink isB sgn_y sgn r_near c_Lam φ o_y ρ_y τ s c₀ δ_t σ_tiny ε_t1 h25.le]
          set q_C : Euc4 := euc2ProdToEuc4
            (swarmPuncDiskDiffeo2D.toEquiv.symm (childA_H2D r_near c_Lam φ (euc4FstCLM z)),
             WithLp.toLp 2 ![8 * τ, 8 * s] +
               childA_sigmaProf σ_tiny 1 ‖euc4FstCLM z‖ • r2b_09b_wInOff ε_t1 sgn (euc4SndCLM z))
          have hqC_fst : ‖euc4FstCLM q_C‖ = childA_rhoRad r_near c_Lam ‖euc4FstCLM z‖ := by
            dsimp only [q_C]; rw [r2b_09d1a_fst_euc2Prod]
            have h1 : ‖swarmPuncDiskDiffeo2D.toEquiv (swarmPuncDiskDiffeo2D.toEquiv.symm
                (childA_H2D r_near c_Lam φ (euc4FstCLM z)))‖ = ‖childA_H2D r_near c_Lam φ (euc4FstCLM z)‖ := by
              rw [swarmPuncDiskDiffeo2D.toEquiv.apply_symm_apply]
            rw [norm_swarmPuncDiskDiffeo2D] at h1
            rw [h1, norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith only [h29])]
          have hqC_gt : r_near < ‖euc4FstCLM q_C‖ := by
            rw [hqC_fst]
            exact (childA_rhoRad_at_19_32 r_near c_Lam).symm.trans_lt
              (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m hx19)
          have hqC_le : ‖euc4FstCLM q_C‖ ≤ 1 - c_Lam / 64 := by
            rw [hqC_fst]
            have h1 := (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m).monotone h29
            rw [childA_rhoRad_eq_lam (r := 29 / 32) (by norm_num) (by norm_num),
              childA_lam_linear (c_Lam := c_Lam) (r := 29 / 32) (by norm_num)] at h1
            linarith only [h1, hcLam_pos]
          have hσb := childA_sigmaProf_bounds hσ0 hσ1 ‖euc4FstCLM z‖
          have hwC := hwC_bounds (lt_of_lt_of_le hσ0 hσb.1) hσb.2 hzKH.2
          have hqC_snd : euc4SndCLM q_C = WithLp.toLp 2 ![8 * τ, 8 * s] +
              childA_sigmaProf σ_tiny 1 ‖euc4FstCLM z‖ • r2b_09b_wInOff ε_t1 sgn (euc4SndCLM z) := by
            dsimp only [q_C]; exact r2b_09d1a_snd_euc2Prod _ _
          have hcol : M_opp.disc.extMap (childA_A_par sgn_y o_y ρ_y q_C) = (G.C y_opp).disc.extMap q_C :=
            r2b_09c_C_opp_extMap_eq_M_opp_A_par sep G y (q := q_C)
              (hrn_b.1.trans hqC_gt.le) (by linarith only [hqC_le, hcLam_pos])
              (by rw [hqC_snd]; linarith only [hwC.1])
          rw [hcol]
          exact Spec.hCompactSlab_clear_body x j q_C hqC_gt hqC_le
            (by rw [hqC_snd]; exact hwC.1)
            (by rw [hqC_snd]; exact lt_of_le_of_lt hwC.2 hδτ_gt)
        · push Not at h29
          rw [hFloc_out z h29]
          dsimp only [F_out]
          have hQb := B.hQ_bounds z h29.le hzKH.1 hzKH.2
          have hcol : M_opp.disc.extMap (childA_A_par sgn_y o_y ρ_y (Q z)) = (G.C y_opp).disc.extMap (Q z) :=
            r2b_09c_C_opp_extMap_eq_M_opp_A_par sep G y (q := Q z)
              (hrn_b.1.trans hQb.1.le) hQb.2.1.le (by linarith only [hQb.2.2.1])
          rw [hcol]
          by_cases h59 : 59 / 64 ≤ ‖euc4FstCLM z‖
          · exact Spec.hEntryImg_clear_body x j z h59 hx1 hzKH.2
          · have hQ_le : ‖euc4FstCLM (Q z)‖ ≤ 1 - c_Lam / 64 :=
              (hQb.2.2.2.2 hx1).2 (le_of_not_ge h59)
            have hτ_slab : |(euc4SndCLM (Q z)) 0 - 8 * τ| < δ_τ := by
              have hdiff1 : |(euc4SndCLM (Q z)) 0 - (childA_wIn τ s ε_t1 sgn (euc4SndCLM z)) 0| <
                  (δ_τ - 8 * ε_t1) / 2 := by
                have h1 : ‖euc4SndCLM (Q z) - childA_wIn τ s ε_t1 sgn (euc4SndCLM z)‖ < (δ_τ - 8 * ε_t1) / 2 := by
                  have h2 := hQb.2.2.2.1
                  have h3 : ‖euc4SndCLM (Q z - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z)‖ ≤
                      ‖Q z - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z‖ := by
                    have hsq : ‖Q z - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z‖ ^ 2 =
                        ‖euc4FstCLM (Q z - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z)‖ ^ 2 +
                        ‖euc4SndCLM (Q z - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z)‖ ^ 2 := by
                      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
                        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
                      simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
                        euc4ToEuc2Prod, mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
                      ring
                    nlinarith only [hsq, norm_nonneg (Q z - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z),
                      norm_nonneg (euc4SndCLM (Q z - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z)),
                      sq_nonneg ‖euc4FstCLM (Q z - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z)‖]
                  rw [map_sub] at h3
                  have hPs : euc4SndCLM (r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z) =
                      childA_wIn τ s ε_t1 sgn (euc4SndCLM z) := r2b_09d1a_snd_euc2Prod _ _
                  rw [hPs] at h3
                  exact h3.trans_lt h2
                have h0 : |(euc4SndCLM (Q z) - childA_wIn τ s ε_t1 sgn (euc4SndCLM z)) 0| ≤
                    ‖euc4SndCLM (Q z) - childA_wIn τ s ε_t1 sgn (euc4SndCLM z)‖ :=
                  Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
                exact h0.trans_lt h1
              have hdiff2 : |(childA_wIn τ s ε_t1 sgn (euc4SndCLM z)) 0 - 8 * τ| ≤ 8 * ε_t1 := by
                rw [childA_wIn_apply0]
                have heq : 8 * (τ + ε_t1 * (if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
                    else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1))) - 8 * τ =
                    8 * ε_t1 * (if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
                      else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)) := by ring
                rw [heq, abs_mul, abs_of_pos (by have := hp.hεt1_pos; linarith only [this] : 0 < 8 * ε_t1)]
                have h1 : |if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
                    else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)| ≤ 1 := by
                  split_ifs <;> simpa [abs_neg] using Real.abs_sin_le_one _
                nlinarith only [h1, hp.hεt1_pos]
              have htri := abs_add_le
                ((euc4SndCLM (Q z)) 0 - (childA_wIn τ s ε_t1 sgn (euc4SndCLM z)) 0)
                ((childA_wIn τ s ε_t1 sgn (euc4SndCLM z)) 0 - 8 * τ)
              rw [sub_add_sub_cancel] at htri
              linarith only [htri, hdiff1, hdiff2, hδτ_gt]
            exact Spec.hCompactSlab_clear_body x j (Q z) hQb.1 hQ_le hQb.2.2.1 hτ_slab
  }⟩

end SpecV3AndModelTaper

#print axioms Poincare4DModern.Core.r2b_09d1a_childA_modelTaper_of_specV3

end Poincare4DModern.Core
