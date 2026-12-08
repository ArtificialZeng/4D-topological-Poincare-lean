import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EntryCutoff4D

/-! Geometric clearance requirements for the four zones of the R2B longitude taper. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Base data and the bounded middle band used before entering the outer collar. -/
structure CdxAstra25TaperInputs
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
  toV1 : R2BSub25ChildAShellSpec Body
  r_cor_hi : ∀ x, Fin (Body.branch x).genus → ℝ
  hr_cor_hi : ∀ x j, toV1.r_near x j < r_cor_hi x j ∧ r_cor_hi x j < 1
  δ_τ : ∀ x, Fin (Body.branch x).genus → ℝ
  hδτ_gt : ∀ x j, 8 * toV1.ε_t1 x j < δ_τ x j
  entryBundle : ∀ x j,
    let y := (Body.branch x).target j
    R2BChildAEntryBundle (toV1.tr_opp y)
      (toV1.τ_star x j) (toV1.φ_star x j) (toV1.s_star x j)
      (toV1.ε_s x j) (toV1.ε_t0 x j) (toV1.ε_t1 x j) (toV1.sgn x j)
      (toV1.r_near x j) (r_cor_hi x j) ((δ_τ x j - 8 * toV1.ε_t1 x j) / 2)
  hParRoom : ∀ x j,
    let y := (Body.branch x).target j
    let t_y := s2bParBranchTorusIdx y
    let isB := y.2.1.isRight
    let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
    let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
    let sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
    let o_y : ℝ := if isB then 8 * α_y else -(8 * α_y)
    let v1_s : ℝ := o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * toV1.s_star x j)
    (∀ w : Euc 2, ‖w‖ < 15 / 16 →
      ‖(WithLp.toLp 2 ![ρ_y * w 0, o_y + (if sgn_y then -ρ_y else ρ_y) * w 1] : Euc 2)‖ ≤ toV1.c_bound x j) ∧
    (isB = false → ∀ w : Euc 2, ‖w‖ < 15 / 16 →
      o_y + (if sgn_y then -ρ_y else ρ_y) * w 1 < 0) ∧
    (toV1.c₀ x j ^ 2 + max (v1_s ^ 2) (toV1.δ_t_max x j ^ 2) < toV1.c_bound x j ^ 2)
  hCorridor_uniform : ∀ x j (δ_t : ℝ), 0 < δ_t → δ_t < toV1.δ_t_max x j →
    let y := (Body.branch x).target j
    let t_y := s2bParBranchTorusIdx y
    let l_y := r2bChildATargetLabel sep y
    let isB := y.2.1.isRight
    let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
    let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
    let sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
    let o_y : ℝ := if isB then 8 * α_y else -(8 * α_y)
    let v0_s : ℝ := ρ_y * (8 * toV1.τ_star x j)
    let v1_s : ℝ := o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * toV1.s_star x j)
    let M_opp := r2bChildAMOppCap sep l_y isB
    let Z_body : Set M := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv
    ∃ δ_cor : ℝ, 0 < δ_cor ∧
      Disjoint
        (M_opp.disc.framing '' {p : StandardHandle |
          toV1.r_near x j < ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_cor_hi x j ∧
          (p.2 : Euc 2) ∈ Metric.thickening δ_cor (r2bChildACCurve2D isB v0_s v1_s (toV1.c₀ x j) δ_t)})
        Z_body
  hMiddle_clear_body : ∀ x j (q : Euc4),
    let y := (Body.branch x).target j
    let Z_body : Set M := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv
    toV1.r_near x j < ‖euc4FstCLM q‖ →
    ‖euc4FstCLM q‖ ≤ 1 - (entryBundle x j).c_Lam / 64 →
    ‖euc4SndCLM q‖ < 15 / 16 →
    |(euc4SndCLM q) 0 - 8 * toV1.τ_star x j| < δ_τ x j →
    (G.C (s2bOppBranch y)).disc.extMap q ∉ Z_body

/-- R2B taper inputs whose prescribed open straightened entry clears the body. -/
structure CdxAstra25TaperSpec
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
    (Body : Extra05ESub25BodyData G) extends CdxAstra25TaperInputs Body where
  hEntry_clear_body : ∀ x j (z : Euc4),
    let y := (Body.branch x).target j
    let Q := r2b_09b_straightEntryMap (toV1.tr_opp y)
      (toV1.τ_star x j) (toV1.φ_star x j) (toV1.s_star x j)
      (toV1.ε_s x j) (toV1.ε_t0 x j) (toV1.ε_t1 x j) (toV1.sgn x j) (entryBundle x j).c_Lam
    let Z_body : Set M := ⋃ b : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch b).bodyEnv
    29 / 32 < ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ < 1 → ‖euc4SndCLM z‖ ≤ 1 →
    (G.C (s2bOppBranch y)).disc.extMap (Q z) ∉ Z_body

#print axioms CdxAstra25TaperInputs
#print axioms CdxAstra25TaperSpec
end Poincare4DModern.Core
