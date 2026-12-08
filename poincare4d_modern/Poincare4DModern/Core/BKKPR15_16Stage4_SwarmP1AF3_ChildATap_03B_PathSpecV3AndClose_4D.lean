import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildATap_03B1_PathSpecV3Core4D

/-!
# Frontier #3 `Sub2.5` `ChildA` Taper — Module 03B: Obstruction-20/21-Free Bumped & Wide Case-A Path Spec (`k = 0`)
(`BKKPR15_16Stage4_SwarmP1AF3_ChildATap_03B_PathSpecV3AndClose_4D`)

Defines `ChildATapBumpedPathSpecV3 Body` (exact bumped & wide Case-A twin of `ChildATapPathSpecV3`
matching `cdxUltra25_bumpedPinchedA` / `cdxUltra25_widePinchedA` via `childATap_fixedBandOppTransition`,
with ZERO Obstruction-20 vertical slab and ZERO Obstruction-21 universal `∀ q` outer-gap predicate)
and exports unconditional `k = 0` closures into literal `Extra05ESub25ChildAData Body` and
`CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA j)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ChildATapBumpedPathSpecV3Gen

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

/-- **Obstruction-20/21-Free Bumped & Wide Case-A Normal-Shrink-First Spec (`ChildATapBumpedPathSpecV3`)**:
Directly accepts `cdxUltra25_bumpedPinchedA` and `cdxUltra25_widePinchedA` with ZERO vertical `τ`-slab
and ZERO universal `∀ q` outer radial-gap predicate. -/
structure ChildATapBumpedPathSpecV3 (Body : Extra05ESub25BodyData G) where
  hCaseA : ∀ x (j : Fin (Body.branch x).genus), ((Body.branch x).target j).2.1.isRight = false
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
  useWide : ∀ x, Fin (Body.branch x).genus → Bool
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
  hbA_bumped_shell : ∀ x j (q : attachingRegion),
    let y := (Body.branch x).target j
    let t := s2bParBranchTorusIdx y
    ((Body.branch x).bA j).map q =
      (S1.t t.1).torusMap t.2.1
        (if useWide x j then
          cdxUltra25_widePinchedA (τ_star x j) (φ_star x j) (s_star x j)
            (ε_s x j) (ε_t0 x j) (ε_t1 x j) (sgn x j) (torusBasisAMap q)
         else
          cdxUltra25_bumpedPinchedA (τ_star x j) (φ_star x j) (s_star x j)
            (ε_s x j) (ε_t0 x j) (ε_t1 x j) (sgn x j) (torusBasisAMap q))
  r_near : ∀ x, Fin (Body.branch x).genus → ℝ
  c_bound : ∀ x, Fin (Body.branch x).genus → ℝ
  c₀ : ∀ x, Fin (Body.branch x).genus → ℝ
  δ_t_max : ∀ x, Fin (Body.branch x).genus → ℝ
  hr_near_bounds : ∀ x j,
    let y := (Body.branch x).target j
    max (G.r_col (s2bOppBranch y)) (3 / 4 : ℝ) ≤ r_near x j ∧ r_near x j < 1
  hc_bounds : ∀ x j,
    0 < c₀ x j ∧ c₀ x j < c_bound x j ∧ c_bound x j ≤ 3 / 4 ∧ 0 < δ_t_max x j ∧ δ_t_max x j ≤ 1 / 4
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
  hV0_lt_c0 : ∀ x j,
    let y := (Body.branch x).target j
    let t := s2bParBranchTorusIdx y
    S1.parTorusRho t.1 t.2.1 t.2.2 * (8 * τ_star x j) < c₀ x j
  cb : ∀ x j, ChildATapCollarBounds (childATap_fixedBandOppTransition tr_opp ((Body.branch x).target j))
  c_Lam : ∀ x, Fin (Body.branch x).genus → ℝ
  hcLam_pos : ∀ x j, 0 < c_Lam x j
  hcLam_inj : ∀ x j, c_Lam x j ≤ 1 / (16 * (1 + (cb x j).M_H / (cb x j).a_min) ^ 2)
  hcLam_rn : ∀ x j, c_Lam x j ≤ 1 - r_near x j
  hCollarSmall : ∀ x j,
    ε_s x j + 4 * ε_t0 x j ≤ (cb x j).δ_H ∧
    (cb x j).M_H * (ε_s x j + 4 * ε_t0 x j) ≤ c_Lam x j / 64
  σ_max : ∀ x, Fin (Body.branch x).genus → ℝ
  hσmax_pos : ∀ x j, 0 < σ_max x j
  hActualQOut_clear_body : ∀ x j (z : Euc4) (σ_tiny : ℝ),
    0 < σ_tiny → σ_tiny ≤ σ_max x j →
    29 / 32 < ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ < 1 → ‖euc4SndCLM z‖ ≤ 1 →
    let y := (Body.branch x).target j
    let y_opp := s2bOppBranch y
    let Z_body : Set M := ⋃ w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch w).bodyEnv
    (G.C y_opp).disc.extMap
      (childATap_Q_out (tr_opp y) (τ_star x j) (φ_star x j) (s_star x j)
        (ε_s x j) (ε_t0 x j) (ε_t1 x j) (sgn x j) σ_tiny (c_Lam x j) z) ∉ Z_body
  hCorridorAlign : ∀ x j (δ_t : ℝ), 0 < δ_t → δ_t < δ_t_max x j →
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
    let Z_body : Set M := ⋃ w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch w).bodyEnv
    ∃ r_cor_hi δ_cor : ℝ,
      1 - c_Lam x j / 32 ≤ r_cor_hi ∧
      r_cor_hi < 1 ∧
      0 < δ_cor ∧
      Disjoint
        (M_opp.disc.framing '' {p : StandardHandle |
          r_near x j < ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_cor_hi ∧
          (p.2 : Euc 2) ∈ Metric.thickening δ_cor (r2bChildACCurve2D isB v0_s v1_s (c₀ x j) δ_t)})
        Z_body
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

/-- Exact fixed-band projection `ChildATapBumpedPathSpecV3 → ChildATapPathSpecV3`. -/
def ChildATapBumpedPathSpecV3.toChildATapPathSpecV3
    {Body : Extra05ESub25BodyData G} (B : ChildATapBumpedPathSpecV3 Body) :
    ChildATapPathSpecV3 Body where
  toBase := {
    hBody_union_cl := B.hBody_union_cl
    V_inj := B.V_inj, hVinj_open := B.hVinj_open, hMod_Vinj := B.hMod_Vinj
    hVinj_dom := B.hVinj_dom, hVinj_inj := B.hVinj_inj
    tr_opp := childATap_fixedBandOppTransition B.tr_opp
    τ_star := B.τ_star, φ_star := B.φ_star, s_star := B.s_star
    ε_s := B.ε_s, ε_t0 := B.ε_t0, ε_t1 := B.ε_t1, sgn := B.sgn
    hp_params := B.hp_params, hτ_pos := B.hτ_pos, hτ_tight := B.hτ_tight
    hφ_tight := B.hφ_tight, hs_tight := B.hs_tight
    hbA_shell := fun x j q => by
      have hA := B.hCaseA x j; have hb := B.hbA_bumped_shell x j q
      dsimp only at hb ⊢; rw [hA]
      cases hw : B.useWide x j <;> simp only [hw, ↓reduceIte, Bool.false_eq_true] at hb
      · exact hb.trans (congrArg _ (cdxUltra25_bumpedPinchedA_basisA_eq (B.hp_params x j) (B.sgn x j) q))
      · exact hb.trans (congrArg _ (cdxUltra25_widePinchedA_basisA_eq (B.hp_params x j) (B.sgn x j) q))
    r_near := B.r_near, c_bound := B.c_bound, c₀ := B.c₀, δ_t_max := B.δ_t_max
    hr_near_bounds := B.hr_near_bounds
    hc_bounds := fun x j => by
      have h := B.hc_bounds x j; have hA := B.hCaseA x j
      dsimp only; rw [hA]; simp only [Bool.false_eq_true, ↓reduceIte]; exact h
    hNear_clear_inner := B.hNear_clear_inner, hV0_lt_c0 := B.hV0_lt_c0 }
  cb := B.cb
  c_Lam := B.c_Lam
  hcLam_pos := B.hcLam_pos
  hcLam_inj := B.hcLam_inj
  hcLam_rn := B.hcLam_rn
  hCollarSmall := B.hCollarSmall
  σ_max := B.σ_max
  hσmax_pos := B.hσmax_pos
  hActualQOut_clear_body := fun x j z σ_tiny hσ0 hσm hz1 hz2 hz3 => by
    have hq_eq : childATap_Q_out (childATap_fixedBandOppTransition B.tr_opp ((Body.branch x).target j))
        (B.τ_star x j) (B.φ_star x j) (B.s_star x j) (B.ε_s x j) (B.ε_t0 x j) (B.ε_t1 x j)
        (B.sgn x j) σ_tiny (B.c_Lam x j) z =
        childATap_Q_out (B.tr_opp ((Body.branch x).target j))
          (B.τ_star x j) (B.φ_star x j) (B.s_star x j) (B.ε_s x j) (B.ε_t0 x j) (B.ε_t1 x j)
          (B.sgn x j) σ_tiny (B.c_Lam x j) z := by
      generalize (Body.branch x).target j = y
      rcases y with ⟨k, ⟨j' | j', hp⟩⟩ <;> rfl
    dsimp only; rw [hq_eq]
    exact B.hActualQOut_clear_body x j z σ_tiny hσ0 hσm hz1 hz2 hz3
  hCorridorAlign := B.hCorridorAlign
  hParRoom := B.hParRoom

end ChildATapBumpedPathSpecV3Gen

section ChildATapBumpedPathSpecV3Close

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- **Unconditional `k = 0` Bumped & Wide Case-A `ChildA` Closure (`ChildATapBumpedPathSpecV3`)**. -/
theorem childATap_bumpedPathSpecV3_sub25_childA_uncond
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_clear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (Body : Extra05ESub25BodyData G)
    (B : ChildATapBumpedPathSpecV3 Body) :
    Nonempty (Extra05ESub25ChildAData Body) :=
  childATap_v3PathSpec_sub25_childA_uncond Qv hLift hFull outCaps probe hε hεA S1 hS1_clear
    sep G Body B.toChildATapPathSpecV3

/-- Direct core-entry `ChildA` export on any selected wide body `D` carrying `ChildATapBumpedPathSpecV3 D.Body`. -/
theorem childATap_bumpedPathSpecV3_wideCoreEntry_uncond
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_clear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}
    (D : CdxUltra25SelectedWideBodyData Sel)
    (B : ChildATapBumpedPathSpecV3 D.Body) :
    ∀ x (j : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA j) :=
  childATap_v3PathSpec_wideCoreEntry_uncond Qv hLift hFull outCaps probe hε hεA S1 hS1_clear
    sep D B.toChildATapPathSpecV3

end ChildATapBumpedPathSpecV3Close

#print axioms Poincare4DModern.Core.childATap_bumpedPathSpecV3_sub25_childA_uncond
#print axioms Poincare4DModern.Core.childATap_bumpedPathSpecV3_wideCoreEntry_uncond

end Poincare4DModern.Core
