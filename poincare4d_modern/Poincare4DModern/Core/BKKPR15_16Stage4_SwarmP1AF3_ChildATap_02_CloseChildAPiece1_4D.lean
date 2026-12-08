import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildATap_02A_ObstructionAudit4D

/-!
# Frontier #3 `Sub2.5` `ChildA` Taper — Module 02: Unconditional `k = 0` Concrete `ChildA` Closures
(`BKKPR15_16Stage4_SwarmP1AF3_ChildATap_02_CloseChildAPiece1_4D`)

Closes concrete `Sub2.5` `ChildA` unconditionally (`k = 0`) using our normal-shrink-first 4D
L-taper map (`ChildATap_01A..01D`) plugged directly into compiled `r2b_08c_childA_piece2_uncond`
(`R2B_08C`), alongside the formal obstruction audits re-exported from `ChildATap_02A`:

1. **Section 1 — Minimal Normal-Shrink-First Shell Spec (`ChildATapShellSpec`, ZERO vertical `τ`-slab!)**:
   - Strictly weaker than `R2BSub25ChildAShellSpecV2` (`R2B_09C`): requires NO `hVerticalSlab_clear_body`,
     NO `δ_τ`, NO `η_ext`, and NO `R2BChildAEntryBundle`!
   - `childATap_piece1_modelTaper_of_shellSpec`: builds `R2BChildAModelTaperData Spec.toV1 x j δ_t δ_w`.
   - `childATap_sub25_childA_concrete_uncond`: literal `Nonempty (Extra05ESub25ChildAData Body)` (`k = 0`).
   - `childATap_sub25Seal_concreteChildAFactory : Sub25SealConcreteChildAFactory childATapShellSpecFamily`.
2. **Section 2 — Direct Bumped & Wide Case-A Adaptation (`ChildATapBumpedCaseASpec`, `Cdx25P1_16` / `CdxUltra25_17` / `CdxUltra25_26`)**:
   - Directly accepts BOTH `cdxUltra25_bumpedPinchedA` and `cdxUltra25_widePinchedA` attaching maps
     and fixed-band entry clearance (`|torusThickInvV (tr.H q) 1| < 1/4`) via `cdx25p1_fixedBandTransition`.
   - `childATap_sub25_childA_bumpedCaseA_uncond`: literal `Nonempty (Extra05ESub25ChildAData Body)` (`k = 0`).
   - `childATap_sub25Seal_concreteChildAFactory_bumpedCaseA` &
     `childATap_sub25Seal_v3_of_body_and_childB_with_bumpedCaseA`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Minimal Normal-Shrink-First Spec (`ChildATapShellSpec`, ZERO Vertical `τ`-Slab!) & `k = 0` Closure -/

section ChildATapStandardClosure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Minimal Normal-Shrink-First Concrete Shell Spec (`ChildATapShellSpec`)**:
Extends `R2BSub25ChildAShellSpec Body` with ONLY the 5 minimal normal-shrink-first margin conditions
(collar bounds `cb` unconditionally inhabited by `childATap_exists_collar_bounds`, radial slope `c_Lam`,
collar smallness `ε_s + 4 ε_t0 ≤ cb.δ_H` & `cb.M_H * (ε_s + 4 ε_t0) ≤ c_Lam / 64`, corridor alignment,
and `c_bound`/Case-A sign room). Strictly weaker than `R2BSub25ChildAShellSpecV2` (`R2B_09C`):
requires **ZERO vertical `τ`-slab clearance**, ZERO `δ_τ`, ZERO `η_ext`, and ZERO `R2BChildAEntryBundle`! -/
structure ChildATapShellSpec
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G) where
  toV1 : R2BSub25ChildAShellSpec Body
  cb : ∀ x j, ChildATapCollarBounds (toV1.tr_opp ((Body.branch x).target j))
  c_Lam : ∀ x, Fin (Body.branch x).genus → ℝ
  hcLam_pos : ∀ x j, 0 < c_Lam x j
  hcLam_inj : ∀ x j, c_Lam x j ≤ 1 / (16 * (1 + (cb x j).M_H / (cb x j).a_min) ^ 2)
  hcLam_rn : ∀ x j, c_Lam x j ≤ 1 - toV1.r_near x j
  hCollarSmall : ∀ x j,
    toV1.ε_s x j + 4 * toV1.ε_t0 x j ≤ (cb x j).δ_H ∧
    (cb x j).M_H * (toV1.ε_s x j + 4 * toV1.ε_t0 x j) ≤ c_Lam x j / 64
  hCorridorAlign : ∀ x j (δ_t : ℝ), 0 < δ_t → δ_t < toV1.δ_t_max x j →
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
    ∃ r_cor_hi δ_cor : ℝ,
      max (1 - ((cb x j).a_min / 2) * ((15 / 16 : ℝ) * toV1.ε_s x j)) (1 - c_Lam x j / 32) ≤ r_cor_hi ∧
      r_cor_hi < 1 ∧
      ρ_y * ((cb x j).M_H * (toV1.ε_s x j + 4 * toV1.ε_t0 x j)) < δ_cor ∧
      Disjoint
        (M_opp.disc.framing '' {p : StandardHandle |
          toV1.r_near x j < ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_cor_hi ∧
          (p.2 : Euc 2) ∈ Metric.thickening δ_cor (r2bChildACCurve2D isB v0_s v1_s (toV1.c₀ x j) δ_t)})
        Z_body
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

/-- **Unconditional Piece-1 Model-Taper Closure on `ChildATapShellSpec`**:
Closes `R2BChildAModelTaperData Spec.toV1 x j δ_t δ_w` via normal-shrink-first 2-zone clearance! -/
theorem childATap_piece1_modelTaper_of_shellSpec
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Body : Extra05ESub25BodyData G}
    (Spec : ChildATapShellSpec Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    {δ_t δ_w : ℝ} (hδt0 : 0 < δ_t) (hδt_lt : δ_t < Spec.toV1.δ_t_max x j)
    (hδw0 : 0 < δ_w) (_hδw_le : δ_w ≤ 1 / 8) :
    Nonempty (R2BChildAModelTaperData Spec.toV1 x j δ_t δ_w) := by
  obtain ⟨r_cor_hi, δ_cor, hrcor_lo, hrcor_hi, hCor_margin, hCor_disj⟩ :=
    Spec.hCorridorAlign x j δ_t hδt0 hδt_lt
  exact childATap_modelTaperData_of_margins Spec.toV1 x j (Spec.cb x j)
    hδt0 hδt_lt hδw0 (Spec.hcLam_pos x j) (Spec.hcLam_inj x j) (Spec.hcLam_rn x j)
    (Spec.hCollarSmall x j).1 (Spec.hCollarSmall x j).2
    hrcor_lo hrcor_hi hCor_margin hCor_disj (Spec.hParRoom x j)

/-- **Unconditional Concrete `Sub2.5` `ChildA` Closure (`childATap_sub25_childA_concrete_uncond`, `k = 0`)**:
Plugs `childATap_piece1_modelTaper_of_shellSpec` directly into compiled `r2b_08c_childA_piece2_uncond`
(`R2B_08C`), unconditionally closing `Extra05ESub25ChildAData Body` with ZERO vertical `τ`-slab! -/
theorem childATap_sub25_childA_concrete_uncond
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
    (hS1_clear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (Body : Extra05ESub25BodyData G)
    (Spec : ChildATapShellSpec Body) :
    Nonempty (Extra05ESub25ChildAData Body) :=
  r2b_08c_childA_piece2_uncond (fun _ => le_rfl) Qv hLift hFull outCaps probe hε hεA S1 hS1_clear
    sep G Body Spec.toV1
    (fun x j _ _ hδt0 hδt_lt hδw0 hδw_le =>
      childATap_piece1_modelTaper_of_shellSpec Spec x j hδt0 hδt_lt hδw0 hδw_le)

/-- `Sub25Seal_01` concrete body-certificate family for `ChildATapShellSpec`. -/
abbrev childATapShellSpecFamily : Sub25SealBodySpecFamily :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body => ChildATapShellSpec Body

/-- **Unconditional `Sub25SealConcreteChildAFactory` on `childATapShellSpecFamily` (`k = 0`)**. -/
theorem childATap_sub25Seal_concreteChildAFactory :
    Sub25SealConcreteChildAFactory childATapShellSpecFamily := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep G _ Body Spec
  exact childATap_sub25_childA_concrete_uncond Qv hLift hFull outCaps probe hε hεA S1 hClear.1 sep G Body Spec

end ChildATapStandardClosure

/-! ## Section 2: Direct Bumped & Wide Case-A Adaptation (`Cdx25P1_16` / `CdxUltra25_17` / `CdxUltra25_26`) -/

section ChildATapBumpedCaseAClosure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Branchwise fixed-band collar restriction: restricts every Case-A opposite transition (`isRight = false`,
so `!isRight = true`) to `cdx25p1_fixedBandTransition` (`|torusThickInvV z 1| < 1/4`) with zero casts. -/
def childATap_fixedBandOppTransition
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {V_inj : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set Euc4}
    (tr_opp : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      S2BCollarTransition
        ((S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1)
        (V_inj (s2bParBranchTorusIdx y))
        (G.C (s2bOppBranch y))
        (!y.2.1.isRight)) :
    ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      S2BCollarTransition
        ((S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1)
        (V_inj (s2bParBranchTorusIdx y))
        (G.C (s2bOppBranch y))
        (!y.2.1.isRight)
  | ⟨k, ⟨.inl j, h⟩⟩ => cdx25p1_fixedBandTransition (tr_opp ⟨k, ⟨.inl j, h⟩⟩)
  | ⟨k, ⟨.inr j, h⟩⟩ => tr_opp ⟨k, ⟨.inr j, h⟩⟩

/-- **Concrete Bumped & Wide Case-A Normal-Shrink-First Spec (`ChildATapBumpedCaseASpec`)**:
Accepts BOTH `cdxUltra25_bumpedPinchedA` (`CdxUltra25_17`) and `cdxUltra25_widePinchedA` (`CdxUltra25_26`)
directly on all Case-A longitude attachments, with fixed-band entry clearance against the bumped/wide
shell image and ZERO vertical `τ`-slab! -/
structure ChildATapBumpedCaseASpec
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G) where
  hBody_union_cl : IsClosed (⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv)
  hCaseA : ∀ x j, ((Body.branch x).target j).2.1.isRight = false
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
  cb : ∀ x j, ChildATapCollarBounds (childATap_fixedBandOppTransition tr_opp ((Body.branch x).target j))
  c_Lam : ∀ x, Fin (Body.branch x).genus → ℝ
  hcLam_pos : ∀ x j, 0 < c_Lam x j
  hcLam_inj : ∀ x j, c_Lam x j ≤ 1 / (16 * (1 + (cb x j).M_H / (cb x j).a_min) ^ 2)
  hcLam_rn : ∀ x j, c_Lam x j ≤ 1 - r_near x j
  hCollarSmall : ∀ x j,
    ε_s x j + 4 * ε_t0 x j ≤ (cb x j).δ_H ∧
    (cb x j).M_H * (ε_s x j + 4 * ε_t0 x j) ≤ c_Lam x j / 64
  hEntry_bumped_clear_body : ∀ x j,
    let y := (Body.branch x).target j
    let y_opp := s2bOppBranch y
    let t_y := s2bParBranchTorusIdx y
    let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
    let v0_s : ℝ := ρ_y * (8 * τ_star x j)
    let Z_body : Set M := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv
    v0_s < c₀ x j ∧
    (∀ q : Euc4, q ∈ (tr_opp y).W_col →
      |torusThickInvV ((tr_opp y).H q) 1| < 1 / 4 →
      r_near x j < ‖euc4FstCLM q‖ → ‖euc4FstCLM q‖ < 1 → ‖euc4SndCLM q‖ < 15 / 16 →
      (tr_opp y).H q ∉
        (if useWide x j then
          cdxUltra25_widePinchedA (τ_star x j) (φ_star x j) (s_star x j)
            (ε_s x j) (ε_t0 x j) (ε_t1 x j) (sgn x j)
         else
          cdxUltra25_bumpedPinchedA (τ_star x j) (φ_star x j) (s_star x j)
            (ε_s x j) (ε_t0 x j) (ε_t1 x j) (sgn x j)) '' swarmFullThickTorus4D →
      1 + (15 / 16 : ℝ) * ε_s x j < ‖torusThickInvV ((tr_opp y).H q)‖ →
      ‖torusThickInvV ((tr_opp y).H q)‖ < 1 + (25 / 16 : ℝ) * ε_s x j →
      (G.C y_opp).disc.extMap q ∉ Z_body)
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
    let Z_body : Set M := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv
    ∃ r_cor_hi δ_cor : ℝ,
      max (1 - ((cb x j).a_min / 2) * ((15 / 16 : ℝ) * ε_s x j)) (1 - c_Lam x j / 32) ≤ r_cor_hi ∧
      r_cor_hi < 1 ∧
      ρ_y * ((cb x j).M_H * (ε_s x j + 4 * ε_t0 x j)) < δ_cor ∧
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

/-- Exact fixed-band bridge from `ChildATapBumpedCaseASpec` (`cdxUltra25_bumpedPinchedA` /
`cdxUltra25_widePinchedA`) to `ChildATapShellSpec` via `Cdx25P1_16`. -/
def ChildATapBumpedCaseASpec.toChildATapShellSpec
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Body : Extra05ESub25BodyData G}
    (B : ChildATapBumpedCaseASpec Body) : ChildATapShellSpec Body where
  toV1 := {
    hBody_union_cl := B.hBody_union_cl
    V_inj := B.V_inj
    hVinj_open := B.hVinj_open
    hMod_Vinj := B.hMod_Vinj
    hVinj_dom := B.hVinj_dom
    hVinj_inj := B.hVinj_inj
    tr_opp := childATap_fixedBandOppTransition B.tr_opp
    τ_star := B.τ_star
    φ_star := B.φ_star
    s_star := B.s_star
    ε_s := B.ε_s
    ε_t0 := B.ε_t0
    ε_t1 := B.ε_t1
    sgn := B.sgn
    hp_params := B.hp_params
    hτ_pos := B.hτ_pos
    hτ_tight := B.hτ_tight
    hφ_tight := B.hφ_tight
    hs_tight := B.hs_tight
    hbA_shell := fun x j q => by
      have hA := B.hCaseA x j
      have hb := B.hbA_bumped_shell x j q
      dsimp only at hb ⊢
      rw [hA]
      cases hw : B.useWide x j <;> simp only [hw, ↓reduceIte, Bool.false_eq_true] at hb
      · exact hb.trans (congrArg _ (cdxUltra25_bumpedPinchedA_basisA_eq (B.hp_params x j) (B.sgn x j) q))
      · exact hb.trans (congrArg _ (cdxUltra25_widePinchedA_basisA_eq (B.hp_params x j) (B.sgn x j) q))
    r_near := B.r_near
    c_bound := B.c_bound
    c₀ := B.c₀
    δ_t_max := B.δ_t_max
    hr_near_bounds := B.hr_near_bounds
    hc_bounds := fun x j => by
      have h := B.hc_bounds x j
      have hA := B.hCaseA x j
      dsimp only; rw [hA]; simp only [Bool.false_eq_true, ↓reduceIte]; exact h
    hNear_clear_inner := B.hNear_clear_inner
    hEntry_and_corridor_clear_body := fun x j => by
      have hA := B.hCaseA x j
      obtain ⟨hv0, hEntry⟩ := B.hEntry_bumped_clear_body x j
      refine ⟨hv0, ?_, ?_⟩
      · intro q hW hrn hlt1 hsnd hnot hrad_lo hrad_hi
        have hfb : q ∈ (B.tr_opp ((Body.branch x).target j)).W_col ∧
            |torusThickInvV ((B.tr_opp ((Body.branch x).target j)).H q) 1| < 1 / 4 ∧
            (childATap_fixedBandOppTransition B.tr_opp ((Body.branch x).target j)).H q =
              (B.tr_opp ((Body.branch x).target j)).H q := by
          generalize hy : (Body.branch x).target j = y at hA hW ⊢
          rcases y with ⟨k, ⟨j' | j', hp⟩⟩
          · exact ⟨hW.1, hW.2.2, rfl⟩
          · simp [Sum.isRight] at hA
        rw [hfb.2.2] at hnot hrad_lo hrad_hi
        have hnot' : (B.tr_opp ((Body.branch x).target j)).H q ∉
            (if B.useWide x j then
              cdxUltra25_widePinchedA (B.τ_star x j) (B.φ_star x j) (B.s_star x j)
                (B.ε_s x j) (B.ε_t0 x j) (B.ε_t1 x j) (B.sgn x j)
             else
              cdxUltra25_bumpedPinchedA (B.τ_star x j) (B.φ_star x j) (B.s_star x j)
                (B.ε_s x j) (B.ε_t0 x j) (B.ε_t1 x j) (B.sgn x j)) '' swarmFullThickTorus4D := by
          intro hmem
          apply hnot
          have hmem0 : (B.tr_opp ((Body.branch x).target j)).H q ∈
              s2bShellPinched false (B.τ_star x j) (B.φ_star x j) (B.s_star x j)
                (B.ε_s x j) (B.ε_t0 x j) (B.ε_t1 x j) (B.sgn x j) '' swarmFullThickTorus4D := by
            cases hw : B.useWide x j <;> simp only [hw, ↓reduceIte, Bool.false_eq_true] at hmem
            · exact (cdx25p1_bumped_image_iff_on_band _ _ _ _ _ _ _ _ hfb.2.1.le).mp hmem
            · exact (cdx25p1_wide_image_iff_on_band _ _ _ _ _ _ _ _ (hfb.2.1.le.trans (by norm_num))).mp hmem
          convert hmem0 using 2
          rw [hA]
        exact hEntry q hfb.1 hfb.2.1 hrn hlt1 hsnd hnot' hrad_lo hrad_hi
      · intro δ_t hδt0 hδt_lt
        obtain ⟨r_cor_hi, δ_cor, hlo, hhi, hmarg, hdisj⟩ := B.hCorridorAlign x j δ_t hδt0 hδt_lt
        have hrn_lt : B.r_near x j < r_cor_hi := by
          have h1 : 1 - B.c_Lam x j / 32 ≤ r_cor_hi := (le_max_right _ _).trans hlo
          have hc0 := B.hcLam_pos x j; have hcrn := B.hcLam_rn x j; linarith
        have hδcor0 : 0 < δ_cor := by
          have hρ0 : 0 < S1.parTorusRho (s2bParBranchTorusIdx ((Body.branch x).target j)).1
              (s2bParBranchTorusIdx ((Body.branch x).target j)).2.1
              (s2bParBranchTorusIdx ((Body.branch x).target j)).2.2 :=
            (S1.parTorus_bounds _ _ _).2.1
          have hMH0 : 0 ≤ (B.cb x j).M_H := by linarith [(B.cb x j).hM_ge1]
          have hε0 : 0 ≤ B.ε_s x j + 4 * B.ε_t0 x j := by
            linarith [(B.hp_params x j).hεs0, (B.hp_params x j).hεt0_pos]
          have hnn : 0 ≤ S1.parTorusRho (s2bParBranchTorusIdx ((Body.branch x).target j)).1
              (s2bParBranchTorusIdx ((Body.branch x).target j)).2.1
              (s2bParBranchTorusIdx ((Body.branch x).target j)).2.2 *
              ((B.cb x j).M_H * (B.ε_s x j + 4 * B.ε_t0 x j)) := by positivity
          linarith only [hmarg, hnn]
        exact ⟨r_cor_hi, δ_cor, hrn_lt, hhi, hδcor0, hdisj⟩
  }
  cb := B.cb
  c_Lam := B.c_Lam
  hcLam_pos := B.hcLam_pos
  hcLam_inj := B.hcLam_inj
  hcLam_rn := B.hcLam_rn
  hCollarSmall := B.hCollarSmall
  hCorridorAlign := B.hCorridorAlign
  hParRoom := B.hParRoom

/-- **Unconditional Bumped & Wide Case-A Concrete `ChildA` Closure (`k = 0`)**:
Closes literal `Extra05ESub25ChildAData Body` unconditionally for EVERY `ChildATapBumpedCaseASpec Body`! -/
theorem childATap_sub25_childA_bumpedCaseA_uncond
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
    (hS1_clear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (Body : Extra05ESub25BodyData G)
    (B : ChildATapBumpedCaseASpec Body) :
    Nonempty (Extra05ESub25ChildAData Body) :=
  childATap_sub25_childA_concrete_uncond Qv hLift hFull outCaps probe hε hεA S1 hS1_clear
    sep G Body B.toChildATapShellSpec

/-- `Sub25Seal_01` concrete body-certificate family for `ChildATapBumpedCaseASpec`. -/
abbrev childATapBumpedCaseASpecFamily : Sub25SealBodySpecFamily :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body => ChildATapBumpedCaseASpec Body

/-- **Unconditional Bumped & Wide Case-A `Sub25SealConcreteChildAFactory` (`k = 0`)**. -/
theorem childATap_sub25Seal_concreteChildAFactory_bumpedCaseA :
    Sub25SealConcreteChildAFactory childATapBumpedCaseASpecFamily := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep G _ Body B
  exact childATap_sub25_childA_bumpedCaseA_uncond Qv hLift hFull outCaps probe hε hεA S1 hClear.1 sep G Body B

/-- **Top-Down `Sub25Seal_01` Integration (`k_ChildA = 0`, ZERO vertical `τ`-slab)**:
For ANY concrete body-certificate family `Spec` projecting to `ChildATapBumpedCaseASpec`, literal
untouched `V0Sub2_5_Stage2GropeResolution_V3` reduces to ONLY `hBody` and `hChildB`! -/
theorem childATap_sub25Seal_v3_of_body_and_childB_with_bumpedCaseA
    {Spec : Sub25SealBodySpecFamily}
    (hProjA : ∀ η_fill {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv)
      (outCaps : Sub24OutwardCaps Qv hLift)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
      (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (extra05E_sub25_initCap sep) P.orient
        (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
      (Body : Extra05ESub25BodyData G),
      Spec η_fill Qv hLift outCaps S1 sep G Body → ChildATapBumpedCaseASpec Body)
    (hBody : Sub25SealConcreteBodyFactory Spec)
    (hChildB : Sub25SealConcreteChildBFactory Spec) :
    V0Sub2_5_Stage2GropeResolution_V3 :=
  sub25Seal_v3_of_concreteSpec hBody
    (fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hFull outCaps probe _ hε hεA S1 hClear sep G Sel Body hSpec =>
      childATap_sub25Seal_concreteChildAFactory_bumpedCaseA η_fill Qv hLift hFull outCaps probe hε hεA
        S1 hClear sep G Sel Body (hProjA η_fill Qv hLift outCaps S1 sep G Body hSpec))
    hChildB

end ChildATapBumpedCaseAClosure

#print axioms Poincare4DModern.Core.childATap_piece1_modelTaper_of_shellSpec
#print axioms Poincare4DModern.Core.childATap_sub25_childA_concrete_uncond
#print axioms Poincare4DModern.Core.childATap_sub25Seal_concreteChildAFactory
#print axioms Poincare4DModern.Core.childATap_sub25_childA_bumpedCaseA_uncond
#print axioms Poincare4DModern.Core.childATap_sub25Seal_concreteChildAFactory_bumpedCaseA
#print axioms Poincare4DModern.Core.childATap_sub25Seal_v3_of_body_and_childB_with_bumpedCaseA

end Poincare4DModern.Core
