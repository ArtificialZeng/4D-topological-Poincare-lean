import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B_Assembly_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_08A_ChildAPairingTransfer4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2B_PartnerPreAndGlobalShells4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildA` — Module R2B_09A: Formal Obstruction 18 & Top-Down Assembly (`k = 2` Pieces)
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_09A_Sub25ChildAAssembly4D`)

MSG 19+20 Assembly-Theorem-First module for `Sub2.5` Piece 2 (`ChildA`: L-tapered longitude top
caps `CA x j : SmoothCap4D ((Body.branch x).bA j)` inside `sep.M_A1 l_y` / `sep.M_B1 l_y`,
transverse to every `sep.M_B1 m`, with finite double points and inner `SwarmFilledPairing`s at
`extra05_r1CapRadius η_fill`):

1. **Section 1 — Formal Obstruction 18 (`r2b_obstruction18_abstract_childAData_empty_of_bA_not_sub_Mcap`)**:
   Proves that the abstract `Extra05ESub25_ChildACapFactory` quantifier over an unconstrained
   `Body : Extra05ESub25BodyData G` has empty `Extra05ESub25ChildAData Body` whenever any
   `(Body.branch x).bA j` contains a point outside `Set.range M_opp.disc.framing` (since
   `Extra05ESub25PuncturedBody` does not constrain `bA j` to lie inside `M_opp`).
2. **Section 2 — Concrete Shell-Body Spec (`R2BSub25ChildAShellSpec`) & Model-Taper Interface (`R2BChildAModelTaperData`)**:
   Records the concrete `s2bShellPinched` shell geometry, opposite-cap collar transitions `tr_opp`,
   outer-collar inner-core clearance threshold `r_near ∈ [3/4, 1)`, and 3-leg `C`-curve `Z_body`
   clearance (matching `S2B_04B2B.S2BGlobalShellPlan` and `S2B_04B2C2.S2BGlobalBodyData`), at free
   radii to avoid `isDefEq` blowup.
3. **Section 3 — Two Named Remaining Pieces (`P₁`, `P₂`) & Top-Down Assembly (`r2b_sub25_childA_of_pieces`, `k = 2`)**:
   - **`P₁` (`R2BChildAPiece1_ModelTaperMap`)**: constructs the global `C^∞` 4D `M_opp`-coordinate
     taper map `F_cap : Euc4 → Euc4` (Entry → Straighten → Normal Shrink → 3-leg `C`-curve →
     rotated central slice `v_cent = 0` in Case B / `v_cent = (0, -δ_t)` in Case A) for any
     prescribed small `(δ_t, δ_w)`.
   - **`P₂` (`R2BChildAPiece2_CapFromModelTaper`)**: consumes `F_cap` from `P₁` together with
     compiled `R2B_08A_ChildAPairingTransfer4D` (`r2b_sep_simultaneous_childA_thresholds`,
     `r2b_childA_cap_transfer_of_central_slice`) to build `CA : SmoothCap4D ((Body.branch x).bA j)`
     and prove all 11 fields of `Extra05ESub25ChildAData Body` (including `hFin` with ZERO inner
     generic perturbation needed!).
   - **`r2b_sub25_childA_of_pieces`**: top-down assembly combining `P₁` and `P₂` into literal
     `Nonempty (Extra05ESub25ChildAData Body)` (`k = 2`, zero `sorry`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Target-Cap Helpers & Formal Obstruction 18 -/

section ChildATargetAndObstruction18

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Target Clifford torus label `l_y : Qv.Q.S.κ` for a `.parallelTorus` branch `y`. -/
def r2bChildATargetLabel
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : Qv.Q.S.κ :=
  S1.parTorusLabel y.1 ((Sum.elim id id y.2.1).cast (sep.hG_eq y.1)) y.2.2

/-- Boundary of the opposite Round-1 base cap (`capA` when `isB = true`, `capB` when `isB = false`). -/
def r2bChildAMOppBdy
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (l : Qv.Q.S.κ) (isB : Bool) :
    FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F') :=
  preparedCapBoundary (Qv.Q.transverseSurface l)
    (if isB then extra05_capAIdx Qv l else extra05_capBIdx Qv l)

/-- Opposite Round-1 base cap `M_opp` (`sep.M_A1 l` when `isB = true`, `sep.M_B1 l` when `isB = false`). -/
def r2bChildAMOppCap
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) (isB : Bool) :
    SmoothCap4D (r2bChildAMOppBdy Qv l isB) :=
  match isB with
  | true => sep.M_A1 l
  | false => sep.M_B1 l

lemma r2bChildAMOppCap_range_eq
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) (isB : Bool) :
    Set.range (r2bChildAMOppCap sep l isB).disc.framing =
      if isB then Set.range (sep.M_A1 l).disc.framing
      else Set.range (sep.M_B1 l).disc.framing := by
  cases isB <;> rfl

/-- **Formal Obstruction 18 (`r2b_obstruction18_abstract_childAData_empty_of_bA_not_sub_Mcap`)**:
Because `Extra05ESub25BodyData G` does not constrain `(Body.branch x).bA j` to lie inside the
target opposite Round-1 base cap `M_opp`, any abstract `Body` with a single boundary point
`((Body.branch x).bA j).map q ∉ Set.range M_opp.disc.framing` has **empty**
`Extra05ESub25ChildAData Body`. Consequently, `ChildA` must consume the concrete shell-body
geometry (`R2BSub25ChildAShellSpec Body`, matching `S2BGlobalBodyData`). -/
theorem r2b_obstruction18_abstract_childAData_empty_of_bA_not_sub_Mcap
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
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (q : attachingRegion)
    (hNot :
      let y := (Body.branch x).target j
      let l_y := r2bChildATargetLabel sep y
      ((Body.branch x).bA j).map q ∉
        if y.2.1.isRight then Set.range (sep.M_A1 l_y).disc.framing
        else Set.range (sep.M_B1 l_y).disc.framing) :
    IsEmpty (Extra05ESub25ChildAData Body) :=
  ⟨fun D => hNot (D.hSub_Mcap x j ⟨q.1, (D.CA x j).disc.agrees_boundary q⟩)⟩

end ChildATargetAndObstruction18

/-! ## Section 2: Concrete Shell-Body Spec, 3-Leg `C`-Curve Corridor & Model-Taper Output -/

section ChildAInterfaces

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Compact 3-leg `C`-curve trace in the normal `D²` fiber of `M_opp`:
- **Leg 1** (horizontal outward): `v₀ ∈ [v0_start, c₀]`, `v₁ = v1_start`,
- **Leg 2** (vertical toward center): `v₀ = c₀`, `v₁ ∈ [min v1_start v1_end, max v1_start v1_end]`,
- **Leg 3** (horizontal to axis): `v₀ ∈ [0, c₀]`, `v₁ = v1_end`
(and when `isB = true`, final axis drop **Leg 3b**: `v₀ = 0`, `v₁ ∈ [0, v1_end]` to `(0, 0)`). -/
def r2bChildACCurve2D (isB : Bool) (v0_start v1_start c₀ δ_t : ℝ) : Set (Euc 2) :=
  let v1_end : ℝ := if isB then δ_t else -δ_t
  {v : Euc 2 |
    (v 0 ∈ Set.Icc v0_start c₀ ∧ v 1 = v1_start) ∨
    (v 0 = c₀ ∧ v 1 ∈ Set.Icc (min v1_start v1_end) (max v1_start v1_end)) ∨
    (v 0 ∈ Set.Icc 0 c₀ ∧ v 1 = v1_end) ∨
    (isB = true ∧ v 0 = 0 ∧ v 1 ∈ Set.Icc 0 δ_t)}

/-- Target central normal offset vector in `M_opp` coordinates:
`0` in Case B (`M_opp = sep.M_A1 l_y`), `(0, -δ_t)` in Case A (`M_opp = sep.M_B1 l_y`). -/
def r2bChildACentralVec (isB : Bool) (δ_t : ℝ) : Euc 2 :=
  if isB then 0 else WithLp.toLp 2 ![(0 : ℝ), -δ_t]

lemma r2bChildACentralVec_norm (isB : Bool) {δ_t : ℝ} (hδ0 : 0 < δ_t) :
    ‖r2bChildACentralVec isB δ_t‖ = if isB then 0 else δ_t := by
  cases isB
  · simp only [r2bChildACentralVec, Bool.false_eq_true, ↓reduceIte]
    have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), -δ_t] : Euc 2)‖ ^ 2 = δ_t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), -δ_t] : Euc 2)]
  · simp [r2bChildACentralVec]

/-- Concrete `s2bShellPinched` shell-boundary + outer-collar `C`-curve specification on a Stage-2
body family `Body : Extra05ESub25BodyData G`, matching `S2BGlobalShellPlan` and `S2BGlobalBodyData`.
Kept at free radii `{η η_cap η_pre2 η_sep}` so zero `isDefEq` blowup occurs. -/
structure R2BSub25ChildAShellSpec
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
  /-- Global Stage-2 body carrier union `Z_body := ⋃ z, (Body.branch z).bodyEnv` is closed. -/
  hBody_union_cl : IsClosed (⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv)
  /-- Injective open chart neighborhoods `V_inj t ⊆ (S1.t t.1).torusOpenDom t.2.1` around Stage-1 tori. -/
  V_inj : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set Euc4
  hVinj_open : ∀ t, IsOpen (V_inj t)
  hMod_Vinj : ∀ t, modelPuncturedTorus4D ⊆ V_inj t
  hVinj_dom : ∀ t, V_inj t ⊆ (S1.t t.1).torusOpenDom t.2.1
  hVinj_inj : ∀ t, Set.InjOn ((S1.t t.1).torusMap t.2.1) (V_inj t)
  /-- Opposite-cap collar transitions `tr_opp y` linking Stage-1 torus `t_y` to `G.C (s2bOppBranch y)`. -/
  tr_opp : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
    S2BCollarTransition
      ((S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1)
      (V_inj (s2bParBranchTorusIdx y))
      (G.C (s2bOppBranch y))
      (!y.2.1.isRight)
  /-- Per-puncture concrete `s2bShellPinched` parameters for `(Body.branch x).bA j`. -/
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
  /-- Outer-collar clearance threshold `r_near x j ∈ [max (G.r_col y_opp) (3/4), 1)` and normal
  bound `c_bound x j` (`≤ deltaInjA l_y` in Case B, `< 1` in Case A) such that the outer collar
  `M_opp '' {r_near ≤ ‖u'‖ ≤ 1, ‖v'‖ ≤ c_bound}` avoids all inner half-discs of `sep.M_B1 m` and
  `M_opp` itself, and `bA j` enters strictly inside `{r_near < ‖u'‖ < 1}` with a `Z_body`-clear
  3-leg `C`-curve corridor at width `c₀ x j`. -/
  r_near : ∀ x, Fin (Body.branch x).genus → ℝ
  c_bound : ∀ x, Fin (Body.branch x).genus → ℝ
  c₀ : ∀ x, Fin (Body.branch x).genus → ℝ
  δ_t_max : ∀ x, Fin (Body.branch x).genus → ℝ
  hr_near_bounds : ∀ x j,
    let y := (Body.branch x).target j
    max (G.r_col (s2bOppBranch y)) (3 / 4 : ℝ) ≤ r_near x j ∧ r_near x j < 1
  hc_bounds : ∀ x j,
    let y := (Body.branch x).target j
    let l_y := r2bChildATargetLabel sep y
    0 < c₀ x j ∧ c₀ x j < c_bound x j ∧
    c_bound x j ≤ (if y.2.1.isRight then outCaps.toF3S2.deltaInjA l_y else 3 / 4) ∧
    0 < δ_t_max x j ∧ δ_t_max x j ≤ 1 / 4
  /-- Outer collar `M_opp '' {r_near ≤ ‖u'‖ ≤ 1, ‖v'‖ ≤ c_bound}` avoids `⋃ m, (sep.M_B1 m) '' {‖w‖ ≤ 1/2}`
  and (for small normal offset `δ_in > 0`) `M_opp '' ({‖w'‖ ≤ 1/2} ×ˢ closedBall 0 δ_in)`. -/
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
  /-- Entry + 3-leg `C`-curve radial-gap clearance hypothesis against `Z_body` in `M_opp` coordinates:
  for every `δ_t ∈ (0, δ_t_max x j)`, `bA j` enters inside the radial gap `(1 + (15/16) ε_s, 1 + (25/16) ε_s)`
  avoiding all other Stage-2 bodies, and the 3-leg `C`-curve `r2bChildACCurve2D` at radii `(r_near, r_entry)`
  has a positive `δ_cor`-thickening disjoint from `Z_body`. -/
  hEntry_and_corridor_clear_body : ∀ x j,
    let y := (Body.branch x).target j
    let y_opp := s2bOppBranch y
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
    v0_s < c₀ x j ∧
    (∀ q : Euc4, q ∈ (tr_opp y).W_col →
      r_near x j < ‖euc4FstCLM q‖ → ‖euc4FstCLM q‖ < 1 → ‖euc4SndCLM q‖ < 15 / 16 →
      (tr_opp y).H q ∉
        s2bShellPinched isB (τ_star x j) (φ_star x j) (s_star x j)
          (ε_s x j) (ε_t0 x j) (ε_t1 x j) (sgn x j) '' swarmFullThickTorus4D →
      1 + (15 / 16 : ℝ) * ε_s x j < ‖torusThickInvV ((tr_opp y).H q)‖ →
      ‖torusThickInvV ((tr_opp y).H q)‖ < 1 + (25 / 16 : ℝ) * ε_s x j →
      (G.C y_opp).disc.extMap q ∉ Z_body) ∧
    (∀ δ_t : ℝ, 0 < δ_t → δ_t < δ_t_max x j →
      ∃ (r_cor_hi δ_cor : ℝ), r_near x j < r_cor_hi ∧ r_cor_hi < 1 ∧ 0 < δ_cor ∧
        Disjoint
          (M_opp.disc.framing '' {p : StandardHandle |
            r_near x j < ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_cor_hi ∧
            (p.2 : Euc 2) ∈ Metric.thickening δ_cor (r2bChildACCurve2D isB v0_s v1_s (c₀ x j) δ_t)})
          Z_body)

/-- **Output of Piece 1 (`R2BChildAModelTaperData`)**:
Global `C^∞` 4D `M_opp`-coordinate model taper map `F_cap : Euc4 → Euc4` for a single puncture
`(x, j)` at prescribed central offset `δ_t > 0` and central fiber tolerance `δ_w > 0`:
- Global `ContDiff ℝ ∞ F_cap` with bijective 4D `fderiv` at every `handleToEuc4 p`;
- Maps `StandardHandle` into `StandardHandle` (and `OpenD2` strictly into `OpenD2`);
- Matches `((Body.branch x).bA j).map` identically on `attachingRegion` via `M_opp.disc.extMap`;
- On `{‖u‖ ≤ 19/32}`: core `F_cap (u, 0)` equals `(ρ_rad(‖u‖)/‖u‖ • rotAngle2D θ_rot u, v_cent)`
  with `ρ_rad` bijectively mapping `{‖u‖ ≤ 19/32}` onto `{‖u'‖ ≤ r_near}`, `ρ_rad r = r` on
  `[0, 9/16]`, and the full normal fiber staying within `δ_w` of `v_cent`;
- On `{19/32 < ‖u‖ ≤ 1}`: stays strictly in `{r_near < ‖u'‖ ≤ 1, ‖v'‖ ≤ c_bound}` (with `v' 1 < 0`
  in Case A), injective on the 2D core, and clears `Z_body` on `{19/32 < ‖u‖ < 1}`! -/
structure R2BChildAModelTaperData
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
    (Spec : R2BSub25ChildAShellSpec Body)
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
  -- Central & radial-drop zone (`‖u‖ ≤ 19/32`): exact rotated radial profile + constant `v_cent` core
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
  -- Outer taper zone (`19/32 < ‖u‖ ≤ 1`): stays outside `r_near`, inside `c_bound`, injective, `Z_body`-clear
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

/-- **Named Remaining Piece `P₁` (`R2BChildAPiece1_ModelTaperMap`)**:
Constructs `R2BChildAModelTaperData Spec x j δ_t δ_w` for every puncture `(x, j)` and every
prescribed `0 < δ_t < Spec.δ_t_max x j`, `0 < δ_w ≤ 1 / 8`. -/
def R2BChildAPiece1_ModelTaperMap : Prop :=
  ∀ {η η_cap η_pre2 η_sep : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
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
    (Spec : R2BSub25ChildAShellSpec Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (δ_t δ_w : ℝ),
    0 < δ_t → δ_t < Spec.δ_t_max x j → 0 < δ_w → δ_w ≤ 1 / 8 →
    Nonempty (R2BChildAModelTaperData Spec x j δ_t δ_w)

/-- **Named Remaining Piece `P₂` (`R2BChildAPiece2_CapFromModelTaper`)**:
Consumes `P₁` (`R2BChildAModelTaperData`) together with `R2B_08A_ChildAPairingTransfer4D` and
Stage-1 clearance `P1AStage4Stage1Clear` to build literal `Extra05ESub25ChildAData Body`. -/
def R2BChildAPiece2_CapFromModelTaper : Prop :=
  ∀ {η η_cap η_pre2 η_sep : ControlRadius}
    (_hη_le : ∀ t, η_sep t ≤ chainControlRadius η_cap 3 (by omega) t)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull η P Qv hLift →
    ∀ (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        P1AStage4Stage1Clear ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
          (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (extra05E_sub25_initCap sep) P.orient
            (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
          (Body : Extra05ESub25BodyData G)
          (Spec : R2BSub25ChildAShellSpec Body),
          (∀ x j δ_t δ_w, 0 < δ_t → δ_t < Spec.δ_t_max x j → 0 < δ_w → δ_w ≤ 1 / 8 →
            Nonempty (R2BChildAModelTaperData Spec x j δ_t δ_w)) →
          Nonempty (Extra05ESub25ChildAData Body)

end ChildAInterfaces

/-! ## Section 3: Top-Down `ChildA` Assembly Theorem (`k = 2`) -/

section ChildATopDownAssembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Top-Down `Sub2.5` `ChildA` Assembly Theorem (`r2b_sub25_childA_of_pieces`, `k = 2`)**:
Combines `P₁ : R2BChildAPiece1_ModelTaperMap` and `P₂ : R2BChildAPiece2_CapFromModelTaper` to
produce literal `Extra05ESub25ChildAData Body` (`05E_04B_Assembly_4D`) for ANY concrete Stage-2 body
family `Body` carrying `R2BSub25ChildAShellSpec Body`! -/
theorem r2b_sub25_childA_of_pieces
    (hP1 : R2BChildAPiece1_ModelTaperMap)
    (hP2 : R2BChildAPiece2_CapFromModelTaper)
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
    (Spec : R2BSub25ChildAShellSpec Body) :
    Nonempty (Extra05ESub25ChildAData Body) :=
  hP2 (fun _ => le_rfl) Qv hLift hFull outCaps probe hε hεA S1 hS1_clear sep G Body Spec
    (fun x j δ_t δ_w hδt0 hδt_lt hδw0 hδw_le => hP1 Spec x j δ_t δ_w hδt0 hδt_lt hδw0 hδw_le)

end ChildATopDownAssembly

#print axioms Poincare4DModern.Core.r2bChildAMOppCap_range_eq
#print axioms Poincare4DModern.Core.r2b_obstruction18_abstract_childAData_empty_of_bA_not_sub_Mcap
#print axioms Poincare4DModern.Core.r2bChildACentralVec_norm
#print axioms Poincare4DModern.Core.r2b_sub25_childA_of_pieces

end Poincare4DModern.Core
