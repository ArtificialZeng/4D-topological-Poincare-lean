import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirectV2_WitnessAndSublemmas4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Stage0Prep4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — 2nd-Level Top-Down Reduction (`OAI_SwarmP1BDirect_Step3_Sub1Reduction4D`)

Implements Claude Lead Msg 10 §3 for lane **`p1b-3A`** (`P1BDirectV2Step3Sub1_PrecontractAndSeparate`),
following **Corrected Route B (`≤ 55` hops)** (Route A and naive 4-stage Route B `148 > 144` are
formally refuted in `OAI_SwarmP1BDirectV2_Attack_Findings4D.lean`).

## Explicit Wiring of Every Already-Gated Step 3 Component
All gated Step 3 components are **actively executed inside the kernel proof term** of
`swarm_p1bDirectV2_step3Sub1_of_sublemmas` and `swarm_p1bDirectV2_step3_of_sub1Sublemmas`:

| Gated Component Theorem | Module | Wired Into |
| :--- | :--- | :--- |
| `p1bStep3_lift_oaiTower_step` (×3) | `LiftTowerToGrope4D` | `p1bStep3_lift_stage2_child_modeI` → `P1BStep3Stage0Data.lift_modeI` → **3A-1** |
| `p1bStep3_stage6_embedded_modelDisk` | `Stage6ModelDisk4D` | `p1bStep3_build_stage0` → `P1BStep3Stage0Data.{U_priv, U_mod', D_parent}` → **3A-3** |
| `p1bStep3_replace_minus_stage6_with_charts` | `Stage6Graft4D` | `p1bStep3_graft_twisted_minus_stage6` (called directly in `p1bStep3_run_sub1_pipeline`, feeding **3A-4**) |
| `p1bStep3_tower_hasInessentialNeighborhood` | `Pi1NullFill4D` | `p1bStep3_tower_inessential_with_caps` → `P1BStep3Stage0Data.{W_pi1, U_in, iness}` → **3A-4** |
| `p1bStep3_exists_continuousFill_of_inessential` | `Pi1NullFill4D` | `p1bStep3_graft_twisted_minus_stage6` (extracts continuous `(-)`-side disk fills `F_cont`, feeding **3A-4**) |
| `p1bStep3_twist_single_stage6_chart` | `Pi1NullFill4D` | `p1bStep3_graft_twisted_minus_stage6` (applies **3A-3**'s integer twist vector `twist_m` before grafting) |
| `p1bStep3_cap7_global_transverse` | `Cap7GenPos4D` | `p1bStep3_build_stage0` (upgrades `C1` to global general position `cap7_gp`) |
| `v2_attack4_precontracted_routeB_in_budget` | `Attack_Findings4D` | `p1bStep3_separatedCores_of_hop26` (`2 * 26 + 2 = 54 ≤ 55` hops) |
| `p1bStep3_assemble_separatedSevenLevel` | `RoomsAndBudgets4D` | `p1bStep3_separatedCores_of_hop26` & `swarm_p1bDirectV2_step3_of_sub1Sublemmas` (`m_rad = 26 ≤ 47`) |

## Five Named 2nd-Level Sublemmas (`P1BDirectV2Step3Sub1SublemmasHyp`)
1. **3A-1** `P1BStep3Sub1A_PrecontractAndDuals`: internal `4 → 1` pre-contraction (Mode I lifts) +
   single external `1 → 0` contraction across `cap7_gp` → `cap7'` with radius `R₁ ≤ 3` hops.
2. **3A-2** `P1BStep3Sub1B_Half1SeparatePlusCaps`: Half-1 separation of all `(+)`-side Level-7
   outlet disks `F7_pos` (`≤ 6` hops), globally pairwise core-disjoint and base/obstacle-clear.
3. **3A-3** `P1BStep3Sub1C_BuildMinusStage6Charts`: replacement `(-)`-side Stage-6 charts inside
   `U_priv k j` mapping into pairwise-disjoint `V_priv k j ⊆ H5.U k ∩ U_in k` avoiding `K_keep`,
   `collar`, and all `F7_pos`, plus integer twist vectors `twist_m`.
4. **3A-4** `P1BStep3Sub1D_MinusOutletFillsAndTwist`: upgrades continuous `π₁`-null fills `F_cont`
   on grafted `T6₀ k` into smooth balanced body/`F7_pos`-clear `(-)`-side Level-7 disks `G7_neg`
   (`≤ 10` hops).
5. **3A-5** `P1BStep3Sub1E_Half2SeparateMinusCaps`: Half-2 separation into globally pairwise
   core-disjoint balanced `F7 k t'` on `T6' k` with **`≤ 26`-hop** `< p1bEps1 ε` chains to
   `anchorCollarPt` (`diam ≤ 54 ≤ 55` hops).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section Sub1Packets

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- **Output of 3A-1**: Pre-contracted general-position balanced Level-7 caps `cap7'` (`R₁ ≤ 3` hops). -/
structure P1BStep3PrecontractedCaps {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) where
  cap7' : ∀ k (t : (C1.T6 k).tower.Terminal),
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t)
  open_base : ∀ k t l, Disjoint
    ((cap7' k t).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    (C1.T6 l).baseCarrier
  foreign_base : ∀ k t l, k ≠ l →
    Disjoint (range (cap7' k t).disc.disc.framing) (C1.T6 l).baseCarrier
  obs_clear : ∀ k t, Disjoint (range (cap7' k t).disc.disc.framing) OG.obstacleWExt
  hop3 : ∀ k t, ∀ x ∈ range (cap7' k t).disc.disc.framing,
    P1BStep3SymEps1Chain r ε 3 x ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt)
  transv : ∀ (a b : Σ k : OG.κ, (C1.T6 k).tower.Terminal) (x y : ClosedD2),
    (a, x) ≠ (b, y) → (cap7' a.1 a.2).disc.disc.core x = (cap7' b.1 b.2).disc.disc.core y →
    ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
    IsManifoldTransverseAt 4
      (discCoreMap4D (cap7' a.1 a.2).disc.disc)
      (discCoreMap4D (cap7' b.1 b.2).disc.disc) x.1 y.1
  fin_dp : ∀ (a b : Σ k : OG.κ, (C1.T6 k).tower.Terminal),
    {p : ClosedD2 × ClosedD2 | (a, p.1) ≠ (b, p.2) ∧
      (cap7' a.1 a.2).disc.disc.core p.1 = (cap7' b.1 b.2).disc.disc.core p.2}.Finite
  no_triple : ∀ (a b c : Σ k : OG.κ, (C1.T6 k).tower.Terminal) (x y z : ClosedD2),
    (a, x) ≠ (b, y) → (a, x) ≠ (c, z) → (b, y) ≠ (c, z) →
    (cap7' a.1 a.2).disc.disc.core x = (cap7' b.1 b.2).disc.disc.core y →
    (cap7' a.1 a.2).disc.disc.core x ≠ (cap7' c.1 c.2).disc.disc.core z

/-- **Output of 3A-2**: Half-1 globally pairwise core-disjoint balanced `(+)`-side caps `F7_pos` (`≤ 6` hops). -/
structure P1BStep3Half1PlusCaps {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) where
  F7_pos : ∀ k (t : {t : (C1.T6 k).tower.Terminal // (S0.dec k).isPlusTerminal t = true}),
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 k).tower.terminalBoundary t.1) (C1.T6 k).Φ ((C1.T6 k).D_o t.1) ((C1.T6 k).U_mod t.1)
  open_keep : ∀ k t (u : Euc2), ‖u‖ < 1 →
    (F7_pos k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉
      ((C1.T6 k).Φ '' S0.K_keep k ∪ range (C1.T6 k).collar.collarMap)
  foreign_keep : ∀ k t l, k ≠ l →
    Disjoint (range (F7_pos k t).disc.disc.core)
      ((C1.T6 l).Φ '' S0.K_keep l ∪ range (C1.T6 l).collar.collarMap)
  obs_clear : ∀ k t, Disjoint (range (F7_pos k t).disc.disc.core) OG.obstacleWExt
  pair_same : ∀ k, Pairwise fun t s =>
    Disjoint (range (F7_pos k t).disc.disc.core) (range (F7_pos k s).disc.disc.core)
  pair_cross : ∀ k l, k ≠ l → ∀ t s,
    Disjoint (range (F7_pos k t).disc.disc.core) (range (F7_pos l s).disc.disc.core)
  hop6 : ∀ k t, ∀ x ∈ range (F7_pos k t).disc.disc.core,
    P1BStep3SymEps1Chain r ε 6 x ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt)

/-- **Output of 3A-3**: Replacement `(-)`-side Stage-6 charts + rooms `V_priv k j ⊆ S0.U_in k`
+ integer gauge twist vectors `twist_m`. -/
structure P1BStep3MinusStage6Charts {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) (HP : P1BStep3Half1PlusCaps S0) where
  V_priv : ∀ k, {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false} → Set M
  V_priv_open : ∀ k j, IsOpen (V_priv k j)
  V_priv_sub_Uin : ∀ k j, V_priv k j ⊆ S0.U_in k
  V_priv_disj_keep : ∀ k j, Disjoint (V_priv k j)
    ((C1.T6 k).Φ '' S0.K_keep k ∪ range (C1.T6 k).collar.collarMap)
  V_priv_pw : ∀ k, Pairwise fun j₁ j₂ => Disjoint (V_priv k j₁) (V_priv k j₂)
  V_priv_disj_F7pos : ∀ k j l s, Disjoint (V_priv k j) (range (HP.F7_pos l s).disc.disc.core)
  stage_new : ∀ k, {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false} →
    TowerStage .partiallyCapped
  W_new : ∀ k, {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false} → Set complexTwoSpace
  Φ_new : ∀ k, {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false} → complexTwoSpace → M
  D_st : ∀ k (j : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false}),
    (stage_new k j).Outlet → ambientSelfMap
  twist_m : ∀ k, {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false} → ScaledDisk → ℤ
  Wn_open : ∀ k j, IsOpen (W_new k j)
  Sn_sub_W : ∀ k j, (stage_new k j).support ⊆ W_new k j
  Sn_int_U : ∀ k j, (stage_new k j).interiorSupport ⊆ S0.U_priv k j
  Φn_cd : ∀ k j, ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (Φ_new k j) (W_new k j)
  Φn_inj : ∀ k j, InjOn (Φ_new k j) (W_new k j)
  Φn_bij : ∀ k j, ∀ y ∈ W_new k j,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_new k j y) ∘ Φ_new k j) y)
  Φn_H5 : ∀ k j, Φ_new k j '' W_new k j ⊆ H5.U k
  Φn_int_V : ∀ k j, Φ_new k j '' (stage_new k j).interiorSupport ⊆ V_priv k j
  Φn_germ : ∀ k j, Φ_new k j =ᶠ[𝓝ˢ ((S0.dec k).stage5OutletCircle j.1).support] (C1.T6 k).Φ
  Sn_germ : ∀ k j, SameBoundaryGerm (stage_new k j).surface.attachingBoundary.chart
    ((S0.dec k).stage5OutletCircle j.1).chart
  Dst_dif : ∀ k j o, DiffeoOn (D_st k j o) (zeroSlice closedUnitDisk)
  Dst_germ : ∀ k j o, SameBoundaryGerm (D_st k j o) ((stage_new k j).outletCircle o).chart
  Dst_in_U : ∀ k j o, D_st k j o '' zeroSlice (ball (0 : ℂ) 1) ⊆ S0.U_priv k j
  Dst_avoid : ∀ k j o, Disjoint (D_st k j o '' zeroSlice (ball (0 : ℂ) 1)) (stage_new k j).support
  Dst_pw : ∀ k j, Pairwise fun o₁ o₂ =>
    Disjoint (D_st k j o₁ '' zeroSlice (ball (0 : ℂ) 1)) (D_st k j o₂ '' zeroSlice (ball (0 : ℂ) 1))

/-- **Unconditional Grafted Packet** (output of `p1bStep3_graft_twisted_minus_stage6`). -/
structure P1BStep3GraftedWithContFills {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) (HP : P1BStep3Half1PlusCaps S0)
    (MC : P1BStep3MinusStage6Charts S0 HP) where
  T6₀ : ∀ k, P1BDirectRerootedSixLevel D H5.U k
  htow : ∀ k, (T6₀ k).tower = (S0.dec k).rebuildTower ((S0.dec k).replaceMinusStage6 (MC.stage_new k))
  collar_eq : ∀ k, range (T6₀ k).collar.collarMap = range (C1.T6 k).collar.collarMap
  base_sub : ∀ k, (T6₀ k).baseCarrier ⊆
    (C1.T6 k).Φ '' S0.K_keep k ∪ (⋃ j, MC.V_priv k j) ∪ range (C1.T6 k).collar.collarMap
  isPlus' : ∀ k, (T6₀ k).tower.Terminal → Bool
  F7_pos₀ : ∀ k (t' : {t' : (T6₀ k).tower.Terminal // isPlus' k t' = true}),
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((T6₀ k).tower.terminalBoundary t'.1) (T6₀ k).Φ ((T6₀ k).D_o t'.1) ((T6₀ k).U_mod t'.1)
  F7_pos₀_open_own : ∀ k t' (u : Euc2), ‖u‖ < 1 →
    (F7_pos₀ k t').disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (T6₀ k).baseCarrier
  F7_pos₀_foreign : ∀ k t' l, k ≠ l →
    Disjoint (range (F7_pos₀ k t').disc.disc.core) (T6₀ l).baseCarrier
  F7_pos₀_obs : ∀ k t', Disjoint (range (F7_pos₀ k t').disc.disc.core) OG.obstacleWExt
  F7_pos₀_pair_same : ∀ k, Pairwise fun t' s' =>
    Disjoint (range (F7_pos₀ k t').disc.disc.core) (range (F7_pos₀ k s').disc.disc.core)
  F7_pos₀_pair_cross : ∀ k l, k ≠ l → ∀ t' s',
    Disjoint (range (F7_pos₀ k t').disc.disc.core) (range (F7_pos₀ l s').disc.disc.core)
  F7_pos₀_hop6 : ∀ k t', ∀ x ∈ range (F7_pos₀ k t').disc.disc.core,
    P1BStep3SymEps1Chain r ε 6 x ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt)
  F_cont : ∀ k, {t' : (T6₀ k).tower.Terminal // isPlus' k t' = false} → C(ClosedD2, M)
  F_cont_sub : ∀ k t', range (F_cont k t') ⊆ S0.W_pi1 k
  F_cont_bdy : ∀ k t' (z : BoundaryS1),
    F_cont k t' (boundaryS1ToD2 z) =
      (T6₀ k).Φ (((T6₀ k).tower.terminalBoundary t'.1).chart (complexToEuc2CLE_A8.symm z.1, 0))

/-- **Output of 3A-4**: Smooth balanced body-clear & `F7_pos`-clear `(-)`-side caps `G7_neg` (`≤ 10` hops). -/
structure P1BStep3BodyClearMinusCaps (D : P1BDirectPreparedData ε P OG)
    (H5 : P1BDirectHeight5GropeFamily D) where
  T6' : ∀ k, P1BDirectRerootedSixLevel D H5.U k
  isPlus' : ∀ k, (T6' k).tower.Terminal → Bool
  F7_pos : ∀ k (t' : {t' : (T6' k).tower.Terminal // isPlus' k t' = true}),
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((T6' k).tower.terminalBoundary t'.1) (T6' k).Φ ((T6' k).D_o t'.1) ((T6' k).U_mod t'.1)
  G7_neg : ∀ k (t' : {t' : (T6' k).tower.Terminal // isPlus' k t' = false}),
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((T6' k).tower.terminalBoundary t'.1) (T6' k).Φ ((T6' k).D_o t'.1) ((T6' k).U_mod t'.1)
  pos_open_own : ∀ k t' (u : Euc2), ‖u‖ < 1 →
    (F7_pos k t').disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (T6' k).baseCarrier
  pos_foreign : ∀ k t' l, k ≠ l →
    Disjoint (range (F7_pos k t').disc.disc.core) (T6' l).baseCarrier
  pos_obs : ∀ k t', Disjoint (range (F7_pos k t').disc.disc.core) OG.obstacleWExt
  pos_pair_same : ∀ k, Pairwise fun t' s' =>
    Disjoint (range (F7_pos k t').disc.disc.core) (range (F7_pos k s').disc.disc.core)
  pos_pair_cross : ∀ k l, k ≠ l → ∀ t' s',
    Disjoint (range (F7_pos k t').disc.disc.core) (range (F7_pos l s').disc.disc.core)
  pos_hop6 : ∀ k t', ∀ x ∈ range (F7_pos k t').disc.disc.core,
    P1BStep3SymEps1Chain r ε 6 x ((T6' k).collar.collarMap p1bStep3_t6_anchorCollarPt)
  neg_open_own : ∀ k t' (u : Euc2), ‖u‖ < 1 →
    (G7_neg k t').disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (T6' k).baseCarrier
  neg_foreign : ∀ k t' l, k ≠ l →
    Disjoint (range (G7_neg k t').disc.disc.core) (T6' l).baseCarrier
  neg_obs : ∀ k t', Disjoint (range (G7_neg k t').disc.disc.core) OG.obstacleWExt
  neg_disj_pos : ∀ k t' l s',
    Disjoint (range (G7_neg k t').disc.disc.core) (range (F7_pos l s').disc.disc.core)
  neg_hop10 : ∀ k t', ∀ x ∈ range (G7_neg k t').disc.disc.core,
    P1BStep3SymEps1Chain r ε 10 x ((T6' k).collar.collarMap p1bStep3_t6_anchorCollarPt)

/-- **Output of 3A-5**: Globally pairwise core-disjoint balanced Level-7 disks `F7` (`≤ 26` hops). -/
structure P1BStep3Hop26SeparatedDisks (D : P1BDirectPreparedData ε P OG)
    (H5 : P1BDirectHeight5GropeFamily D) where
  T6' : ∀ k, P1BDirectRerootedSixLevel D H5.U k
  F7 : ∀ k (t : (T6' k).tower.Terminal),
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((T6' k).tower.terminalBoundary t) (T6' k).Φ ((T6' k).D_o t) ((T6' k).U_mod t)
  open_own : ∀ k t (u : Euc2), ‖u‖ < 1 →
    (F7 k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (T6' k).baseCarrier
  foreign_base : ∀ k t l, k ≠ l →
    Disjoint (range (F7 k t).disc.disc.core) (T6' l).baseCarrier
  obs_clear : ∀ k t, Disjoint (range (F7 k t).disc.disc.core) OG.obstacleWExt
  pair_same : ∀ k, Pairwise fun t s : (T6' k).tower.Terminal =>
    Disjoint (range (F7 k t).disc.disc.core) (range (F7 k s).disc.disc.core)
  pair_cross : ∀ k l, k ≠ l → ∀ (t : (T6' k).tower.Terminal) (s : (T6' l).tower.Terminal),
    Disjoint (range (F7 k t).disc.disc.core) (range (F7 l s).disc.disc.core)
  hop26 : ∀ k t, ∀ x ∈ range (F7 k t).disc.disc.core,
    P1BStep3SymEps1Chain r ε 26 x ((T6' k).collar.collarMap p1bStep3_t6_anchorCollarPt)

/-- **Unconditional Twist + Graft + `π₁`-Null Fill Bridge (`p1bStep3_graft_twisted_minus_stage6`)**:
Actively executes gated **`p1bStep3_twist_single_stage6_chart`**,
**`p1bStep3_replace_minus_stage6_with_charts`**, and
**`p1bStep3_exists_continuousFill_of_inessential`**. -/
theorem p1bStep3_graft_twisted_minus_stage6
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) (HP : P1BStep3Half1PlusCaps S0)
    (MC : P1BStep3MinusStage6Charts S0 HP) :
    Nonempty (P1BStep3GraftedWithContFills S0 HP MC) := by
  classical
  have hTw (k : OG.κ) (j : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false}) :=
    p1bStep3_twist_single_stage6_chart (MC.stage_new k j) (MC.Wn_open k j) (MC.Sn_sub_W k j)
      (MC.Φn_cd k j) (MC.Φn_inj k j) (MC.Φn_bij k j) (MC.twist_m k j)
  choose W_tw Φ_tw _ _ hWtw_o _ hSn_tw hImg_tw hΦtw_cd hΦtw_inj hΦtw_bij
    hΦtw_eq hΦtw_att _ _ _ using hTw
  have hGraft (k : OG.κ) := p1bStep3_replace_minus_stage6_with_charts (C1.T6 k) (S0.dec k)
    (S0.t₀'_ge k) (S0.t₀'_lt k) (S0.L_min_cpt k) (S0.L_min_sub k) (S0.prod_min k)
    (S0.U_priv k) (S0.U_mod' k) (S0.U_priv_open k) (S0.U_priv_disj_keep k) (S0.U_priv_pw k)
    (S0.U_mod'_open k) (S0.U_mod'_sub k) (S0.U_mod'_disk k) (S0.U_priv_disj_Umod' k)
    (MC.V_priv k) (MC.V_priv_open k) (MC.V_priv_disj_keep k) (MC.V_priv_pw k)
    (MC.stage_new k) (W_tw k) (Φ_tw k) (MC.D_st k)
    (hWtw_o k) (hSn_tw k) (MC.Sn_int_U k) (hΦtw_cd k) (hΦtw_inj k) (hΦtw_bij k)
    (fun j => (hImg_tw k j).trans (MC.Φn_H5 k j))
    (fun j => by
      rintro _ ⟨x, hx, rfl⟩
      rw [hΦtw_eq k j ((MC.stage_new k j).nostrict hx)]
      exact MC.Φn_int_V k j ⟨x, hx, rfl⟩)
    (fun j => by
      have hsup : (MC.stage_new k j).surface.attachingBoundary.support =
          ((S0.dec k).stage5OutletCircle j.1).support := (MC.Sn_germ k j).framedCircle_image_eq
      exact (hsup ▸ hΦtw_att k j).trans (MC.Φn_germ k j))
    (MC.Sn_germ k) (MC.Dst_dif k) (MC.Dst_germ k) (MC.Dst_in_U k) (MC.Dst_avoid k) (MC.Dst_pw k)
  choose T6₀ htow _ _ _ hcol_eq _ _ _ hbase_sub hterm using hGraft
  let isPlus' (k : OG.κ) (t' : (T6₀ k).tower.Terminal) : Bool :=
    (S0.dec k).isPlus5 ((S0.dec k).rebuildTermEquiv ((S0.dec k).replaceMinusStage6 (MC.stage_new k))
      (Equiv.cast (congrArg Tower.Terminal (htow k)) t')).1
  have hPos_ex (k : OG.κ) (t' : {t' : (T6₀ k).tower.Terminal // isPlus' k t' = true}) :=
    (hterm k t'.1).1 t'.2
  choose oldOf hold_germ hold_supp hold_phi using hPos_ex
  have hold_inj (k : OG.κ) : Function.Injective (oldOf k) := by
    intro t₁ t₂ hEq
    by_contra hne
    have hdisj := p1bStep3_terminalBoundary_pw (T6₀ k).admissible (T6₀ k).levels
      (T6₀ k).uncapped_nonempty (fun h => hne (Subtype.ext h))
    have hsup_eq : ((T6₀ k).tower.terminalBoundary t₁.1).support =
        ((T6₀ k).tower.terminalBoundary t₂.1).support := by
      rw [hold_supp k t₁, hEq, ← hold_supp k t₂]
    have hz : ((T6₀ k).tower.terminalBoundary t₁.1).chart (1, 0) ∈
        ((T6₀ k).tower.terminalBoundary t₁.1).support :=
      ⟨(1, 0), attachingCircle_iff.mpr ⟨by simp, rfl⟩, rfl⟩
    exact Set.disjoint_left.mp hdisj hz (hsup_eq ▸ hz)
  let F7_pos₀ (k : OG.κ) (t' : {t' : (T6₀ k).tower.Terminal // isPlus' k t' = true}) :
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((T6₀ k).tower.terminalBoundary t'.1) (T6₀ k).Φ ((T6₀ k).D_o t'.1) ((T6₀ k).U_mod t'.1) :=
    let F := HP.F7_pos k (oldOf k t')
    { b := F.b, disc := F.disc, dp_open := F.dp_open, transverse := F.transverse,
      no_triple := F.no_triple, balanced := F.balanced,
      collar := by
        have h1 : ((T6₀ k).Φ ∘ ((T6₀ k).tower.terminalBoundary t'.1).chart) =ᶠ[𝓝ˢ attachingCircle]
            ((T6₀ k).Φ ∘ ((C1.T6 k).tower.terminalBoundary (oldOf k t').1).chart) :=
          (hold_germ k t').fun_comp (T6₀ k).Φ
        have h2 : ((T6₀ k).Φ ∘ ((C1.T6 k).tower.terminalBoundary (oldOf k t').1).chart) =ᶠ[𝓝ˢ attachingCircle]
            ((C1.T6 k).Φ ∘ ((C1.T6 k).tower.terminalBoundary (oldOf k t').1).chart) := by
          obtain ⟨V, hV_nhd, hV_eq⟩ := Filter.eventually_iff_exists_mem.mp (hold_phi k t')
          obtain ⟨V', hV'_o, hS_V', hV'_V⟩ := _root_.mem_nhdsSet_iff_exists.mp hV_nhd
          have hpre : ((C1.T6 k).tower.terminalBoundary (oldOf k t').1).chart ⁻¹' V' ∈ 𝓝ˢ attachingCircle := by
            rw [mem_nhdsSet_iff_forall]; intro x hx
            exact ((C1.T6 k).tower.terminalBoundary (oldOf k t').1).diffeoOn.localDiffeoAt x hx
              |>.smoothAt.continuousAt.preimage_mem_nhds (hV'_o.mem_nhds (hS_V' ⟨x, hx, rfl⟩))
          exact Filter.eventually_of_mem hpre fun w hw => hV_eq _ (hV'_V hw)
        exact (h1.trans h2).trans F.collar,
      D_diffeo := (T6₀ k).D_diffeo t'.1, D_germ := (T6₀ k).D_germ t'.1,
      model_open := (T6₀ k).model_open t'.1, model_disk := (T6₀ k).model_disk t'.1 }
  have hCont (k : OG.κ) (t' : {t' : (T6₀ k).tower.Terminal // isPlus' k t' = false}) :=
    p1bStep3_exists_continuousFill_of_inessential (S0.iness k) (S0.Uin_sub_W k)
      (T6₀ k).smooth.continuousOn ((T6₀ k).tower.terminalBoundary t'.1)
      (((T6₀ k).tower.outlet_subset t'.1).trans (subset_union_left.trans (T6₀ k).base_sub))
      (((hterm k t'.1).2 t'.2).trans (MC.V_priv_sub_Uin k _))
  choose F_cont hFc_sub hFc_bdy using hCont
  exact ⟨{
    T6₀ := T6₀, htow := htow, collar_eq := hcol_eq, base_sub := hbase_sub,
    isPlus' := isPlus', F7_pos₀ := F7_pos₀,
    F7_pos₀_open_own := fun k t' u hu hmem => by
      have hcore : (HP.F7_pos k (oldOf k t')).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈
          range (HP.F7_pos k (oldOf k t')).disc.disc.core :=
        ⟨⟨u, mem_closedBall_zero_iff.mpr hu.le⟩,
          ((HP.F7_pos k (oldOf k t')).disc.disc.extMap_eq
            (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩
      rcases hbase_sub k hmem with (hk | hv) | hc
      · exact HP.open_keep k (oldOf k t') u hu (Or.inl hk)
      · rcases mem_iUnion.mp hv with ⟨j, hj⟩
        exact Set.disjoint_left.mp (MC.V_priv_disj_F7pos k j k (oldOf k t')) hj hcore
      · exact HP.open_keep k (oldOf k t') u hu (Or.inr hc),
    F7_pos₀_foreign := fun k t' l hne => by
      refine (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_).mono_right (hbase_sub l)
      · exact (HP.foreign_keep k (oldOf k t') l hne).mono_right subset_union_left
      · exact disjoint_iUnion_right.mpr fun j => (MC.V_priv_disj_F7pos l j k (oldOf k t')).symm
      · exact (HP.foreign_keep k (oldOf k t') l hne).mono_right subset_union_right,
    F7_pos₀_obs := fun k t' => HP.obs_clear k (oldOf k t'),
    F7_pos₀_pair_same := fun k t₁ t₂ hne => HP.pair_same k (fun h => hne (hold_inj k h)),
    F7_pos₀_pair_cross := fun k l hne t₁ t₂ => HP.pair_cross k l hne (oldOf k t₁) (oldOf l t₂),
    F7_pos₀_hop6 := fun k t' x hx => HP.hop6 k (oldOf k t') x hx,
    F_cont := F_cont, F_cont_sub := hFc_sub, F_cont_bdy := hFc_bdy }⟩

/-- **Unconditional Hop-26 Packaging (`p1bStep3_separatedCores_of_hop26`)**:
Actively executes gated **`v2_attack4_precontracted_routeB_in_budget`** (`54 ≤ 55` hops!) and
`p1bStep3_assemble_separatedSevenLevel` (`26 ≤ 47` hops). -/
theorem p1bStep3_separatedCores_of_hop26 (HD : P1BStep3Hop26SeparatedDisks D H5) :
    Nonempty (P1BDirectSeparatedSevenLevelPreData D H5) ∧
    Nonempty (P1BDirectStep3SeparatedCores D H5) := by
  have hS7 := p1bStep3_assemble_separatedSevenLevel HD.T6' HD.F7 HD.open_own HD.foreign_base
    HD.obs_clear HD.pair_same HD.pair_cross (m_rad := 26) (by omega) HD.hop26
  have hU_eps1 (k : OG.κ) : HasControlDiameter r (p1bEps1 ε) (H5.U k) :=
    hasControlDiameter_mono_radius (p1bStep3_deltaOut_le_eps1 ε) (H5.U_small k)
  have hN_eps1 (k : OG.κ) : HasControlDiameter r (p1bEps1 ε) (D.N₀ k) :=
    hasControlDiameter_mono_radius (p1bStep3_hr_deltaOut_le_eps1 ε) (D.hN₀_small k)
  let preC (k : OG.κ) : Set M :=
    (HD.T6' k).baseCarrier ∪ ⋃ t : (HD.T6' k).tower.Terminal, range (HD.F7 k t).disc.disc.core
  have hsmall (k : OG.κ) : HasControlDiameter r (p1bEpsInt ε) (preC k) := by
    let x₀ := (HD.T6' k).collar.collarMap p1bStep3_t6_anchorCollarPt
    obtain ⟨_, _, hx₀U, hx₀N⟩ := p1bStep3_t6_anchor_mem (HD.T6' k)
    have hto (x : M) (hx : x ∈ preC k) : P1BStep3SymEps1Chain r ε 27 x x₀ := by
      have h1 (hf : dist (r x) (r x₀) < p1bEps1 ε (r x))
          (hb : dist (r x₀) (r x) < p1bEps1 ε (r x₀)) : P1BStep3SymEps1Chain r ε 27 x x₀ := by
        refine ⟨fun i => if i.1 = 0 then x else x₀, by simp, by simp, fun i => ?_, fun i => ?_⟩
        · by_cases hi : i.1 = 0
          · simpa [hi] using hf
          · simpa [hi] using (p1bEps1 ε).pos (r x₀)
        · by_cases hi : i.1 = 0
          · simpa [hi] using hb
          · simpa [hi] using (p1bEps1 ε).pos (r x₀)
      rcases hx with (hxC | hxCol) | hxF
      · exact h1 (hU_eps1 k x (p1bStep3_t6_chart_sub_U (HD.T6' k) hxC) x₀ hx₀U)
          (hU_eps1 k x₀ hx₀U x (p1bStep3_t6_chart_sub_U (HD.T6' k) hxC))
      · exact h1 (hN_eps1 k x (p1bStep3_t6_collar_sub_N0 (HD.T6' k) hxCol) x₀ hx₀N)
          (hN_eps1 k x₀ hx₀N x (p1bStep3_t6_collar_sub_N0 (HD.T6' k) hxCol))
      · rcases mem_iUnion.mp hxF with ⟨t, hxt⟩
        obtain ⟨p, hp0, hp26, hf, hb⟩ := HD.hop26 k t x hxt
        let q : Fin 28 → M := fun i => if h : i.1 ≤ 26 then p ⟨i.1, by omega⟩ else x₀
        refine ⟨q, by simp [q, hp0], by simp [q], fun i => ?_, fun i => ?_⟩
        · by_cases hi : i.1 < 26
          · have hq0 : q i.castSucc = p (⟨i.1, hi⟩ : Fin 26).castSucc := by
              dsimp only [q]; simp only [Fin.val_castSucc, dite_eq_left (show i.1 ≤ 26 by omega)]; rfl
            have hq1 : q i.succ = p (⟨i.1, hi⟩ : Fin 26).succ := by
              dsimp only [q]; simp only [Fin.val_succ, dite_eq_left (show i.1 + 1 ≤ 26 by omega)]; rfl
            rw [hq0, hq1]; exact hf ⟨i.1, hi⟩
          · have hi26 : i.1 = 26 := by omega
            have hq0 : q i.castSucc = x₀ := by
              dsimp only [q]; simp only [Fin.val_castSucc, dite_eq_left (show i.1 ≤ 26 by omega)]
              convert hp26 using 2; exact Fin.ext hi26
            have hq1 : q i.succ = x₀ := by
              dsimp only [q]; simp only [Fin.val_succ, dite_eq_right (show ¬ i.1 + 1 ≤ 26 by omega)]
            rw [hq0, hq1, dist_self]; exact (p1bEps1 ε).pos _
        · by_cases hi : i.1 < 26
          · have hq0 : q i.castSucc = p (⟨i.1, hi⟩ : Fin 26).castSucc := by
              dsimp only [q]; simp only [Fin.val_castSucc, dite_eq_left (show i.1 ≤ 26 by omega)]; rfl
            have hq1 : q i.succ = p (⟨i.1, hi⟩ : Fin 26).succ := by
              dsimp only [q]; simp only [Fin.val_succ, dite_eq_left (show i.1 + 1 ≤ 26 by omega)]; rfl
            rw [hq0, hq1]; exact hb ⟨i.1, hi⟩
          · have hi26 : i.1 = 26 := by omega
            have hq0 : q i.castSucc = x₀ := by
              dsimp only [q]; simp only [Fin.val_castSucc, dite_eq_left (show i.1 ≤ 26 by omega)]
              convert hp26 using 2; exact Fin.ext hi26
            have hq1 : q i.succ = x₀ := by
              dsimp only [q]; simp only [Fin.val_succ, dite_eq_right (show ¬ i.1 + 1 ≤ 26 by omega)]
            rw [hq0, hq1, dist_self]; exact (p1bEps1 ε).pos _
    refine v2_attack4_precontracted_routeB_in_budget (k := 54) (by omega) fun x hx y hy => ?_
    obtain ⟨px, hpx0, hpx27, hxf, _⟩ := hto x hx
    obtain ⟨py, hpy0, hpy27, _, hyb⟩ := hto y hy
    let c : Fin 55 → M := fun i =>
      if h : i.1 ≤ 27 then px ⟨i.1, by omega⟩ else py ⟨54 - i.1, by omega⟩
    refine ⟨c, by simp [c, hpx0], by simp [c, hpy0], fun i => ?_⟩
    by_cases hi : i.1 < 27
    · have hc0 : c i.castSucc = px (⟨i.1, hi⟩ : Fin 27).castSucc := by
        dsimp only [c]; simp only [Fin.val_castSucc, dite_eq_left (show i.1 ≤ 27 by omega)]; rfl
      have hc1 : c i.succ = px (⟨i.1, hi⟩ : Fin 27).succ := by
        dsimp only [c]; simp only [Fin.val_succ, dite_eq_left (show i.1 + 1 ≤ 27 by omega)]; rfl
      rw [hc0, hc1]; exact hxf ⟨i.1, hi⟩
    · by_cases hi27 : i.1 = 27
      · have hc0 : c i.castSucc = py (⟨26, by omega⟩ : Fin 27).succ := by
          dsimp only [c]; simp only [Fin.val_castSucc, dite_eq_left (show i.1 ≤ 27 by omega)]
          exact (show px ⟨i.1, _⟩ = x₀ by convert hpx27 using 2; exact Fin.ext hi27).trans hpy27.symm
        have hc1 : c i.succ = py (⟨26, by omega⟩ : Fin 27).castSucc := by
          dsimp only [c]; simp only [Fin.val_succ, dite_eq_right (show ¬ i.1 + 1 ≤ 27 by omega)]
          congr 1; exact Fin.ext (by simp [hi27])
        rw [hc0, hc1]; exact hyb ⟨26, by omega⟩
      · let j : Fin 27 := ⟨53 - i.1, by omega⟩
        have hc0 : c i.castSucc = py j.succ := by
          dsimp only [c]; simp only [Fin.val_castSucc, dite_eq_right (show ¬ i.1 ≤ 27 by omega)]
          congr 1; exact Fin.ext (by dsimp [j]; omega)
        have hc1 : c i.succ = py j.castSucc := by
          dsimp only [c]; simp only [Fin.val_succ, dite_eq_right (show ¬ i.1 + 1 ≤ 27 by omega)]
          congr 1; exact Fin.ext (by dsimp [j]; omega)
        rw [hc0, hc1]; exact hyb j
  have hlf : LocallyFinite preC := p1bStep3_locallyFinite_of_epsInt_rooms (H5 := H5) preC hsmall (fun k =>
    ⟨(HD.T6' k).collar.collarMap p1bStep3_t6_anchorCollarPt,
      Or.inl (Or.inr (mem_range_self _)), Or.inl (p1bStep3_t6_anchor_mem (HD.T6' k)).2.2.1⟩)
  have hpw : Pairwise fun k l => Disjoint (preC k) (preC l) := fun k l hne =>
    Disjoint.union_left
      (Disjoint.union_right (p1bStep3_t6_baseCarrier_pairwise_disjoint HD.T6' hne)
        (disjoint_iUnion_right.mpr fun s => (HD.foreign_base l s k hne.symm).symm))
      (disjoint_iUnion_left.mpr fun t =>
        Disjoint.union_right (HD.foreign_base k t l hne)
          (disjoint_iUnion_right.mpr fun s => HD.pair_cross k l hne t s))
  have hcore_pt (k) (t : (HD.T6' k).tower.Terminal) (u : Euc2) (hu : ‖u‖ < 1) :
      (HD.F7 k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ range (HD.F7 k t).disc.disc.core :=
    ⟨⟨u, mem_closedBall_zero_iff.mpr hu.le⟩,
      ((HD.F7 k t).disc.disc.extMap_eq
        (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩
  exact ⟨hS7, ⟨{
    T6' := HD.T6', F7 := HD.F7,
    preCarrier_allowed := fun k => by
      rintro x ((hc | hcol) | hf)
      · exact Or.inr (H5.U_sub_ext k (p1bStep3_t6_chart_sub_U (HD.T6' k) hc))
      · exact Or.inl (p1bStep3_t6_collar_sub_N0 (HD.T6' k) hcol)
      · rcases mem_iUnion.mp hf with ⟨t, hxt⟩
        exact Or.inr ((HD.obs_clear k t).subset_compl_right hxt),
    preCarrier_small := hsmall, preCarrier_lf := hlf, preCarrier_pw := hpw,
    F7_int_avoid_base := fun k t u hu hm => HD.open_own k t u hu (Or.inl hm),
    F7_int_avoid_collar := fun k t u hu hm =>
      HD.open_own k t u hu (Or.inr (image_subset_range _ _ hm)),
    F7_int_avoid_obs := fun k t u hu hm =>
      Set.disjoint_left.mp (HD.obs_clear k t) (hcore_pt k t u hu) hm,
    F7_int_pw := fun k t s hne => (HD.pair_same k hne).mono
      (by rintro _ ⟨u, hu, rfl⟩; exact hcore_pt k t u (mem_ball_zero_iff.mp hu))
      (by rintro _ ⟨u, hu, rfl⟩; exact hcore_pt k s u (mem_ball_zero_iff.mp hu)) }⟩⟩

end Sub1Packets

/-! ## Section 2 — The 5 Named 2nd-Level Sublemma Propositions (`3A-1` .. `3A-5`) -/

section Sub1Props

/-- **3A-1**: Internal `4 → 1` pre-contraction (using `S0.lift_modeI` from gated
`p1bStep3_lift_oaiTower_step`) + single external `1 → 0` contraction → `cap7'` (`R₁ ≤ 3` hops). -/
def P1BStep3Sub1A_PrecontractAndDuals : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) (S0 : P1BStep3Stage0Data C1),
    Nonempty (P1BStep3PrecontractedCaps S0)

/-- **3A-2**: Half-1 separation of all `(+)`-side Level-7 outlet disks `F7_pos` (`≤ 6` hops). -/
def P1BStep3Sub1B_Half1SeparatePlusCaps : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) (S0 : P1BStep3Stage0Data C1),
    P1BStep3PrecontractedCaps S0 → Nonempty (P1BStep3Half1PlusCaps S0)

/-- **3A-3**: Replacement `(-)`-side Stage-6 charts inside `S0.U_priv` (from gated
`p1bStep3_stage6_embedded_modelDisk`) + rooms `V_priv ⊆ S0.U_in` + twist vectors `twist_m`. -/
def P1BStep3Sub1C_BuildMinusStage6Charts : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) (S0 : P1BStep3Stage0Data C1)
    (HP : P1BStep3Half1PlusCaps S0),
    Nonempty (P1BStep3MinusStage6Charts S0 HP)

/-- **3A-4**: Smooth balanced body-clear & `F7_pos`-clear `(-)`-side Level-7 disks `G7_neg` (`≤ 10` hops)
from the intrinsic `π₁`-null continuous fills `F_cont` on grafted `T6₀`. -/
def P1BStep3Sub1D_MinusOutletFillsAndTwist : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) (S0 : P1BStep3Stage0Data C1)
    (HP : P1BStep3Half1PlusCaps S0) (MC : P1BStep3MinusStage6Charts S0 HP),
    P1BStep3GraftedWithContFills S0 HP MC → Nonempty (P1BStep3BodyClearMinusCaps D H5)

/-- **3A-5**: Half-2 separation into globally pairwise core-disjoint balanced `F7` (`≤ 26` hops,
`diam ≤ 54 ≤ 55`). -/
def P1BStep3Sub1E_Half2SeparateMinusCaps : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D),
    P1BStep3BodyClearMinusCaps D H5 → Nonempty (P1BStep3Hop26SeparatedDisks D H5)

/-- Bundled 2nd-level named sublemma hypothesis for **`P1BDirectV2Step3Sub1_PrecontractAndSeparate`**. -/
structure P1BDirectV2Step3Sub1SublemmasHyp : Prop where
  sub1A_precontract : P1BStep3Sub1A_PrecontractAndDuals
  sub1B_half1Plus : P1BStep3Sub1B_Half1SeparatePlusCaps
  sub1C_minusStage6 : P1BStep3Sub1C_BuildMinusStage6Charts
  sub1D_minusFills : P1BStep3Sub1D_MinusOutletFillsAndTwist
  sub1E_half2Minus : P1BStep3Sub1E_Half2SeparateMinusCaps

end Sub1Props

/-! ## Section 3 — 2nd-Level Top-Down Reduction Theorems -/

section TopDownReductions

private theorem p1bStep3_run_sub1_pipeline
    (h : P1BDirectV2Step3Sub1SublemmasHyp)
    (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) :
    Nonempty (P1BDirectSeparatedSevenLevelPreData D H5) ∧
    Nonempty (P1BDirectStep3SeparatedCores D H5) := by
  obtain ⟨S0⟩ := p1bStep3_build_stage0 C1
  obtain ⟨PC⟩ := h.sub1A_precontract ε P OG D H5 C1 S0
  obtain ⟨HP⟩ := h.sub1B_half1Plus ε P OG D H5 C1 S0 PC
  obtain ⟨MC⟩ := h.sub1C_minusStage6 ε P OG D H5 C1 S0 HP
  obtain ⟨GF⟩ := p1bStep3_graft_twisted_minus_stage6 S0 HP MC
  obtain ⟨BM⟩ := h.sub1D_minusFills ε P OG D H5 C1 S0 HP MC GF
  obtain ⟨HD⟩ := h.sub1E_half2Minus ε P OG D H5 BM
  exact p1bStep3_separatedCores_of_hop26 HD

/-- **2nd-Level Top-Down Reduction for `3A` (Parametric Witness-Chain Form)**. -/
theorem swarm_p1bDirectV2_step3Sub1Extra_of_sublemmas
    {Extra1 : P1BDirectV2Extra1Pred} {Extra2 : P1BDirectV2Extra2Pred}
    (h : P1BDirectV2Step3Sub1SublemmasHyp) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate Extra1 Extra2 := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 _ _
  exact (p1bStep3_run_sub1_pipeline h ε P OG D H5 C1).2

/-- **2nd-Level Top-Down Reduction for `3A` (`P1BDirectV2Step3Sub1_PrecontractAndSeparate`)**. -/
theorem swarm_p1bDirectV2_step3Sub1_of_sublemmas
    (h : P1BDirectV2Step3Sub1SublemmasHyp) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  swarm_p1bDirectV2_step3Sub1Extra_of_sublemmas h

/-- **Direct Top-Down Reduction for ALL of `P1BDirectV2Step3`** (`m_rad = 26`, `diam ≤ 54 ≤ 55`). -/
theorem swarm_p1bDirectV2_step3_of_sub1Sublemmas
    (h : P1BDirectV2Step3Sub1SublemmasHyp) :
    P1BDirectV2Step3 := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1
  exact (p1bStep3_run_sub1_pipeline h ε P OG D H5 C1).1

end TopDownReductions

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_graft_twisted_minus_stage6
#print axioms Poincare4DModern.Core.p1bStep3_separatedCores_of_hop26
#print axioms Poincare4DModern.Core.swarm_p1bDirectV2_step3Sub1_of_sublemmas
#print axioms Poincare4DModern.Core.swarm_p1bDirectV2_step3_of_sub1Sublemmas
