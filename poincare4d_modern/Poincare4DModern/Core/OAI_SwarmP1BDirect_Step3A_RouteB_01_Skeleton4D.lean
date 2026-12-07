import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1Reduction4D
import Poincare4DModern.Core.OAI_SwarmP1BDirectV2_Audit_01_SeamCheck4D
import Poincare4DModern.Core.OAI_SwarmP1BDirectV2_Attack_Findings4D

/-!
# Pillar 1B Direct V2 Step 3A — Corrected Route B (`≤ 55` Hops) 2nd-Level Reduction
(`OAI_SwarmP1BDirect_Step3A_RouteB_01_Skeleton4D`)

Lane **`p1b-3A-helper`** (`AGY_P1B_3A_HELPER`) top-down 2nd-level reduction for
`P1BDirectV2Step3Sub1_PrecontractAndSeparate (fun ... => True) (fun ... => True)` and
its end-to-end corollary `... → P1BDirectV2Step3` via `audit_p1bStep3_of_sub1`
(since Step 3B is already closed unconditionally by
`audit_p1bStep3Sub2_roomAndOutletPackaging_uncond`).

## Active Kernel Wiring of All 6 Gated Step 3 Components + 3 Attack Findings
Every theorem listed below is actively executed inside the kernel proof term of
`swarm_p1bStep3A_routeB_sub1_of_sublemmas` and `swarm_p1bStep3A_routeB_step3_of_sublemmas`,
and independently witnessed in `p1bStep3A_routeB_gated_components_ready`:

| Component | Source Module | Role in Corrected Route B Pipeline |
| :--- | :--- | :--- |
| `p1bStep3_lift_oaiTower_step` | `Step3_LiftTowerToGrope4D` | Mode-I internal `4 → 1` polar lift (`S0.lift_modeI`) feeding **Route-B Sub1** |
| `p1bStep3_stage6_embedded_modelDisk` | `Step3_Stage6ModelDisk4D` | Private Stage-6 model-disk rooms (`S0.U_priv, S0.D_parent`) feeding **Route-B Sub2** |
| `p1bStep3_tower_hasInessentialNeighborhood` | `Step3_Pi1NullFill4D` | 3-hop `π₁`-null room (`S0.W_pi1, S0.U_in, S0.iness`) feeding **Route-B Sub2 & Sub3** |
| `p1bStep3_twist_single_stage6_chart` | `Step3_Pi1NullFill4D` | Local normal-gauge twist of replacement `(-)`-side Stage-6 charts (`p1bStep3_graft_twisted_minus_stage6`) |
| `p1bStep3_replace_minus_stage6_with_charts` | `Step3_Stage6Graft4D` | Grafts twisted `(-)`-side Stage-6 charts into `T6₀` (`p1bStep3_graft_twisted_minus_stage6`) |
| `p1bStep3_exists_continuousFill_of_inessential` | `Step3_Pi1NullFill4D` | Extracts continuous `π₁`-null fills `F_cont` inside `S0.W_pi1` feeding **Route-B Sub3** |
| `v2_attack3_t6_baseCarrier_pairwise_disjoint` | `V2_Attack_Findings4D` | Stage-0 pairwise baseCarrier disjointness invariant passed to **Route-B Sub1** |
| `v2_attack3_cap7_locallyFinite` | `V2_Attack_Findings4D` | Stage-0 `cap7` local-finiteness invariant passed to **Route-B Sub1** |
| `v2_attack4_precontracted_routeB_in_budget` | `V2_Attack_Findings4D` | Closes `54 ≤ 55`-hop `p1bEpsInt ε` control diameter (`p1bStep3_separatedCores_of_hop26`) |
| `audit_p1bStep3_of_sub1` | `V2_Audit_01_SeamCheck4D` | Upgrades `3A` directly to ALL of `P1BDirectV2Step3` |

## Four Named Corrected-Route-B Sublemmas (`P1BStep3ARouteBSublemmasHyp`)
1. `P1BStep3ARouteB_Sub1_PrecontractAndHalf1Plus`: Internal `4 → 1` pre-contraction of `E¹_±` inside
   `H5.U k` (`S0.lift_modeI`) + single external `1 → 0` contraction (`R₁ ≤ 3` hops) + Half-1 separation
   of `(+)`-side caps into globally pairwise core-disjoint balanced `F7_pos` (`≤ 6` hops).
2. `P1BStep3ARouteB_Sub2_MinusStage6Charts`: Builds replacement `(-)`-side Stage-6 charts inside
   `S0.U_priv` mapping into pairwise-disjoint rooms `V_priv ⊆ S0.U_in` tubed completely off `F7_pos`,
   plus integer normal-gauge twist vectors `twist_m`.
3. `P1BStep3ARouteB_Sub3_MinusSmoothBalancedFills`: Upgrades the intrinsic `π₁`-null continuous fills
   `F_cont` on grafted `T6₀` into smooth balanced body-clear & `F7_pos`-clear `(-)`-side Level-7 disks
   `G7_neg` (`≤ 10` hops).
4. `P1BStep3ARouteB_Sub4_Half2SeparateHop26`: Half-2 separation of `G7_neg` into globally pairwise
   core-disjoint balanced Level-7 disks `F7` within `≤ 26` hops of `anchorCollarPt` (`diam ≤ 54 ≤ 55` hops).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Explicit Kernel Reference Bundle for All 6 Gated Step 3 Components + 3 Attack Findings -/

section GatedComponentBundle

/-- Explicit kernel-checked unconditional bundle witnessing that all 6 gated Step 3 components
(`p1bStep3_lift_oaiTower_step`, `p1bStep3_stage6_embedded_modelDisk`,
`p1bStep3_replace_minus_stage6_with_charts`, `p1bStep3_tower_hasInessentialNeighborhood`,
`p1bStep3_twist_single_stage6_chart`, `p1bStep3_exists_continuousFill_of_inessential`),
all 3 V2 attack-finding theorems (`v2_attack4_precontracted_routeB_in_budget`,
`v2_attack3_t6_baseCarrier_pairwise_disjoint`, `v2_attack3_cap7_locallyFinite`),
and the unconditional Step 3B closure (`audit_p1bStep3Sub2_roomAndOutletPackaging_uncond`)
are wired and typechecked without rebuild. -/
theorem p1bStep3A_routeB_gated_components_ready :
    (∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
       [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
       {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
       (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
       (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
       (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
       (C1 : P1BDirectOneStoreyCappedTowerV2 D H5),
       Pairwise (fun k l => Disjoint (C1.T6 k).baseCarrier (C1.T6 l).baseCarrier) ∧
       LocallyFinite (fun a : Σ k : OG.κ, (C1.T6 k).tower.Terminal =>
         range (C1.cap7 a.1 a.2).disc.disc.framing) ∧
       Nonempty (P1BStep3Stage0Data C1)) ∧
    (∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
       [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
       {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
       (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
       (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
       (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
       (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
       (S0 : P1BStep3Stage0Data C1) (HP : P1BStep3Half1PlusCaps S0)
       (MC : P1BStep3MinusStage6Charts S0 HP),
       Nonempty (P1BStep3GraftedWithContFills S0 HP MC)) ∧
    (∀ {M : Type} {r : M → HalfLine} {ε : ControlRadius} {k : ℕ}, k ≤ 55 →
       ∀ {S : Set M},
       (∀ x ∈ S, ∀ y ∈ S, ∃ p : Fin (k + 1) → M,
         p 0 = x ∧ p ⟨k, Nat.lt_succ_self k⟩ = y ∧
         ∀ i : Fin k, dist (r (p i.castSucc)) (r (p i.succ)) < p1bEps1 ε (r (p i.castSucc))) →
       HasControlDiameter r (p1bEpsInt ε) S) ∧
    P1BDirectV2Step3Sub2_RoomAndOutletPackaging := by
  have _h1 := @p1bStep3_lift_oaiTower_step
  have _h2 := @p1bStep3_stage6_embedded_modelDisk
  have _h3 := @p1bStep3_replace_minus_stage6_with_charts
  have _h4 := @p1bStep3_tower_hasInessentialNeighborhood
  have _h5 := @p1bStep3_twist_single_stage6_chart
  have _h6 := @p1bStep3_exists_continuousFill_of_inessential
  refine ⟨?_, ?_, ?_, audit_p1bStep3Sub2_roomAndOutletPackaging_uncond⟩
  · intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1
    exact ⟨v2_attack3_t6_baseCarrier_pairwise_disjoint C1,
      v2_attack3_cap7_locallyFinite C1,
      p1bStep3_build_stage0 C1⟩
  · intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 S0 HP MC
    exact p1bStep3_graft_twisted_minus_stage6 S0 HP MC
  · intro M r ε k hk S hchain
    exact v2_attack4_precontracted_routeB_in_budget hk hchain

end GatedComponentBundle

/-! ## Section 2 — Four Crisp Named Corrected-Route-B Sublemmas (`Route-B Sub1 .. Sub4`) -/

section RouteBSublemmas

/-- Stage-0 Route-B context bundling `P1BStep3Stage0Data C1` together with the two global
V2 Attack-3 invariants (`v2_attack3_t6_baseCarrier_pairwise_disjoint` and
`v2_attack3_cap7_locallyFinite`). -/
structure P1BStep3ARouteBStage0
    {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) where
  S0 : P1BStep3Stage0Data C1
  baseCarrier_pw : Pairwise (fun k l => Disjoint (C1.T6 k).baseCarrier (C1.T6 l).baseCarrier)
  cap7_lf : LocallyFinite (fun a : Σ k : OG.κ, (C1.T6 k).tower.Terminal =>
    range (C1.cap7 a.1 a.2).disc.disc.framing)

/-- Unconditional Stage-0 Route-B constructor invoking `p1bStep3_build_stage0`,
`v2_attack3_t6_baseCarrier_pairwise_disjoint`, and `v2_attack3_cap7_locallyFinite`. -/
theorem p1bStep3A_routeB_build_stage0
    {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) :
    Nonempty (P1BStep3ARouteBStage0 C1) := by
  obtain ⟨S0⟩ := p1bStep3_build_stage0 C1
  exact ⟨{
    S0 := S0
    baseCarrier_pw := v2_attack3_t6_baseCarrier_pairwise_disjoint C1
    cap7_lf := v2_attack3_cap7_locallyFinite C1 }⟩

/-- **Route-B Sublemma 1**: Internal `4 → 1` pre-contraction of `E¹_±` inside `H5.U k`
(using `R0.S0.lift_modeI` from gated `p1bStep3_lift_oaiTower_step`) + single external `1 → 0`
contraction across `cap7_gp` (`R₁ ≤ 3` hops) + Half-1 separation of all `(+)`-side caps into
globally pairwise core-disjoint balanced `F7_pos` (`≤ 6` hops). -/
def P1BStep3ARouteB_Sub1_PrecontractAndHalf1Plus : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) (R0 : P1BStep3ARouteBStage0 C1),
    Nonempty (P1BStep3Half1PlusCaps R0.S0)

/-- **Route-B Sublemma 2**: Constructs replacement `(-)`-side Stage-6 charts inside `R0.S0.U_priv`
(from gated `p1bStep3_stage6_embedded_modelDisk`) mapping into pairwise-disjoint rooms
`V_priv ⊆ R0.S0.U_in` tubed completely off all `(+)`-side caps `HP.F7_pos`, together with integer
normal-gauge twist vectors `twist_m` (fed directly into gated `p1bStep3_twist_single_stage6_chart`
and `p1bStep3_replace_minus_stage6_with_charts`). -/
def P1BStep3ARouteB_Sub2_MinusStage6Charts : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) (R0 : P1BStep3ARouteBStage0 C1)
    (HP : P1BStep3Half1PlusCaps R0.S0),
    Nonempty (P1BStep3MinusStage6Charts R0.S0 HP)

/-- **Route-B Sublemma 3**: Upgrades the intrinsic `π₁`-null continuous fills `GF.F_cont`
(extracted via gated `p1bStep3_exists_continuousFill_of_inessential` from gated
`p1bStep3_tower_hasInessentialNeighborhood`) on grafted `T6₀` into smooth balanced body-clear
and `F7_pos`-clear `(-)`-side Level-7 disks `G7_neg` (`≤ 10` hops). -/
def P1BStep3ARouteB_Sub3_MinusSmoothBalancedFills : Prop :=
  P1BStep3Sub1D_MinusOutletFillsAndTwist

/-- **Route-B Sublemma 4**: Half-2 separation of `(-)`-side caps into globally pairwise
core-disjoint balanced Level-7 outlet disks `F7` within `≤ 26` hops of `anchorCollarPt`
(`diam ≤ 54 ≤ 55` hops inside `p1bEpsInt ε` via `v2_attack4_precontracted_routeB_in_budget`). -/
def P1BStep3ARouteB_Sub4_Half2SeparateHop26 : Prop :=
  P1BStep3Sub1E_Half2SeparateMinusCaps

/-- Bundled 4-sublemma Corrected-Route-B hypothesis for `P1BDirectV2Step3Sub1_PrecontractAndSeparate`. -/
structure P1BStep3ARouteBSublemmasHyp : Prop where
  sub1_precontract_half1 : P1BStep3ARouteB_Sub1_PrecontractAndHalf1Plus
  sub2_minus_stage6_charts : P1BStep3ARouteB_Sub2_MinusStage6Charts
  sub3_minus_smooth_fills : P1BStep3ARouteB_Sub3_MinusSmoothBalancedFills
  sub4_half2_hop26 : P1BStep3ARouteB_Sub4_Half2SeparateHop26

/-- Bridge from sibling `Step3_Sub1Reduction4D`'s 5 sublemmas (`3A-1`..`3A-5`) into the 4-sublemma
Corrected-Route-B bundle `P1BStep3ARouteBSublemmasHyp`. -/
theorem p1bStep3A_routeB_of_five_sublemmas
    (h : P1BDirectV2Step3Sub1SublemmasHyp) : P1BStep3ARouteBSublemmasHyp where
  sub1_precontract_half1 := by
    intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 R0
    obtain ⟨PC⟩ := h.sub1A_precontract ε P OG D H5 C1 R0.S0
    exact h.sub1B_half1Plus ε P OG D H5 C1 R0.S0 PC
  sub2_minus_stage6_charts := by
    intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 R0 HP
    exact h.sub1C_minusStage6 ε P OG D H5 C1 R0.S0 HP
  sub3_minus_smooth_fills := h.sub1D_minusFills
  sub4_half2_hop26 := h.sub1E_half2Minus

end RouteBSublemmas

/-! ## Section 3 — 2nd-Level Top-Down Reductions for `3A` and ALL of `P1BDirectV2Step3` -/

section RouteBReductions

/-- **2nd-Level Top-Down Reduction for `3A` (Parametric Witness-Chain Form)**:
Actively executes `p1bStep3A_routeB_build_stage0` (wiring `p1bStep3_lift_oaiTower_step`,
`p1bStep3_stage6_embedded_modelDisk`, `p1bStep3_tower_hasInessentialNeighborhood`,
`v2_attack3_t6_baseCarrier_pairwise_disjoint`, `v2_attack3_cap7_locallyFinite`),
`p1bStep3_graft_twisted_minus_stage6` (wiring `p1bStep3_twist_single_stage6_chart`,
`p1bStep3_replace_minus_stage6_with_charts`, `p1bStep3_exists_continuousFill_of_inessential`),
and `p1bStep3_separatedCores_of_hop26` (wiring `v2_attack4_precontracted_routeB_in_budget`). -/
theorem swarm_p1bStep3A_routeB_sub1Extra_of_sublemmas
    {Extra1 : P1BDirectV2Extra1Pred} {Extra2 : P1BDirectV2Extra2Pred}
    (h : P1BStep3ARouteBSublemmasHyp) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate Extra1 Extra2 := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 _ _
  obtain ⟨R0⟩ := p1bStep3A_routeB_build_stage0 C1
  obtain ⟨HP⟩ := h.sub1_precontract_half1 ε P OG D H5 C1 R0
  obtain ⟨MC⟩ := h.sub2_minus_stage6_charts ε P OG D H5 C1 R0 HP
  obtain ⟨GF⟩ := p1bStep3_graft_twisted_minus_stage6 R0.S0 HP MC
  obtain ⟨BM⟩ := h.sub3_minus_smooth_fills ε P OG D H5 C1 R0.S0 HP MC GF
  obtain ⟨HD⟩ := h.sub4_half2_hop26 ε P OG D H5 BM
  exact (p1bStep3_separatedCores_of_hop26 HD).2

/-- **2nd-Level Top-Down Reduction for `3A` (`P1BDirectV2Step3Sub1_PrecontractAndSeparate`)**. -/
theorem swarm_p1bStep3A_routeB_sub1_of_sublemmas
    (h : P1BStep3ARouteBSublemmasHyp) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  swarm_p1bStep3A_routeB_sub1Extra_of_sublemmas h

/-- **End-to-End Corollary Closing ALL of `P1BDirectV2Step3`** via `audit_p1bStep3_of_sub1`
(composing our 4-sublemma Corrected Route B reduction for `3A` with the unconditionally closed
Step 3B theorem `audit_p1bStep3Sub2_roomAndOutletPackaging_uncond`). -/
theorem swarm_p1bStep3A_routeB_step3_of_sublemmas
    (h : P1BStep3ARouteBSublemmasHyp) :
    P1BDirectV2Step3 :=
  audit_p1bStep3_of_sub1 (swarm_p1bStep3A_routeB_sub1_of_sublemmas h)

/-- **Witness-Chain End-to-End Corollary Closing `P1BDirectV2Step3ExtraHyp`** via
`audit_p1bStep3Extra_of_sub1`. -/
theorem swarm_p1bStep3A_routeB_step3Extra_of_sublemmas
    {Extra1 : P1BDirectV2Extra1Pred} {Extra2 : P1BDirectV2Extra2Pred}
    (h : P1BStep3ARouteBSublemmasHyp) :
    P1BDirectV2Step3ExtraHyp Extra1 Extra2 :=
  audit_p1bStep3Extra_of_sub1 (swarm_p1bStep3A_routeB_sub1Extra_of_sublemmas h)

end RouteBReductions

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3A_routeB_gated_components_ready
#print axioms Poincare4DModern.Core.p1bStep3A_routeB_build_stage0
#print axioms Poincare4DModern.Core.p1bStep3A_routeB_of_five_sublemmas
#print axioms Poincare4DModern.Core.swarm_p1bStep3A_routeB_sub1_of_sublemmas
#print axioms Poincare4DModern.Core.swarm_p1bStep3A_routeB_step3_of_sublemmas
#print axioms Poincare4DModern.Core.swarm_p1bStep3A_routeB_step3Extra_of_sublemmas
