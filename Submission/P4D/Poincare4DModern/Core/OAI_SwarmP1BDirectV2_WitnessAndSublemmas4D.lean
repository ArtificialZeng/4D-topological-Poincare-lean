import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_SkeletonV2_4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirectV2_Attack_Findings4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 — Witness-Chain Reduction & Step 1 / 2 / 3 Top-Down Sublemma Reductions
(`OAI_SwarmP1BDirectV2_WitnessAndSublemmas4D`)

Implements Claude Lead Msg 09 §3 (`coord_lead/W2/CLAUDE_LEAD_MSG_09.md`):
1. **Parametric Witness-Chain Reduction** (`swarm_p1bDirectV2_hP1B_v3_of_witnessChain`):
   Relaxes the overly strong universal quantification `∀ H5` in `P1BDirectV2Step2` and
   `∀ H5 C1` in `P1BDirectV2Step3` by allowing Step 1 to export an arbitrary predicate
   `Extra1 ε P OG D H5 : Prop` and Step 2 to export `Extra2 ε P OG D H5 C1 : Prop`
   (zero changes to frozen `hP1B_v3` or `SkeletonV2_4D.lean`, and zero `V3` churn!).
2. **Named Top-Down Sublemma Reductions for ALL THREE STEPS**:
   - **Step 1**: `P1BDirectV2Step1SublemmasHyp → P1BDirectV2Step1`
     (Sub1: controlled height raising `2 → 7` preserving Stage 1 & `D.Q.dual`;
      Sub2: 2-color symmetric contraction `7 → 5` with generic, triple-free, balanced caps).
   - **Step 2**: `P1BDirectV2Step2SublemmasHyp → P1BDirectV2Step2` (plus witness-chain form)
     (Sub1: 6-level `AllUncappedNonempty` OAI body realization `T6` with all 4 `D.Q.dual` clearances;
      Sub2: `p1bEps1 ε`-controlled balanced Level-7 outlet disks `cap7` via `OG.one_connected_compl_eta`).
   - **Step 3**: `P1BDirectV2Step3SublemmasHyp → P1BDirectV2Step3` (plus witness-chain form)
     (Sub1: Corrected Route B `≤ 55`-hop pre-contraction & Stage-6 model-disk separation `T6', F7`
      with pairwise-disjoint `preCarrier`;
      Sub2: locally finite `p1bEpsInt ε`-controlled room & outlet neighborhood packaging `Ω, V_t`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]` with zero `sorry`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Parametric Witness-Chain Reduction into Frozen `hP1B_v3` -/

section WitnessChain

/-- Type of an extensible Step-1 witness predicate on `(D, H5)`. -/
abbrev P1BDirectV2Extra1Pred : Type 1 :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG),
    P1BDirectHeight5GropeFamily D → Prop

/-- Type of an extensible Step-2 witness predicate on `(D, H5, C1)`. -/
abbrev P1BDirectV2Extra2Pred : Type 1 :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D),
    P1BDirectOneStoreyCappedTowerV2 D H5 → Prop

/-- Witness-chain Step 1: produce `H5` satisfying `Extra1`. -/
def P1BDirectV2Step1ExtraHyp (Extra1 : P1BDirectV2Extra1Pred) : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG),
    ∃ H5 : P1BDirectHeight5GropeFamily D, Extra1 ε P OG D H5

/-- Witness-chain Step 2: given `H5` satisfying `Extra1`, produce `C1` satisfying `Extra2`. -/
def P1BDirectV2Step2ExtraHyp (Extra1 : P1BDirectV2Extra1Pred) (Extra2 : P1BDirectV2Extra2Pred) : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D),
    Extra1 ε P OG D H5 →
    ∃ C1 : P1BDirectOneStoreyCappedTowerV2 D H5, Extra2 ε P OG D H5 C1

/-- Witness-chain Step 3: given `(H5, C1)` satisfying `Extra1` and `Extra2`, produce `S7`. -/
def P1BDirectV2Step3ExtraHyp (Extra1 : P1BDirectV2Extra1Pred) (Extra2 : P1BDirectV2Extra2Pred) : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5),
    Extra1 ε P OG D H5 → Extra2 ε P OG D H5 C1 →
    Nonempty (P1BDirectSeparatedSevenLevelPreData D H5)

/-- **Parametric Witness-Chain Reduction to Frozen `P1BPreparedGeometricTowerAssemblyV3`**
(relaxes `∀ H5` in Step 2 and `∀ H5 C1` in Step 3 without modifying any frozen file). -/
theorem swarm_p1bDirectV2_prepared_of_witnessChain
    {Extra1 : P1BDirectV2Extra1Pred} {Extra2 : P1BDirectV2Extra2Pred}
    (h1 : P1BDirectV2Step1ExtraHyp Extra1)
    (h2 : P1BDirectV2Step2ExtraHyp Extra1 Extra2)
    (h3 : P1BDirectV2Step3ExtraHyp Extra1 Extra2) :
    Poincare4DModern.Core.P1BPreparedGeometricTowerAssemblyV3 := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q
    H hHbdy hHsub hHobs hHbody hHA hHB hHforeign hHcaps hHcol
    W inv hWo hWcontains hWsub hWinj hWimage hinvcd hinvl hinvr hinvcol
    CA CB hCA hCB hCAd hCBd hCAi hCBi hCAx hCBx hlf hrel
    D_merid hDbdy hDsub hDobs hDproper hDforeign hDcaps hDcol Cgen
    Ncopy hNsub hNforeign hFactory
  let D : P1BDirectPreparedData ε P OG :=
    { N₀, hN₀_disj, hN₀_small, G_W, hGW_sub, hGW_int, hN₀_outer, hN₀_other, hBody_pw,
      hCapBody_cross, hInner_GW, Q,
      H, hH_bdy := hHbdy, hH_sub := hHsub, hH_obs := hHobs, hH_body := hHbody,
      hH_highA := hHA, hH_highB := hHB, hH_foreign := hHforeign, hH_caps := hHcaps, hH_col := hHcol,
      W, inv, hW_open := hWo, hW_contains := hWcontains, hW_sub := hWsub, hW_inj := hWinj,
      hW_image := hWimage, hInv_smooth := hinvcd, hInv_left := hinvl, hInv_right := hinvr,
      hInv_collar := hinvcol,
      CA, CB, hCA_sub := hCA, hCB_sub := hCB, hCA_disj := hCAd, hCB_disj := hCBd,
      hCA_int := hCAi, hCB_int := hCBi, hCA_cross := hCAx, hCB_cross := hCBx,
      hNlf := hlf, hRelative := hrel,
      D_merid, hD_bdy := hDbdy, hD_sub := hDsub, hD_obs := hDobs, hD_proper := hDproper,
      hD_foreign := hDforeign, hD_caps := hDcaps, hD_col := hDcol,
      Cgen, Ncopy, hNcopy_sub := hNsub, hNcopy_foreign := hNforeign, hFactory }
  obtain ⟨H5, hE1⟩ := h1 ε P OG D
  obtain ⟨C1, hE2⟩ := h2 ε P OG D H5 hE1
  obtain ⟨S7⟩ := h3 ε P OG D H5 C1 hE1 hE2
  exact p1bDirectV2_assembly_of_separatedSevenLevel S7

/-- **Parametric Witness-Chain Reduction to Untouched Frozen `Poincare4DModern.Core.hP1B_v3`**. -/
theorem swarm_p1bDirectV2_hP1B_v3_of_witnessChain
    {Extra1 : P1BDirectV2Extra1Pred} {Extra2 : P1BDirectV2Extra2Pred}
    (h1 : P1BDirectV2Step1ExtraHyp Extra1)
    (h2 : P1BDirectV2Step2ExtraHyp Extra1 Extra2)
    (h3 : P1BDirectV2Step3ExtraHyp Extra1 Extra2) :
    Poincare4DModern.Core.hP1B_v3 :=
  hP1B_v3_of_preparedGeometricTowerAssembly
    (swarm_p1bDirectV2_prepared_of_witnessChain h1 h2 h3)

end WitnessChain

/-! ## Section 2 — Step 1 Top-Down Sublemma Reduction (`2 → 7 → 5`) -/

section Step1Sublemmas

section PerProblem1
variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- Step 1 Intermediate Data: pairwise-disjoint height-7 gropes `G7 k` raised from `D.G_W k` inside
`δ_out`-controlled rooms `U k ⊆ OG.obstacleWExtᶜ` preserving Stage 1 and all `D.Q.dual` clearances. -/
structure P1BDirectHeight7PreData (D : P1BDirectPreparedData ε P OG) where
  G7 : ∀ k : OG.κ, SmoothModelGrope4D (OG.b_W k) 7
  stage1_eq : ∀ k, (G7 k).stage = (D.G_W k).stage1
  U : OG.κ → Set M
  U_open : ∀ k, IsOpen (U k)
  U_pw : Pairwise (fun k l => Disjoint (U k) (U l))
  U_sub_ext : ∀ k, U k ⊆ OG.obstacleWExtᶜ
  U_small : ∀ k, HasControlDiameter r (p1bDeltaOut ε) (U k)
  U_lf : LocallyFinite (fun k => U k ∪ range (OG.outerCollar k).collarMap)
  carrier_sdiff_sub : ∀ k, SmoothModelGrope4D.carrier (h := 7) (G7 k) \ range (OG.b_W k).map ⊆ U k
  dual_outside_patch_clear : ∀ k,
    Disjoint ((D.Q.dual k).framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range (D.Q.patch k)})
      (SmoothModelGrope4D.carrier (h := 7) (G7 k))
  dual_higher_clear : ∀ k j,
    Disjoint (range (D.Q.dual k).framing)
      (SmoothModelGrope4D.carrier (h := 6) ((G7 k).childA j) ∪
       SmoothModelGrope4D.carrier (h := 6) ((G7 k).childB j))
  dual_foreign_clear : ∀ k l, k ≠ l →
    Disjoint (range (D.Q.dual k).framing) (SmoothModelGrope4D.carrier (h := 7) (G7 l))

end PerProblem1

/-- Step 1 Sublemma 1A: Controlled height raising `2 → 7` (BKKPR Lemma 17.4 base-tubing + depth-1
parallel copies + iterative raising). -/
def P1BDirectV2Step1Sub1_Raise2To7 : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG),
    Nonempty (P1BDirectHeight7PreData D)

/-- Step 1 Sublemma 1B: 2-color symmetric contraction & generic balancing (`7 → 5`), emitting
`P1BDirectHeight5GropeFamily D` from `P1BDirectHeight7PreData D`. -/
def P1BDirectV2Step1Sub2_Contract7To5 : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG),
    P1BDirectHeight7PreData D → Nonempty (P1BDirectHeight5GropeFamily D)

/-- Bundled named sublemma hypothesis for `P1BDirectV2Step1`. -/
def P1BDirectV2Step1SublemmasHyp : Prop :=
  P1BDirectV2Step1Sub1_Raise2To7 ∧ P1BDirectV2Step1Sub2_Contract7To5

/-- **Step 1 Top-Down Reduction**: `P1BDirectV2Step1SublemmasHyp → P1BDirectV2Step1`. -/
theorem swarm_p1bDirectV2_step1_of_sublemmas
    (h : P1BDirectV2Step1SublemmasHyp) : P1BDirectV2Step1 := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D
  obtain ⟨G7⟩ := h.1 ε P OG D
  exact h.2 ε P OG D G7

end Step1Sublemmas

/-! ## Section 3 — Step 2 Top-Down Sublemma Reduction (6-Level Body + Level-7 Caps) -/

section Step2Sublemmas

section PerProblem2
variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- Step 2 Intermediate Data: 6-level `AllUncappedNonempty` OAI body charts `T6 k` inside `H5.U k`
exporting all four `D.Q.dual` clearance fields. -/
structure P1BDirectSixLevelBodyFamily (D : P1BDirectPreparedData ε P OG)
    (H5 : P1BDirectHeight5GropeFamily D) where
  T6 : ∀ k, P1BDirectRerootedSixLevel D H5.U k
  T6_dual_foreign_clear : ∀ k l, k ≠ l →
    Disjoint (range (D.Q.dual k).framing) (T6 l).baseCarrier
  T6_dual_collar_clear : ∀ k,
    Disjoint (range (D.Q.dual k).framing) (range (T6 k).collar.collarMap)
  T6_dual_outside_patch_clear : ∀ k,
    Disjoint ((D.Q.dual k).framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range (D.Q.patch k)})
      ((T6 k).Φ '' ((T6 k).tower.support ∪ (T6 k).L))
  T6_dual_higher_clear : ∀ k (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
    (T6 k).tower = Tower.attach r₁ h₁ →
    ∀ i : r₁.Outlet, Disjoint (range (D.Q.dual k).framing) ((T6 k).Φ '' (h₁ i).support)

end PerProblem2

/-- Step 2 Sublemma 2A: Realize 6-level `AllUncappedNonempty` OAI body charts with `D.Q.dual`
clearances from `H5` (optionally gated by `Extra1`). -/
def P1BDirectV2Step2Sub1_SixLevelBody (Extra1 : P1BDirectV2Extra1Pred) : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D),
    Extra1 ε P OG D H5 → Nonempty (P1BDirectSixLevelBodyFamily D H5)

/-- Step 2 Sublemma 2B: Given `B6 : P1BDirectSixLevelBodyFamily D H5`, construct body-clear,
obstacle-clear, balanced, `p1bEps1 ε`-controlled Level-7 tower caps `cap7` (push-down + general
position + inner-glue + boundary-twist). -/
def P1BDirectV2Step2Sub2_Level7BalancedCaps (Extra1 : P1BDirectV2Extra1Pred) : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D),
    Extra1 ε P OG D H5 →
    ∀ B6 : P1BDirectSixLevelBodyFamily D H5,
    ∃ cap7 : ∀ k (t : (B6.T6 k).tower.Terminal),
        SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          ((B6.T6 k).tower.terminalBoundary t) (B6.T6 k).Φ ((B6.T6 k).D_o t) ((B6.T6 k).U_mod t),
      (∀ k t l, Disjoint ((cap7 k t).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (B6.T6 l).baseCarrier) ∧
      (∀ k t l, k ≠ l → Disjoint (range (cap7 k t).disc.disc.framing) (B6.T6 l).baseCarrier) ∧
      (∀ k t, Disjoint (range (cap7 k t).disc.disc.framing) OG.obstacleWExt) ∧
      (∀ k t, HasControlDiameter r (p1bEps1 ε) (range (cap7 k t).disc.disc.framing))

/-- Bundled named sublemma hypothesis for Step 2 (witness-chain form with `Extra1`). -/
def P1BDirectV2Step2SublemmasExtraHyp (Extra1 : P1BDirectV2Extra1Pred) : Prop :=
  P1BDirectV2Step2Sub1_SixLevelBody Extra1 ∧ P1BDirectV2Step2Sub2_Level7BalancedCaps Extra1

/-- Bundled named sublemma hypothesis for literal `P1BDirectV2Step2`. -/
def P1BDirectV2Step2SublemmasHyp : Prop :=
  P1BDirectV2Step2SublemmasExtraHyp (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)

/-- **Step 2 Top-Down Reduction (Witness-Chain Form)**. -/
theorem swarm_p1bDirectV2_step2Extra_of_sublemmas
    {Extra1 : P1BDirectV2Extra1Pred}
    (h : P1BDirectV2Step2SublemmasExtraHyp Extra1) :
    P1BDirectV2Step2ExtraHyp Extra1 (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 hE1
  obtain ⟨B6⟩ := h.1 ε P OG D H5 hE1
  obtain ⟨cap7, hOpen, hFor, hObs, hSm⟩ := h.2 ε P OG D H5 hE1 B6
  exact ⟨{
    T6 := B6.T6
    T6_dual_foreign_clear := B6.T6_dual_foreign_clear
    T6_dual_collar_clear := B6.T6_dual_collar_clear
    T6_dual_outside_patch_clear := B6.T6_dual_outside_patch_clear
    T6_dual_higher_clear := B6.T6_dual_higher_clear
    cap7 := cap7
    cap7_open_disj_base := hOpen
    cap7_foreign_base := hFor
    cap7_disj_obs := hObs
    cap7_small := hSm }, trivial⟩

/-- **Step 2 Top-Down Reduction**: `P1BDirectV2Step2SublemmasHyp → P1BDirectV2Step2`. -/
theorem swarm_p1bDirectV2_step2_of_sublemmas
    (h : P1BDirectV2Step2SublemmasHyp) : P1BDirectV2Step2 := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5
  obtain ⟨C1, -⟩ := swarm_p1bDirectV2_step2Extra_of_sublemmas h ε P OG D H5 trivial
  exact ⟨C1⟩

end Step2Sublemmas

/-! ## Section 4 — Step 3 Top-Down Sublemma Reduction (Corrected Route B ≤ 55 Hops) -/

section Step3Sublemmas

section PerProblem3
variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- Step 3 Intermediate Data: updated 6-level bodies `T6' k` and globally pairwise-disjoint
balanced Level-7 outlet disks `F7 k t` produced by Corrected Route B (`≤ 55` hops inside
`p1bEpsInt ε`), before open room/outlet-neighborhood separation `(Ω, V_t)`. -/
structure P1BDirectStep3SeparatedCores (D : P1BDirectPreparedData ε P OG)
    (H5 : P1BDirectHeight5GropeFamily D) where
  T6' : ∀ k, P1BDirectRerootedSixLevel D H5.U k
  F7 : ∀ k (t : (T6' k).tower.Terminal),
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((T6' k).tower.terminalBoundary t) (T6' k).Φ ((T6' k).D_o t) ((T6' k).U_mod t)
  preCarrier_allowed : ∀ k,
    (T6' k).baseCarrier ∪ (⋃ t : (T6' k).tower.Terminal, range (F7 k t).disc.disc.core) ⊆
      D.N₀ k ∪ OG.obstacleWExtᶜ
  preCarrier_small : ∀ k, HasControlDiameter r (p1bEpsInt ε)
    ((T6' k).baseCarrier ∪ ⋃ t : (T6' k).tower.Terminal, range (F7 k t).disc.disc.core)
  preCarrier_lf : LocallyFinite fun k =>
    (T6' k).baseCarrier ∪ ⋃ t : (T6' k).tower.Terminal, range (F7 k t).disc.disc.core
  preCarrier_pw : Pairwise (fun k l =>
    Disjoint
      ((T6' k).baseCarrier ∪ ⋃ t : (T6' k).tower.Terminal, range (F7 k t).disc.disc.core)
      ((T6' l).baseCarrier ∪ ⋃ t : (T6' l).tower.Terminal, range (F7 l t).disc.disc.core))
  F7_int_avoid_base : ∀ k (t : (T6' k).tower.Terminal) (u : Euc2), ‖u‖ < 1 →
    (F7 k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉
      ((T6' k).Φ '' ((T6' k).tower.support ∪ (T6' k).L))
  F7_int_avoid_collar : ∀ k (t : (T6' k).tower.Terminal) (u : Euc2), ‖u‖ < 1 →
    (F7 k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉
      ((T6' k).collar.collarMap '' outerCollarClosedHalf)
  F7_int_avoid_obs : ∀ k (t : (T6' k).tower.Terminal) (u : Euc2), ‖u‖ < 1 →
    (F7 k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ OG.obstacleWExt
  F7_int_pw : ∀ k, Pairwise (fun t s : (T6' k).tower.Terminal =>
    Disjoint
      ((fun u : Euc2 => (F7 k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0))) '' Metric.ball 0 1)
      ((fun u : Euc2 => (F7 k s).disc.disc.extMap (euc2ProdToEuc4 (u, 0))) '' Metric.ball 0 1))

end PerProblem3

/-- Step 3 Sublemma 3A: Corrected Route B (`≤ 55` hops) pre-contraction + Stage-6 model-disk
grafting producing pairwise-disjoint separated cores `P1BDirectStep3SeparatedCores D H5`. -/
def P1BDirectV2Step3Sub1_PrecontractAndSeparate
    (Extra1 : P1BDirectV2Extra1Pred) (Extra2 : P1BDirectV2Extra2Pred) : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5),
    Extra1 ε P OG D H5 → Extra2 ε P OG D H5 C1 →
    Nonempty (P1BDirectStep3SeparatedCores D H5)

/-- Step 3 Sublemma 3B: Open room `Ω k` & pairwise-disjoint outlet-neighborhood `V_t k t`
packaging upgrading `P1BDirectStep3SeparatedCores D H5` to `P1BDirectSeparatedSevenLevelPreData D H5`. -/
def P1BDirectV2Step3Sub2_RoomAndOutletPackaging : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D),
    P1BDirectStep3SeparatedCores D H5 →
    Nonempty (P1BDirectSeparatedSevenLevelPreData D H5)

/-- Bundled named sublemma hypothesis for Step 3 (witness-chain form with `Extra1, Extra2`). -/
def P1BDirectV2Step3SublemmasExtraHyp
    (Extra1 : P1BDirectV2Extra1Pred) (Extra2 : P1BDirectV2Extra2Pred) : Prop :=
  P1BDirectV2Step3Sub1_PrecontractAndSeparate Extra1 Extra2 ∧
  P1BDirectV2Step3Sub2_RoomAndOutletPackaging

/-- Bundled named sublemma hypothesis for literal `P1BDirectV2Step3`. -/
def P1BDirectV2Step3SublemmasHyp : Prop :=
  P1BDirectV2Step3SublemmasExtraHyp
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)

/-- **Step 3 Top-Down Reduction (Witness-Chain Form)**. -/
theorem swarm_p1bDirectV2_step3Extra_of_sublemmas
    {Extra1 : P1BDirectV2Extra1Pred} {Extra2 : P1BDirectV2Extra2Pred}
    (h : P1BDirectV2Step3SublemmasExtraHyp Extra1 Extra2) :
    P1BDirectV2Step3ExtraHyp Extra1 Extra2 := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hE1 hE2
  obtain ⟨SC⟩ := h.1 ε P OG D H5 C1 hE1 hE2
  exact h.2 ε P OG D H5 SC

/-- **Step 3 Top-Down Reduction**: `P1BDirectV2Step3SublemmasHyp → P1BDirectV2Step3`. -/
theorem swarm_p1bDirectV2_step3_of_sublemmas
    (h : P1BDirectV2Step3SublemmasHyp) : P1BDirectV2Step3 := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1
  exact swarm_p1bDirectV2_step3Extra_of_sublemmas h ε P OG D H5 C1 trivial trivial

end Step3Sublemmas

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarm_p1bDirectV2_hP1B_v3_of_witnessChain
#print axioms Poincare4DModern.Core.swarm_p1bDirectV2_step1_of_sublemmas
#print axioms Poincare4DModern.Core.swarm_p1bDirectV2_step2_of_sublemmas
#print axioms Poincare4DModern.Core.swarm_p1bDirectV2_step3_of_sublemmas
