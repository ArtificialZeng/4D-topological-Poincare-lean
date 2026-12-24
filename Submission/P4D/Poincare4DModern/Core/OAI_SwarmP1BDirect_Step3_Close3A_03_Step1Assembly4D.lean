import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_02_Prop181Interface4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_01_Lemma182Height24D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_03B_CollarGlueAndHeight4To24D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_04A_ImmersedSurfaceClear4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_04A_Prop181Step0_CleanRooms4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Pi1NullFill4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — BKKPR Proposition 18.1 Step 1 Assembly Theorem
(`OAI_SwarmP1BDirect_Step3_Close3A_03_Step1Assembly4D`)

Assembly-theorem-first closure of literal **`P1BStep3Prop181_Step1_Half1Height2AndR6Minus`**
(`Step3_Sub1DClose_02_Prop181Interface4D`) from **`k = 3`** explicit, non-overlapping geometric
pieces (`P₁, P₂, P₃`):

- **Proved unconditionally inside this file**:
  1. **All 4 `T6₁_dual_*` clearances + `collar_L_shrunk₁`** (from `C1.T6_dual_*`, `hCol`, and
     `P0.U_clean_disj_Qdual` / `P0.U_clean_disj_r1_L_col` via localized Stage-6 replacement).
  2. **All of `F_cont` at `(1, 4)`** (`F_cont`, `F_cont_bdy`, `F_cont_obs`, `F_cont_disj_r1`,
     `F_cont_foreign_base`, `F_cont_mixed`) directly from `P0.U_clean_iness` via compiled
     `routeB_inessentialIn_disjoint_open_iUnion` (`RouteB_04A`) +
     `p1bStep3_exists_continuousFill_of_inessential` (`Step3_Pi1NullFill4D`).
  3. **Full room-by-room height `4 → 2` balanced contraction (`G4_pos → G7_pos`)** via compiled
     `p1bStep3_height2_family_balanced_contract` (`Close3A_01`), assembling all
     `P1BStep3OutletHeight2Grope` packets (including `collar`, `leaf_pw`, `leaf_open_body`,
     `leaf_transverse`, `leaf_fin`, `leaf_no_triple`, `leaf_balanced = 0`, `obs_clear`) and all
     global clearances (`G7_pos_pw_same`, `G7_pos_pw_cross`, `G7_pos_open_own`,
     `G7_pos_foreign_base`, `G7_pos_mixed` at `(3, 10)`).
  4. **Full `S_clean` (`P1BStep3Stage2DualSphere` at `(7, 24)`) assembly** combining `P0.S_raw`'s
     preserved `(F_patch, z_patch, M0, V_seam)` with `P₃`'s `G7_pos`-cleared `Δ0_clean`.

- **Explicit named pieces (`k = 3`)**:
  - `P₁ : P1BStep3Step1Piece1_MinusR6AndFPlus` — inside `U_clean`, replaces `(-)`-side Stage-6
    (via compiled `UniEng_P181_04A1B2` + `04A1C` + `l4BodyPush`) and produces pairwise-disjoint
    height-4 `F_+^1_pos` rooms `U_A1` (`UniEng_P181_02B`) and single balanced Stage-3 dual spheres
    `S_r3` in `U_A2` (`Close3A_01`).
  - `P₂ : P1BStep3Step1Piece2_PlusCapsToHeight4` — tubes unembedded `S0.cap7_gp⁺` into height-4
    `F_+^1_pos` + glues exact OAI outer collars (`UniEng_P181_03B.p1bStep3_uniEng_grope_attach_outerCapCollar`),
    producing globally pairwise body-disjoint height-4 gropes `G4_pos` at `(3, 10)` whose
    Stage-(3,4) height-2 sub-gropes lie inside isolated finitely-populated open rooms.
  - `P₃ : P1BStep3Step1Piece3_ClearStage2DualsOffG7Pos` — pushes `(P0.S_raw k i₁).Δ0` off all
    `(G7_pos l s).grope.carrier` down to Stage-3 and tubes into `S_r3`
    (`Sub1BCClose_04A.p1bStep3_clear_surface_hits_immersed_dual`) within `(7, 24)`.

Exports: **`step3_prop181_step1_of_pieces`**. Zero `sorry`, zero warnings, strictly standard axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section Step1Assembly

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-! ## Section 1 — Three Explicit Geometric Pieces (`P₁`, `P₂`, `P₃`) -/

/-- **Piece 1 Data (`P1BStep3Step1Piece1Data`)**:
Localized `(-)`-side Stage-6 replacement `T6₁` strictly inside `P0.U_clean` (fixing `W, Φ, L, collar`,
`r₁`, `r₂`, and all `(+)`-side stages) together with pairwise-disjoint open rooms `U_A1`, `U_A2` inside
`P0.U_clean \ T6₁.baseCarrier` housing the height-4 exterior `(+)`-duals and single balanced Stage-3
dual spheres `S_r3`. -/
structure P1BStep3Step1Piece1Data
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (S0 : P1BStep3Stage0Data C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0) where
  T6₁ : ∀ k, P1BDirectRerootedSixLevel D H5.U k
  dec₁ : ∀ k, SixLevelTowerDecomp (T6₁ k).tower
  hW_eq : ∀ k, (T6₁ k).W = (C1.T6 k).W
  hΦ_eq : ∀ k, (T6₁ k).Φ = (C1.T6 k).Φ
  hL_eq : ∀ k, (T6₁ k).L = (C1.T6 k).L
  hCol_eq : ∀ k, (T6₁ k).collar.collarMap = (C1.T6 k).collar.collarMap
  hr1_eq : ∀ k, (dec₁ k).r₁ = (S0.dec k).r₁
  hr2_eq : ∀ k (i₁ : (dec₁ k).r₁.Outlet),
    (dec₁ k).r₂ i₁ = (S0.dec k).r₂ (hr1_eq k ▸ i₁)
  h1_sub : ∀ k (i₁ : (dec₁ k).r₁.Outlet),
    (T6₁ k).Φ '' ((dec₁ k).h₁ i₁).support ⊆
      (C1.T6 k).Φ '' ((S0.dec k).h₁ (hr1_eq k ▸ i₁)).support ∪ P0.U_clean k (hr1_eq k ▸ i₁)
  hbase_sub : ∀ k, (T6₁ k).baseCarrier ⊆ (C1.T6 k).baseCarrier ∪ ⋃ i₁, P0.U_clean k i₁
  hminus_term_sub : ∀ k (t : {t : (T6₁ k).tower.Terminal // (dec₁ k).isPlusTerminal t = false}),
    (T6₁ k).Φ '' ((T6₁ k).tower.terminalBoundary t.1).support ⊆ ⋃ i₁, P0.U_clean k i₁
  -- Clean interior dual rooms `U_A1` (for height-4 `F_+^1_pos`) & `U_A2` (for Stage-3 duals `S_r3`):
  U_A1 : ∀ k (i₁ : (dec₁ k).r₁.Outlet),
    {i₂ : ((dec₁ k).r₂ i₁).Outlet // (dec₁ k).isPlus2 i₂ = true} → Set M
  U_A2 : ∀ k (i₁ : (dec₁ k).r₁.Outlet),
    {i₂ : ((dec₁ k).r₂ i₁).Outlet // (dec₁ k).isPlus2 i₂ = true} → Set M
  hUA1_open : ∀ k i₁ i₂, IsOpen (U_A1 k i₁ i₂)
  hUA2_open : ∀ k i₁ i₂, IsOpen (U_A2 k i₁ i₂)
  hUA1_sub : ∀ k i₁ i₂, U_A1 k i₁ i₂ ⊆ P0.U_clean k (hr1_eq k ▸ i₁) \ (T6₁ k).baseCarrier
  hUA2_sub : ∀ k i₁ i₂, U_A2 k i₁ i₂ ⊆ P0.U_clean k (hr1_eq k ▸ i₁) \ (T6₁ k).baseCarrier
  hUA1_disj_UA2 : ∀ k i₁ i₂ k' i₁' i₂', Disjoint (U_A1 k i₁ i₂) (U_A2 k' i₁' i₂')
  -- Height-4 exterior `(+)`-dual grobings inside `U_A1` & single balanced Stage-3 duals inside `U_A2`:
  b_pos4 : ∀ k (i₁ : (dec₁ k).r₁.Outlet),
    {i₂ : ((dec₁ k).r₂ i₁).Outlet // (dec₁ k).isPlus2 i₂ = true} → FramedDiskBoundary M OG.obstacleWExt
  F_pos4 : ∀ k i₁ i₂, SmoothModelGrope4D (b_pos4 k i₁ i₂) 4
  D_pos4 : ∀ k i₁ i₂, SmoothCap4D (b_pos4 k i₁ i₂)
  hFpos4_sub : ∀ k i₁ i₂, (F_pos4 k i₁ i₂).carrier ⊆ U_A1 k i₁ i₂
  hDpos4_sub : ∀ k i₁ i₂, range (D_pos4 k i₁ i₂).disc.framing ⊆ U_A1 k i₁ i₂ ∪ (T6₁ k).Φ '' (T6₁ k).W
  S_r3 : ∀ k (i₁ : (dec₁ k).r₁.Outlet) (i₂ : {i₂ : ((dec₁ k).r₂ i₁).Outlet // (dec₁ k).isPlus2 i₂ = true}),
    P1BStep3SingleImmersedDualSphere P.orient OG.obstacleWExt
      ((dec₁ k).r₃ i₁ i₂.1).surface (T6₁ k).Φ
      (U_A2 k i₁ i₂ ∪ (T6₁ k).Φ '' (T6₁ k).W)
      ((T6₁ k).baseCarrier \ (T6₁ k).Φ '' ((dec₁ k).r₃ i₁ i₂.1).surface.image)

/-- **Index of a Stage-(3,4) height-2 sub-grope inside a height-4 `SmoothModelGrope4D b 4`**. -/
abbrev Step1Height4Sub2Idx {K' : Set M} {b : FramedDiskBoundary M K'}
    (G4 : SmoothModelGrope4D b 4) : Type :=
  Σ (x : Fin G4.stage.toThickened.genus ⊕ Fin G4.stage.toThickened.genus),
    let G1 : SmoothModelGrope4D (Sum.elim G4.stage.toThickened.basisA G4.stage.toThickened.basisB x) 3 :=
      match x with | Sum.inl j => G4.childA j | Sum.inr j => G4.childB j
    Fin G1.stage.toThickened.genus ⊕ Fin G1.stage.toThickened.genus

/-- Attaching boundary of a Stage-(3,4) height-2 sub-grope of `G4 : SmoothModelGrope4D b 4`. -/
def step1Height4Sub2Bdy {K' : Set M} {b : FramedDiskBoundary M K'}
    (G4 : SmoothModelGrope4D b 4) (q : Step1Height4Sub2Idx G4) : FramedDiskBoundary M K' :=
  match q with
  | ⟨Sum.inl j, Sum.inl l⟩ => (G4.childA j).stage.toThickened.basisA l
  | ⟨Sum.inl j, Sum.inr l⟩ => (G4.childA j).stage.toThickened.basisB l
  | ⟨Sum.inr j, Sum.inl l⟩ => (G4.childB j).stage.toThickened.basisA l
  | ⟨Sum.inr j, Sum.inr l⟩ => (G4.childB j).stage.toThickened.basisB l

/-- Stage-(3,4) height-2 sub-grope of `G4 : SmoothModelGrope4D b 4` at index `q`. -/
def step1Height4Sub2Grope {K' : Set M} {b : FramedDiskBoundary M K'}
    (G4 : SmoothModelGrope4D b 4) (q : Step1Height4Sub2Idx G4) :
    SmoothModelGrope4D (step1Height4Sub2Bdy G4 q) 2 :=
  match q with
  | ⟨Sum.inl j, Sum.inl l⟩ => (G4.childA j).childA l
  | ⟨Sum.inl j, Sum.inr l⟩ => (G4.childA j).childB l
  | ⟨Sum.inr j, Sum.inl l⟩ => (G4.childB j).childA l
  | ⟨Sum.inr j, Sum.inr l⟩ => (G4.childB j).childB l

/-- **Piece 2 Data (`P1BStep3Step1Piece2Data`)**:
Globally pairwise body-disjoint height-4 `(+)`-side gropes `G4_pos k t` at `(3, 10)` with exact OAI
outlet collar germs, whose Stage-(3,4) height-2 sub-gropes are partitioned into globally
pairwise-disjoint isolated open rooms `R_room` (finitely populated per room, each avoiding
`OG.obstacleWExt`, all `(T6₁ m).baseCarrier`, all `S_raw.mvfClosedCarrier`, and all Stage-(1,2)
bodies), ready for immediate room-by-room balanced contraction via compiled
`Close3A_01.p1bStep3_height2_family_balanced_contract`! -/
structure P1BStep3Step1Piece2Data
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (S0 : P1BStep3Stage0Data C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0)
    (P1 : P1BStep3Step1Piece1Data C1 S0 P0) where
  b_pos : ∀ k (_ : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}),
    FramedDiskBoundary M OG.obstacleWExt
  G4_pos : ∀ k (t : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}),
    SmoothModelGrope4D (b_pos k t) 4
  hCol : ∀ k t,
    ((P1.T6₁ k).Φ ∘ ((P1.T6₁ k).tower.terminalBoundary t.1).chart) =ᶠ[𝓝ˢ attachingCircle]
      ((G4_pos k t).stage.baseMap ∘ complexTwoToEuc4CLE_A8)
  hBody_pw : Pairwise fun a₁ a₂ : Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true} =>
    Disjoint (G4_pos a₁.1 a₁.2).bodyCarrier (G4_pos a₂.1 a₂.2).bodyCarrier
  hOpenCaps_disj_body : ∀ a₁ a₂ : Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true},
    Disjoint (G4_pos a₁.1 a₁.2).openCapsCarrier (G4_pos a₂.1 a₂.2).bodyCarrier
  hBody_open_own : ∀ k t,
    Disjoint ((G4_pos k t).bodyCarrier \ range (b_pos k t).map) (P1.T6₁ k).baseCarrier
  hBody_foreign_base : ∀ k t l, k ≠ l →
    Disjoint (G4_pos k t).bodyCarrier (P1.T6₁ l).baseCarrier
  hBody_disj_SrawMVF : ∀ k t l j₁,
    Disjoint (G4_pos k t).bodyCarrier (P0.S_raw l j₁).mvfClosedCarrier
  hBody_mixed : ∀ k t, ∀ x ∈ (G4_pos k t).bodyCarrier,
    P1BStep3MixedChain r ε 3 10 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)
  -- Globally pairwise-disjoint isolated open rooms housing all Stage-(3,4) height-2 sub-gropes:
  RoomIdx : Type
  R_room : RoomIdx → Set M
  hR_open : ∀ ρ, IsOpen (R_room ρ)
  hR_obs : ∀ ρ, Disjoint (R_room ρ) OG.obstacleWExt
  hR_pw : Pairwise fun ρ₁ ρ₂ => Disjoint (R_room ρ₁) (R_room ρ₂)
  hR_disj_base : ∀ ρ l, Disjoint (R_room ρ) (P1.T6₁ l).baseCarrier
  hR_disj_SrawMVF : ∀ ρ l j₁, Disjoint (R_room ρ) (P0.S_raw l j₁).mvfClosedCarrier
  hR_disj_stage12 : ∀ ρ k t,
    Disjoint (R_room ρ)
      ((G4_pos k t).stage.toThickened.thickening ∪
        (⋃ j, ((G4_pos k t).childA j).stage.toThickened.thickening) ∪
        (⋃ j, ((G4_pos k t).childB j).stage.toThickened.thickening))
  roomOf : ∀ (a : Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}),
    Step1Height4Sub2Idx (G4_pos a.1 a.2) → RoomIdx
  hSub2_in_room : ∀ a q,
    (step1Height4Sub2Grope (G4_pos a.1 a.2) q).carrier \
      range (step1Height4Sub2Bdy (G4_pos a.1 a.2) q).map ⊆ R_room (roomOf a q)
  hRoom_fin : ∀ ρ : RoomIdx,
    {p : Σ a : Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true},
      Step1Height4Sub2Idx (G4_pos a.1 a.2) | roomOf p.1 p.2 = ρ}.Finite
  hRoom_mixed : ∀ a q, ∀ x ∈ R_room (roomOf a q),
    P1BStep3MixedChain r ε 3 10 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)

/-- **Piece 3 Data (`P1BStep3Step1Piece3Data`)**:
Balanced `G7_pos`-cleared replacement caps `Δ0_clean k i₁` for `(P0.S_raw k i₁).Δ0` at `(7, 24)`. -/
structure P1BStep3Step1Piece3Data
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (S0 : P1BStep3Stage0Data C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0)
    (P1 : P1BStep3Step1Piece1Data C1 S0 P0)
    (G7_pos : ∀ k (t : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}),
      P1BStep3OutletHeight2Grope P.orient OG.obstacleWExt
        ((P1.T6₁ k).tower.terminalBoundary t.1) (P1.T6₁ k).Φ) where
  Δ0_clean : ∀ k (i₁ : (S0.dec k).r₁.Outlet), SmoothCap4D (P0.S_raw k i₁).b_m
  hΔ_open_disj_M : ∀ k i₁,
    Disjoint ((Δ0_clean k i₁).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      ((P0.S_raw k i₁).M0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
  hΔ_sign : ∀ k i₁ (x y : ClosedD2), x ≠ y → (Δ0_clean k i₁).disc.core x = (Δ0_clean k i₁).disc.core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D (Δ0_clean k i₁).disc)
      (discCoreMap4D (Δ0_clean k i₁).disc) x.1 y.1 ≠ 0
  hΔ_fin : ∀ k i₁,
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Δ0_clean k i₁).disc.core p.1 = (Δ0_clean k i₁).disc.core p.2}.Finite
  hΔ_nt : ∀ k i₁ (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
    (Δ0_clean k i₁).disc.core x = (Δ0_clean k i₁).disc.core y →
    (Δ0_clean k i₁).disc.core x ≠ (Δ0_clean k i₁).disc.core z
  hΔ_bal : ∀ k i₁, discSelfInterSignSum P.orient (Δ0_clean k i₁).disc = 0
  hΔ_obs : ∀ k i₁, Disjoint (range (Δ0_clean k i₁).disc.framing) OG.obstacleWExt
  hΔ_disj_all_base : ∀ k i₁ l, Disjoint (range (Δ0_clean k i₁).disc.framing) (P1.T6₁ l).baseCarrier
  hΔ_disj_G7 : ∀ k i₁ l s, Disjoint (range (Δ0_clean k i₁).disc.framing) (G7_pos l s).grope.carrier
  hΔ_mixed : ∀ k i₁, ∀ x ∈ range (Δ0_clean k i₁).disc.framing,
    P1BStep3MixedChain r ε 7 24 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)

/-- **Named Piece 1 (`P₁`)**: `(-)`-side Stage-6 replacement + height-4 `F_+^1_pos` & balanced `S_r3` inside `U_clean`. -/
def P1BStep3Step1Piece1_MinusR6AndFPlus : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (_hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0),
    Nonempty (P1BStep3Step1Piece1Data C1 S0 P0)

/-- **Named Piece 2 (`P₂`)**: Tubing unembedded `S0.cap7_gp⁺` into height-4 `F_+^1_pos` + outer-collar gluing. -/
def P1BStep3Step1Piece2_PlusCapsToHeight4 : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (_hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0)
    (P1 : P1BStep3Step1Piece1Data C1 S0 P0),
    Nonempty (P1BStep3Step1Piece2Data C1 S0 P0 P1)

/-- **Named Piece 3 (`P₃`)**: Clearing `(P0.S_raw k i₁).Δ0` off all `G7_pos` at `(7, 24)` via `S_r3`. -/
def P1BStep3Step1Piece3_ClearStage2DualsOffG7Pos : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (_hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0)
    (P1 : P1BStep3Step1Piece1Data C1 S0 P0)
    (G7_pos : ∀ k (t : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}),
      P1BStep3OutletHeight2Grope P.orient OG.obstacleWExt
        ((P1.T6₁ k).tower.terminalBoundary t.1) (P1.T6₁ k).Φ),
    (∀ k, Pairwise fun t₁ t₂ => Disjoint (G7_pos k t₁).grope.carrier (G7_pos k t₂).grope.carrier) →
    (∀ k l, k ≠ l → ∀ t₁ t₂, Disjoint (G7_pos k t₁).grope.carrier (G7_pos l t₂).grope.carrier) →
    (∀ k t, Disjoint ((G7_pos k t).grope.carrier \ range (G7_pos k t).b.map) (P1.T6₁ k).baseCarrier) →
    (∀ k t l, k ≠ l → Disjoint (G7_pos k t).grope.carrier (P1.T6₁ l).baseCarrier) →
    (∀ k t, ∀ x ∈ (G7_pos k t).grope.carrier,
      P1BStep3MixedChain r ε 3 10 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) →
    Nonempty (P1BStep3Step1Piece3Data C1 S0 P0 P1 G7_pos)

/-! ## Section 2 — Unconditional Builders (`T6₁` Clearances, `F_cont`, Room-wise `4 → 2` `G7_pos`, `S_clean`) -/

private lemma step1_tower_attach_inj {r₁ r₁' : TowerStage .uncapped}
    {h₁ : r₁.Outlet → Tower} {h₁' : r₁'.Outlet → Tower}
    (hEq : Tower.attach r₁ h₁ = Tower.attach r₁' h₁') :
    ∃ hR : r₁ = r₁', ∀ i : r₁.Outlet, h₁ i = h₁' (hR ▸ i) := by
  injection hEq with _ hR hH
  refine ⟨hR, fun i => ?_⟩
  subst hR
  exact congrFun (eq_of_heq hH) i

/-- Unconditional Stage-1..2 body of `G4 : SmoothModelGrope4D b 4`. -/
private def step1Stage12Body {K' : Set M} {b : FramedDiskBoundary M K'}
    (G4 : SmoothModelGrope4D b 4) : Set M :=
  G4.stage.toThickened.thickening ∪
    (⋃ j, (G4.childA j).stage.toThickened.thickening) ∪
    (⋃ j, (G4.childB j).stage.toThickened.thickening)

omit [SecondCountableTopology M] in
private lemma step1Stage12Body_sub_body {K' : Set M} {b : FramedDiskBoundary M K'}
    (G4 : SmoothModelGrope4D b 4) :
    step1Stage12Body G4 ⊆ G4.bodyCarrier :=
  union_subset (union_subset (subset_union_left.trans subset_union_left)
    (iUnion_subset fun j => ((subset_union_left.trans subset_union_left).trans
      ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G4.childA l)) j).trans
        (subset_union_right.trans subset_union_left)))))
    (iUnion_subset fun j => ((subset_union_left.trans subset_union_left).trans
      ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G4.childB l)) j).trans subset_union_right)))

omit [SecondCountableTopology M] in
private lemma step1Sub2_body_sub_G4 {K' : Set M} {b : FramedDiskBoundary M K'}
    (G4 : SmoothModelGrope4D b 4) (q : Step1Height4Sub2Idx G4) :
    (step1Height4Sub2Grope G4 q).bodyCarrier ⊆ G4.bodyCarrier := by
  rcases q with ⟨j | j, l | l⟩
  · exact ((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G4.childA j).childA r)) l).trans
      (subset_union_right.trans subset_union_left)).trans
      ((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier (G4.childA r)) j).trans
        (subset_union_right.trans subset_union_left))
  · exact ((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G4.childA j).childB r)) l).trans
      subset_union_right).trans
      ((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier (G4.childA r)) j).trans
        (subset_union_right.trans subset_union_left))
  · exact ((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G4.childB j).childA r)) l).trans
      (subset_union_right.trans subset_union_left)).trans
      ((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier (G4.childB r)) j).trans subset_union_right)
  · exact ((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G4.childB j).childB r)) l).trans
      subset_union_right).trans
      ((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier (G4.childB r)) j).trans subset_union_right)

omit [SecondCountableTopology M] in
private lemma step1Sub2_openCaps_sub_G4 {K' : Set M} {b : FramedDiskBoundary M K'}
    (G4 : SmoothModelGrope4D b 4) (q : Step1Height4Sub2Idx G4) :
    (step1Height4Sub2Grope G4 q).openCapsCarrier ⊆ G4.openCapsCarrier := by
  rcases q with ⟨j | j, l | l⟩
  · exact ((subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier ((G4.childA j).childA r)) l).trans
      subset_union_left).trans
      ((subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier (G4.childA r)) j).trans subset_union_left)
  · exact ((subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier ((G4.childA j).childB r)) l).trans
      subset_union_right).trans
      ((subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier (G4.childA r)) j).trans subset_union_left)
  · exact ((subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier ((G4.childB j).childA r)) l).trans
      subset_union_left).trans
      ((subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier (G4.childB r)) j).trans subset_union_right)
  · exact ((subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier ((G4.childB j).childB r)) l).trans
      subset_union_right).trans
      ((subset_iUnion (fun r => SmoothModelGrope4D.openCapsCarrier (G4.childB r)) j).trans subset_union_right)

omit [SecondCountableTopology M] in
private lemma step1Sub2_bdy_sub_stage12 {K' : Set M} {b : FramedDiskBoundary M K'}
    (G4 : SmoothModelGrope4D b 4) (q : Step1Height4Sub2Idx G4) :
    range (step1Height4Sub2Bdy G4 q).map ⊆ step1Stage12Body G4 := by
  rcases q with ⟨j | j, l | l⟩
  · exact ((G4.childA j).stage.toThickened.basisA_subset l).trans
      ((subset_iUnion (fun r => (G4.childA r).stage.toThickened.thickening) j).trans
        (subset_union_right.trans subset_union_left))
  · exact ((G4.childA j).stage.toThickened.basisB_subset l).trans
      ((subset_iUnion (fun r => (G4.childA r).stage.toThickened.thickening) j).trans
        (subset_union_right.trans subset_union_left))
  · exact ((G4.childB j).stage.toThickened.basisA_subset l).trans
      ((subset_iUnion (fun r => (G4.childB r).stage.toThickened.thickening) j).trans subset_union_right)
  · exact ((G4.childB j).stage.toThickened.basisB_subset l).trans
      ((subset_iUnion (fun r => (G4.childB r).stage.toThickened.thickening) j).trans subset_union_right)

omit [SecondCountableTopology M] in
private lemma step1Sub2_body_pw_same {K' : Set M} {b : FramedDiskBoundary M K'}
    (G4 : SmoothModelGrope4D b 4) :
    Pairwise fun q₁ q₂ : Step1Height4Sub2Idx G4 =>
      Disjoint (step1Height4Sub2Grope G4 q₁).bodyCarrier (step1Height4Sub2Grope G4 q₂).bodyCarrier := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hne
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ y₂ := fun h => hne (by subst h; rfl)
    cases x₁ with
    | inl j =>
      cases y₁ <;> cases y₂ <;> exact (G4.childA j).child_body_pw hy
    | inr j =>
      cases y₁ <;> cases y₂ <;> exact (G4.childB j).child_body_pw hy
  · have h1 : (step1Height4Sub2Grope G4 ⟨x₁, y₁⟩).bodyCarrier ⊆
        Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (G4.childA j))
          (fun j => SmoothModelGrope4D.bodyCarrier (G4.childB j)) x₁ := by
      rcases x₁ with j | j <;> rcases y₁ with l | l
      · exact (subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G4.childA j).childA r)) l).trans
          (subset_union_right.trans subset_union_left)
      · exact (subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G4.childA j).childB r)) l).trans subset_union_right
      · exact (subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G4.childB j).childA r)) l).trans
          (subset_union_right.trans subset_union_left)
      · exact (subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G4.childB j).childB r)) l).trans subset_union_right
    have h2 : (step1Height4Sub2Grope G4 ⟨x₂, y₂⟩).bodyCarrier ⊆
        Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (G4.childA j))
          (fun j => SmoothModelGrope4D.bodyCarrier (G4.childB j)) x₂ := by
      rcases x₂ with j | j <;> rcases y₂ with l | l
      · exact (subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G4.childA j).childA r)) l).trans
          (subset_union_right.trans subset_union_left)
      · exact (subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G4.childA j).childB r)) l).trans subset_union_right
      · exact (subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G4.childB j).childA r)) l).trans
          (subset_union_right.trans subset_union_left)
      · exact (subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G4.childB j).childB r)) l).trans subset_union_right
    exact (G4.child_body_pw hx).mono h1 h2

/-- Stage-2 height-1 child built by grafting caps `Δ` onto a Stage-2 surface of `G4`. -/
private def step1GraftChild1 {K' : Set M} {b : FramedDiskBoundary M K'}
    (G4 : SmoothModelGrope4D b 4)
    (Δ : ∀ q : Step1Height4Sub2Idx G4, SmoothCap4D (step1Height4Sub2Bdy G4 q))
    (hΔ_open : ∀ q, Disjoint ((Δ q).disc.framing '' {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2})
      (step1Stage12Body G4))
    (x : Fin G4.stage.toThickened.genus ⊕ Fin G4.stage.toThickened.genus) :
    SmoothModelGrope4D (Sum.elim G4.stage.toThickened.basisA G4.stage.toThickened.basisB x) 1 :=
  match x with
  | Sum.inl j =>
    { stage := (G4.childA j).stage
      childA := fun l => Δ ⟨Sum.inl j, Sum.inl l⟩
      childB := fun l => Δ ⟨Sum.inl j, Sum.inr l⟩
      childA_inter_stage := fun l => inter_eq_left.mpr ((G4.childA j).stage.toThickened.basisA_subset l)
      childB_inter_stage := fun l => inter_eq_left.mpr ((G4.childA j).stage.toThickened.basisB_subset l)
      child_body_pw := (G4.childA j).stage.toThickened.basis_pairwiseDisjoint
      child_openCaps_disj_body := fun y => by
        have hsub : (G4.childA j).stage.toThickened.thickening ⊆ step1Stage12Body G4 :=
          (subset_iUnion (fun r => (G4.childA r).stage.toThickened.thickening) j).trans
            (subset_union_right.trans subset_union_left)
        have hUnionSub :
            ((G4.childA j).stage.toThickened.thickening ∪
              (⋃ l, (smoothModelGropeLevel K' 0).bodyCarrier (Δ ⟨Sum.inl j, Sum.inl l⟩)) ∪
              (⋃ l, (smoothModelGropeLevel K' 0).bodyCarrier (Δ ⟨Sum.inl j, Sum.inr l⟩))) ⊆
              step1Stage12Body G4 :=
          (union_subset (union_subset Subset.rfl
            (iUnion_subset fun l => (G4.childA j).stage.toThickened.basisA_subset l))
            (iUnion_subset fun l => (G4.childA j).stage.toThickened.basisB_subset l)).trans hsub
        cases y with
        | inl l => exact (hΔ_open ⟨Sum.inl j, Sum.inl l⟩).mono_right hUnionSub
        | inr l => exact (hΔ_open ⟨Sum.inl j, Sum.inr l⟩).mono_right hUnionSub }
  | Sum.inr j =>
    { stage := (G4.childB j).stage
      childA := fun l => Δ ⟨Sum.inr j, Sum.inl l⟩
      childB := fun l => Δ ⟨Sum.inr j, Sum.inr l⟩
      childA_inter_stage := fun l => inter_eq_left.mpr ((G4.childB j).stage.toThickened.basisA_subset l)
      childB_inter_stage := fun l => inter_eq_left.mpr ((G4.childB j).stage.toThickened.basisB_subset l)
      child_body_pw := (G4.childB j).stage.toThickened.basis_pairwiseDisjoint
      child_openCaps_disj_body := fun y => by
        have hsub : (G4.childB j).stage.toThickened.thickening ⊆ step1Stage12Body G4 :=
          (subset_iUnion (fun r => (G4.childB r).stage.toThickened.thickening) j).trans subset_union_right
        have hUnionSub :
            ((G4.childB j).stage.toThickened.thickening ∪
              (⋃ l, (smoothModelGropeLevel K' 0).bodyCarrier (Δ ⟨Sum.inr j, Sum.inl l⟩)) ∪
              (⋃ l, (smoothModelGropeLevel K' 0).bodyCarrier (Δ ⟨Sum.inr j, Sum.inr l⟩))) ⊆
              step1Stage12Body G4 :=
          (union_subset (union_subset Subset.rfl
            (iUnion_subset fun l => (G4.childB j).stage.toThickened.basisA_subset l))
            (iUnion_subset fun l => (G4.childB j).stage.toThickened.basisB_subset l)).trans hsub
        cases y with
        | inl l => exact (hΔ_open ⟨Sum.inr j, Sum.inl l⟩).mono_right hUnionSub
        | inr l => exact (hΔ_open ⟨Sum.inr j, Sum.inr l⟩).mono_right hUnionSub }

omit [SecondCountableTopology M] in
private lemma step1GraftChild1_body_inl {K' : Set M} {b : FramedDiskBoundary M K'}
    (G4 : SmoothModelGrope4D b 4)
    (Δ : ∀ q : Step1Height4Sub2Idx G4, SmoothCap4D (step1Height4Sub2Bdy G4 q))
    (hΔ_open : ∀ q, Disjoint ((Δ q).disc.framing '' {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2})
      (step1Stage12Body G4))
    (j : Fin G4.stage.toThickened.genus) :
    (smoothModelGropeLevel K' 1).bodyCarrier (step1GraftChild1 G4 Δ hΔ_open (Sum.inl j)) =
      (G4.childA j).stage.toThickened.thickening :=
  step1_height1_bodyCarrier_eq_thickening _

omit [SecondCountableTopology M] in
private lemma step1GraftChild1_body_inr {K' : Set M} {b : FramedDiskBoundary M K'}
    (G4 : SmoothModelGrope4D b 4)
    (Δ : ∀ q : Step1Height4Sub2Idx G4, SmoothCap4D (step1Height4Sub2Bdy G4 q))
    (hΔ_open : ∀ q, Disjoint ((Δ q).disc.framing '' {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2})
      (step1Stage12Body G4))
    (j : Fin G4.stage.toThickened.genus) :
    (smoothModelGropeLevel K' 1).bodyCarrier (step1GraftChild1 G4 Δ hΔ_open (Sum.inr j)) =
      (G4.childB j).stage.toThickened.thickening :=
  step1_height1_bodyCarrier_eq_thickening _

/-- Graft contracted Stage-(3,4) caps `Δ` onto the Stage-(1,2) bodies of `G4 : SmoothModelGrope4D b 4`. -/
private def step1GraftHeight4Caps {K' : Set M} {b : FramedDiskBoundary M K'}
    (G4 : SmoothModelGrope4D b 4)
    (Δ : ∀ q : Step1Height4Sub2Idx G4, SmoothCap4D (step1Height4Sub2Bdy G4 q))
    (hΔ_open : ∀ q, Disjoint ((Δ q).disc.framing '' {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2})
      (step1Stage12Body G4)) :
    SmoothModelGrope4D b 2 :=
  have hBodyEq :
      (G4.stage.toThickened.thickening ∪
        (⋃ j, (smoothModelGropeLevel K' 1).bodyCarrier (step1GraftChild1 G4 Δ hΔ_open (Sum.inl j))) ∪
        (⋃ j, (smoothModelGropeLevel K' 1).bodyCarrier (step1GraftChild1 G4 Δ hΔ_open (Sum.inr j)))) =
        step1Stage12Body G4 :=
    congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) rfl (iUnion_congr (step1GraftChild1_body_inl G4 Δ hΔ_open)))
      (iUnion_congr (step1GraftChild1_body_inr G4 Δ hΔ_open))
  { stage := G4.stage
    childA := fun j => step1GraftChild1 G4 Δ hΔ_open (Sum.inl j)
    childB := fun j => step1GraftChild1 G4 Δ hΔ_open (Sum.inr j)
    childA_inter_stage := fun j =>
      Eq.trans (congrArg (· ∩ G4.stage.toThickened.thickening) (step1GraftChild1_body_inl G4 Δ hΔ_open j))
        (Subset.antisymm
          ((inter_subset_inter_left _ (subset_union_left.trans subset_union_left)).trans
            (G4.childA_inter_stage j).subset)
          (subset_inter (G4.childA j).stage.toThickened.bdry_subset (G4.stage.toThickened.basisA_subset j)))
    childB_inter_stage := fun j =>
      Eq.trans (congrArg (· ∩ G4.stage.toThickened.thickening) (step1GraftChild1_body_inr G4 Δ hΔ_open j))
        (Subset.antisymm
          ((inter_subset_inter_left _ (subset_union_left.trans subset_union_left)).trans
            (G4.childB_inter_stage j).subset)
          (subset_inter (G4.childB j).stage.toThickened.bdry_subset (G4.stage.toThickened.basisB_subset j)))
    child_body_pw := by
      rintro (j₁ | j₁) (j₂ | j₂) hne
      · exact (G4.child_body_pw hne).mono
          ((step1GraftChild1_body_inl G4 Δ hΔ_open j₁).subset.trans (subset_union_left.trans subset_union_left))
          ((step1GraftChild1_body_inl G4 Δ hΔ_open j₂).subset.trans (subset_union_left.trans subset_union_left))
      · exact (G4.child_body_pw hne).mono
          ((step1GraftChild1_body_inl G4 Δ hΔ_open j₁).subset.trans (subset_union_left.trans subset_union_left))
          ((step1GraftChild1_body_inr G4 Δ hΔ_open j₂).subset.trans (subset_union_left.trans subset_union_left))
      · exact (G4.child_body_pw hne).mono
          ((step1GraftChild1_body_inr G4 Δ hΔ_open j₁).subset.trans (subset_union_left.trans subset_union_left))
          ((step1GraftChild1_body_inl G4 Δ hΔ_open j₂).subset.trans (subset_union_left.trans subset_union_left))
      · exact (G4.child_body_pw hne).mono
          ((step1GraftChild1_body_inr G4 Δ hΔ_open j₁).subset.trans (subset_union_left.trans subset_union_left))
          ((step1GraftChild1_body_inr G4 Δ hΔ_open j₂).subset.trans (subset_union_left.trans subset_union_left))
    child_openCaps_disj_body := by
      rintro (j | j)
      · exact (Disjoint.union_left
          (disjoint_iUnion_left.mpr fun l => hΔ_open ⟨Sum.inl j, Sum.inl l⟩)
          (disjoint_iUnion_left.mpr fun l => hΔ_open ⟨Sum.inl j, Sum.inr l⟩)).mono_right hBodyEq.subset
      · exact (Disjoint.union_left
          (disjoint_iUnion_left.mpr fun l => hΔ_open ⟨Sum.inr j, Sum.inl l⟩)
          (disjoint_iUnion_left.mpr fun l => hΔ_open ⟨Sum.inr j, Sum.inr l⟩)).mono_right hBodyEq.subset }

omit [SecondCountableTopology M] in
private lemma step1GraftHeight4Caps_body {K' : Set M} {b : FramedDiskBoundary M K'}
    (G4 : SmoothModelGrope4D b 4)
    (Δ : ∀ q : Step1Height4Sub2Idx G4, SmoothCap4D (step1Height4Sub2Bdy G4 q))
    (hΔ_open : ∀ q, Disjoint ((Δ q).disc.framing '' {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2})
      (step1Stage12Body G4)) :
    (step1GraftHeight4Caps G4 Δ hΔ_open).bodyCarrier = step1Stage12Body G4 :=
  congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) rfl (iUnion_congr (step1GraftChild1_body_inl G4 Δ hΔ_open)))
    (iUnion_congr (step1GraftChild1_body_inr G4 Δ hΔ_open))

omit [SecondCountableTopology M] in
private lemma step1GraftHeight4Caps_caps_sub {K' : Set M} {b : FramedDiskBoundary M K'}
    (G4 : SmoothModelGrope4D b 4)
    (Δ : ∀ q : Step1Height4Sub2Idx G4, SmoothCap4D (step1Height4Sub2Bdy G4 q))
    (hΔ_open : ∀ q, Disjoint ((Δ q).disc.framing '' {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2})
      (step1Stage12Body G4)) :
    (step1GraftHeight4Caps G4 Δ hΔ_open).capsCarrier ⊆
      ⋃ q : Step1Height4Sub2Idx G4, range (Δ q).disc.framing := by
  rintro z (hA | hB)
  · rcases mem_iUnion.mp hA with ⟨j, hAA | hAB⟩
    · rcases mem_iUnion.mp hAA with ⟨l, hl⟩; exact mem_iUnion.mpr ⟨⟨Sum.inl j, Sum.inl l⟩, hl⟩
    · rcases mem_iUnion.mp hAB with ⟨l, hl⟩; exact mem_iUnion.mpr ⟨⟨Sum.inl j, Sum.inr l⟩, hl⟩
  · rcases mem_iUnion.mp hB with ⟨j, hBA | hBB⟩
    · rcases mem_iUnion.mp hBA with ⟨l, hl⟩; exact mem_iUnion.mpr ⟨⟨Sum.inr j, Sum.inl l⟩, hl⟩
    · rcases mem_iUnion.mp hBB with ⟨l, hl⟩; exact mem_iUnion.mpr ⟨⟨Sum.inr j, Sum.inr l⟩, hl⟩

private def step1LeafToSubIdx {K' : Set M} {b : FramedDiskBoundary M K'}
    (G4 : SmoothModelGrope4D b 4)
    (Δ : ∀ q : Step1Height4Sub2Idx G4, SmoothCap4D (step1Height4Sub2Bdy G4 q))
    (hΔ_open : ∀ q, Disjoint ((Δ q).disc.framing '' {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2})
      (step1Stage12Body G4)) :
    GropeLeafCapIndex (step1GraftHeight4Caps G4 Δ hΔ_open) → Step1Height4Sub2Idx G4
  | ⟨j, Sum.inl ⟨l, Sum.inl ()⟩⟩ => ⟨Sum.inl j, Sum.inl l⟩
  | ⟨j, Sum.inl ⟨l, Sum.inr ()⟩⟩ => ⟨Sum.inl j, Sum.inr l⟩
  | ⟨j, Sum.inr ⟨l, Sum.inl ()⟩⟩ => ⟨Sum.inr j, Sum.inl l⟩
  | ⟨j, Sum.inr ⟨l, Sum.inr ()⟩⟩ => ⟨Sum.inr j, Sum.inr l⟩

private def step1SubIdxToLeaf {K' : Set M} {b : FramedDiskBoundary M K'}
    (G4 : SmoothModelGrope4D b 4)
    (Δ : ∀ q : Step1Height4Sub2Idx G4, SmoothCap4D (step1Height4Sub2Bdy G4 q))
    (hΔ_open : ∀ q, Disjoint ((Δ q).disc.framing '' {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2})
      (step1Stage12Body G4)) :
    Step1Height4Sub2Idx G4 → GropeLeafCapIndex (step1GraftHeight4Caps G4 Δ hΔ_open)
  | ⟨Sum.inl j, Sum.inl l⟩ => ⟨j, Sum.inl ⟨l, Sum.inl ()⟩⟩
  | ⟨Sum.inl j, Sum.inr l⟩ => ⟨j, Sum.inl ⟨l, Sum.inr ()⟩⟩
  | ⟨Sum.inr j, Sum.inl l⟩ => ⟨j, Sum.inr ⟨l, Sum.inl ()⟩⟩
  | ⟨Sum.inr j, Sum.inr l⟩ => ⟨j, Sum.inr ⟨l, Sum.inr ()⟩⟩

omit [SecondCountableTopology M] in
private lemma step1LeafToSubIdx_inj {K' : Set M} {b : FramedDiskBoundary M K'}
    (G4 : SmoothModelGrope4D b 4)
    (Δ : ∀ q : Step1Height4Sub2Idx G4, SmoothCap4D (step1Height4Sub2Bdy G4 q))
    (hΔ_open : ∀ q, Disjoint ((Δ q).disc.framing '' {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2})
      (step1Stage12Body G4)) :
    Function.Injective (step1LeafToSubIdx G4 Δ hΔ_open) :=
  Function.LeftInverse.injective (g := step1SubIdxToLeaf G4 Δ hΔ_open) fun q => by
    rcases q with ⟨j, ⟨l, ⟨⟩ | ⟨⟩⟩ | ⟨l, ⟨⟩ | ⟨⟩⟩⟩ <;> rfl

omit [SecondCountableTopology M] in
private lemma step1GraftHeight4Caps_leaf_eq {K' : Set M} {b : FramedDiskBoundary M K'}
    (orient : SmoothOrientation4D M) (G4 : SmoothModelGrope4D b 4)
    (Δ : ∀ q : Step1Height4Sub2Idx G4, SmoothCap4D (step1Height4Sub2Bdy G4 q))
    (hΔ_open : ∀ q, Disjoint ((Δ q).disc.framing '' {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2})
      (step1Stage12Body G4))
    (q : GropeLeafCapIndex (step1GraftHeight4Caps G4 Δ hΔ_open)) :
    let s := step1LeafToSubIdx G4 Δ hΔ_open q
    (gropeLeafCap (step1GraftHeight4Caps G4 Δ hΔ_open) q).disc.framing = (Δ s).disc.framing ∧
    (gropeLeafCap (step1GraftHeight4Caps G4 Δ hΔ_open) q).disc.core = (Δ s).disc.core ∧
    discCoreMap4D (gropeLeafCap (step1GraftHeight4Caps G4 Δ hΔ_open) q).disc = discCoreMap4D (Δ s).disc ∧
    discSelfInterSignSum orient (gropeLeafCap (step1GraftHeight4Caps G4 Δ hΔ_open) q).disc =
      discSelfInterSignSum orient (Δ s).disc := by
  rcases q with ⟨j, ⟨l, ⟨⟩ | ⟨⟩⟩ | ⟨l, ⟨⟩ | ⟨⟩⟩⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Package a grafted height-2 grope `step1GraftHeight4Caps G4 Δ hΔ_open` as a
`P1BStep3OutletHeight2Grope` (abstracted at top level to avoid local-`let` `whnf` blowup). -/
private def step1BuildOutletHeight2Grope
    (orient : SmoothOrientation4D M) {K' : Set M}
    {g_out : FramedCircle} {Φ : complexTwoSpace → M}
    {b : FramedDiskBoundary M K'}
    (G4 : SmoothModelGrope4D b 4)
    (hCol : (Φ ∘ g_out.chart) =ᶠ[𝓝ˢ attachingCircle] (G4.stage.baseMap ∘ complexTwoToEuc4CLE_A8))
    (Δ : ∀ q : Step1Height4Sub2Idx G4, SmoothCap4D (step1Height4Sub2Bdy G4 q))
    (hΔ_open : ∀ q, Disjoint ((Δ q).disc.framing '' {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2})
      (step1Stage12Body G4))
    (hΔ_pw : Pairwise fun s₁ s₂ => Disjoint (range (Δ s₁).disc.framing) (range (Δ s₂).disc.framing))
    (hΔ_sign : ∀ s (u v : ClosedD2), u ≠ v → (Δ s).disc.core u = (Δ s).disc.core v →
      manifoldTransverseSign4D orient (discCoreMap4D (Δ s).disc) (discCoreMap4D (Δ s).disc) u.1 v.1 ≠ 0)
    (hΔ_fin : ∀ s, {u : ClosedD2 × ClosedD2 | u.1 ≠ u.2 ∧ (Δ s).disc.core u.1 = (Δ s).disc.core u.2}.Finite)
    (hΔ_nt : ∀ s (u v w : ClosedD2), u ≠ v → u ≠ w → v ≠ w →
      (Δ s).disc.core u = (Δ s).disc.core v → (Δ s).disc.core u ≠ (Δ s).disc.core w)
    (hΔ_bal : ∀ s, discSelfInterSignSum orient (Δ s).disc = 0) :
    P1BStep3OutletHeight2Grope orient K' g_out Φ :=
  { b := b
    grope := step1GraftHeight4Caps G4 Δ hΔ_open
    collar := hCol
    leaf_pw := fun q₁ q₂ hne => by
      obtain ⟨hfr₁, -, -, -⟩ := step1GraftHeight4Caps_leaf_eq orient G4 Δ hΔ_open q₁
      obtain ⟨hfr₂, -, -, -⟩ := step1GraftHeight4Caps_leaf_eq orient G4 Δ hΔ_open q₂
      exact hfr₁ ▸ hfr₂ ▸ hΔ_pw (fun h => hne (step1LeafToSubIdx_inj G4 Δ hΔ_open h))
    leaf_open_body := fun q => by
      obtain ⟨hfr, -, -, -⟩ := step1GraftHeight4Caps_leaf_eq orient G4 Δ hΔ_open q
      exact (hΔ_open (step1LeafToSubIdx G4 Δ hΔ_open q)).mono
        (congrArg (fun f : StandardHandle → M => f '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (congrArg DFunLike.coe hfr)).subset
        (step1GraftHeight4Caps_body G4 Δ hΔ_open).subset
    leaf_transverse := fun q u v huv hEq => by
      obtain ⟨-, hcore, hcm, -⟩ := step1GraftHeight4Caps_leaf_eq orient G4 Δ hΔ_open q
      rw [hcore] at hEq; rw [hcm]
      exact isManifoldTransverseAt_of_sign_ne_zero_A8 orient (hΔ_sign _ u v huv hEq)
    leaf_fin := fun q => by
      obtain ⟨-, hcore, -, -⟩ := step1GraftHeight4Caps_leaf_eq orient G4 Δ hΔ_open q
      have hSetEq :
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
            (gropeLeafCap (step1GraftHeight4Caps G4 Δ hΔ_open) q).disc.core p.1 =
              (gropeLeafCap (step1GraftHeight4Caps G4 Δ hΔ_open) q).disc.core p.2} =
          {u : ClosedD2 × ClosedD2 | u.1 ≠ u.2 ∧
            (Δ (step1LeafToSubIdx G4 Δ hΔ_open q)).disc.core u.1 =
              (Δ (step1LeafToSubIdx G4 Δ hΔ_open q)).disc.core u.2} := by
        ext u; exact and_congr_right fun _ => by rw [hcore]
      rw [hSetEq]; exact hΔ_fin _
    leaf_no_triple := fun q u v w huv huw => by
      obtain ⟨-, hcore, -, -⟩ := step1GraftHeight4Caps_leaf_eq orient G4 Δ hΔ_open q
      rw [hcore] at huv huw
      by_contra h; push Not at h
      exact hΔ_nt _ u v w h.1 h.2.1 h.2.2 huv huw
    leaf_balanced := fun q => by
      obtain ⟨-, -, -, hbal⟩ := step1GraftHeight4Caps_leaf_eq orient G4 Δ hΔ_open q
      exact hbal.trans (hΔ_bal _)
    obs_clear := Disjoint.union_left
      (Disjoint.mono_left (step1GraftHeight4Caps_body G4 Δ hΔ_open).subset
        (Disjoint.union_left
          (Disjoint.union_left G4.stage.toThickened.disjoint_K
            (disjoint_iUnion_left.mpr fun j => (G4.childA j).stage.toThickened.disjoint_K))
          (disjoint_iUnion_left.mpr fun j => (G4.childB j).stage.toThickened.disjoint_K)))
      (Disjoint.mono_left (step1GraftHeight4Caps_caps_sub G4 Δ hΔ_open)
        (disjoint_iUnion_left.mpr fun s => (Δ s).disc.disjoint_K)) }

/-- Room-by-room balanced contraction of all Stage-(3,4) height-2 sub-gropes of `P2.G4_pos` into a
globally pairwise framing-disjoint family of balanced caps `Δ2`. -/
private lemma step1_contract_sub2_caps
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {S0 : P1BStep3Stage0Data C1}
    {P0 : P1BStep3Prop181Step0Data C1 S0}
    {P1 : P1BStep3Step1Piece1Data C1 S0 P0}
    (P2 : P1BStep3Step1Piece2Data C1 S0 P0 P1) :
    ∃ Δ2 : ∀ (a : Σ k : OG.κ, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true})
      (s : Step1Height4Sub2Idx (P2.G4_pos a.1 a.2)),
      SmoothCap4D (step1Height4Sub2Bdy (P2.G4_pos a.1 a.2) s),
      (∀ a s, (Δ2 a s).disc.framing '' {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2} ⊆ P2.R_room (P2.roomOf a s)) ∧
      (∀ a s, range (Δ2 a s).disc.framing ⊆
        P2.R_room (P2.roomOf a s) ∪ range (step1Height4Sub2Bdy (P2.G4_pos a.1 a.2) s).map) ∧
      Pairwise (fun p₁ p₂ : Σ a : Σ k : OG.κ, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true},
          Step1Height4Sub2Idx (P2.G4_pos a.1 a.2) =>
        Disjoint (range (Δ2 p₁.1 p₁.2).disc.framing) (range (Δ2 p₂.1 p₂.2).disc.framing)) ∧
      (∀ a s (x y : ClosedD2), x ≠ y → (Δ2 a s).disc.core x = (Δ2 a s).disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D (Δ2 a s).disc) (discCoreMap4D (Δ2 a s).disc) x.1 y.1 ≠ 0) ∧
      (∀ a s, {u : ClosedD2 × ClosedD2 | u.1 ≠ u.2 ∧ (Δ2 a s).disc.core u.1 = (Δ2 a s).disc.core u.2}.Finite) ∧
      (∀ a s (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (Δ2 a s).disc.core x = (Δ2 a s).disc.core y → (Δ2 a s).disc.core x ≠ (Δ2 a s).disc.core z) ∧
      (∀ a s, discSelfInterSignSum P.orient (Δ2 a s).disc = 0) := by
  classical
  let A := Σ k : OG.κ, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
  let SubIdx := Σ a : A, Step1Height4Sub2Idx (P2.G4_pos a.1 a.2)
  let bSub (p : SubIdx) : FramedDiskBoundary M OG.obstacleWExt :=
    step1Height4Sub2Bdy (P2.G4_pos p.1.1 p.1.2) p.2
  let GSub (p : SubIdx) : SmoothModelGrope4D (bSub p) 2 :=
    step1Height4Sub2Grope (P2.G4_pos p.1.1 p.1.2) p.2
  have hPerRoom : ∀ ρ : P2.RoomIdx,
      ∃ Δ_ρ : ∀ q : {p : SubIdx // P2.roomOf p.1 p.2 = ρ}, SmoothCap4D (bSub q.1),
        (∀ q, (Δ_ρ q).disc.framing '' {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2} ⊆ P2.R_room ρ) ∧
        (∀ q, range (Δ_ρ q).disc.framing ⊆ P2.R_room ρ ∪ range (bSub q.1).map) ∧
        Pairwise (fun q₁ q₂ => Disjoint (range (Δ_ρ q₁).disc.framing) (range (Δ_ρ q₂).disc.framing)) ∧
        (∀ q (x y : ClosedD2), x ≠ y → (Δ_ρ q).disc.core x = (Δ_ρ q).disc.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D (Δ_ρ q).disc) (discCoreMap4D (Δ_ρ q).disc) x.1 y.1 ≠ 0) ∧
        (∀ q, {u : ClosedD2 × ClosedD2 | u.1 ≠ u.2 ∧ (Δ_ρ q).disc.core u.1 = (Δ_ρ q).disc.core u.2}.Finite) ∧
        (∀ q (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
          (Δ_ρ q).disc.core x = (Δ_ρ q).disc.core y → (Δ_ρ q).disc.core x ≠ (Δ_ρ q).disc.core z) ∧
        (∀ q, discSelfInterSignSum P.orient (Δ_ρ q).disc = 0) := by
    intro ρ
    let _ : Fintype {p : SubIdx // P2.roomOf p.1 p.2 = ρ} := (P2.hRoom_fin ρ).fintype
    obtain ⟨Δ_ρ, -, -, -, hOpen, hRng, hPw, hSign, hFin, hNT, hBal⟩ :=
      p1bStep3_height2_family_balanced_contract P.orient
        (fun q : {p : SubIdx // P2.roomOf p.1 p.2 = ρ} => GSub q.1)
        (fun q₁ q₂ hne => by
          have hp : q₁.1 ≠ q₂.1 := fun h => hne (Subtype.ext h)
          by_cases ha : q₁.1.1 = q₂.1.1
          · rcases q₁ with ⟨⟨a, s₁⟩, _⟩; rcases q₂ with ⟨⟨_, s₂⟩, _⟩; dsimp only at ha; subst ha
            exact step1Sub2_body_pw_same (P2.G4_pos a.1 a.2) fun hs => hp (by subst hs; rfl)
          · exact (P2.hBody_pw ha).mono (step1Sub2_body_sub_G4 _ _) (step1Sub2_body_sub_G4 _ _))
        (fun q₁ q₂ => (P2.hOpenCaps_disj_body q₁.1.1 q₂.1.1).mono
          (step1Sub2_openCaps_sub_G4 _ _) (step1Sub2_body_sub_G4 _ _))
        (P2.R_room ρ) (P2.hR_open ρ) (P2.hR_obs ρ) ∅ isClosed_empty
        (fun q => by simpa [sdiff_empty, q.2] using P2.hSub2_in_room q.1.1 q.1.2)
    exact ⟨Δ_ρ, fun q => by simpa [sdiff_empty] using hOpen q,
      fun q => by simpa [sdiff_empty] using hRng q, hPw, hSign, hFin, hNT, hBal⟩
  choose Δ_room hΔr_open hΔr_rng hΔr_pw hΔr_sign hΔr_fin hΔr_nt hΔr_bal using hPerRoom
  refine ⟨fun a s => Δ_room (P2.roomOf a s) ⟨⟨a, s⟩, rfl⟩,
    fun a s => hΔr_open (P2.roomOf a s) ⟨⟨a, s⟩, rfl⟩,
    fun a s => hΔr_rng (P2.roomOf a s) ⟨⟨a, s⟩, rfl⟩,
    fun p₁ p₂ hne => ?_,
    fun a s => hΔr_sign (P2.roomOf a s) ⟨⟨a, s⟩, rfl⟩,
    fun a s => hΔr_fin (P2.roomOf a s) ⟨⟨a, s⟩, rfl⟩,
    fun a s => hΔr_nt (P2.roomOf a s) ⟨⟨a, s⟩, rfl⟩,
    fun a s => hΔr_bal (P2.roomOf a s) ⟨⟨a, s⟩, rfl⟩⟩
  by_cases hρ : P2.roomOf p₁.1 p₁.2 = P2.roomOf p₂.1 p₂.2
  · let ρ := P2.roomOf p₁.1 p₁.2
    have hsub : (⟨p₁, rfl⟩ : {p : SubIdx // P2.roomOf p.1 p.2 = ρ}) ≠ ⟨p₂, hρ.symm⟩ :=
      fun h => hne (congrArg Subtype.val h)
    have hpw := hΔr_pw ρ hsub
    have hcast : ∀ {ρ₁ ρ₂ : P2.RoomIdx} (h : ρ₁ = ρ₂) (p : SubIdx) (hp : P2.roomOf p.1 p.2 = ρ₂),
        (Δ_room ρ₂ ⟨p, hp⟩).disc.framing = (Δ_room ρ₁ ⟨p, hp.trans h.symm⟩).disc.framing := by
      intro ρ₁ ρ₂ h p hp; subst h; rfl
    have heq : (Δ_room ρ ⟨p₂, hρ.symm⟩).disc.framing =
        (Δ_room (P2.roomOf p₂.1 p₂.2) ⟨p₂, rfl⟩).disc.framing :=
      hcast hρ.symm p₂ hρ.symm
    simpa only [ρ, heq] using hpw
  · refine Disjoint.mono (hΔr_rng (P2.roomOf p₁.1 p₁.2) ⟨p₁, rfl⟩)
      (hΔr_rng (P2.roomOf p₂.1 p₂.2) ⟨p₂, rfl⟩) (Disjoint.union_left
      (Disjoint.union_right (P2.hR_pw hρ)
        ((P2.hR_disj_stage12 _ p₂.1.1 p₂.1.2).mono_right (step1Sub2_bdy_sub_stage12 _ _)))
      (Disjoint.union_right
        ((P2.hR_disj_stage12 _ p₁.1.1 p₁.1.2).symm.mono_left (step1Sub2_bdy_sub_stage12 _ _)) ?_))
    by_cases ha : p₁.1 = p₂.1
    · rcases p₁ with ⟨a, s₁⟩; rcases p₂ with ⟨_, s₂⟩; dsimp only at ha; subst ha
      exact (step1Sub2_body_pw_same (P2.G4_pos a.1 a.2) fun hs => hne (by subst hs; rfl)).mono
        (SmoothModelGrope4D.bdry_subset_bodyCarrier _) (SmoothModelGrope4D.bdry_subset_bodyCarrier _)
    · exact (P2.hBody_pw ha).mono
        ((step1Sub2_bdy_sub_stage12 _ _).trans (step1Stage12Body_sub_body _))
        ((step1Sub2_bdy_sub_stage12 _ _).trans (step1Stage12Body_sub_body _))

/-- **Unconditional Room-by-Room Height `4 → 2` Balanced Contraction (`P₂ → G7_pos`)**:
grafts the room-contracted balanced caps from `step1_contract_sub2_caps` onto the Stage-(1,2)
bodies of `P2.G4_pos`! -/
private lemma step1_contract_G4_to_G7_pos
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {S0 : P1BStep3Stage0Data C1}
    {P0 : P1BStep3Prop181Step0Data C1 S0}
    {P1 : P1BStep3Step1Piece1Data C1 S0 P0}
    (P2 : P1BStep3Step1Piece2Data C1 S0 P0 P1) :
    ∃ G7_pos : ∀ k (t : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}),
      P1BStep3OutletHeight2Grope P.orient OG.obstacleWExt
        ((P1.T6₁ k).tower.terminalBoundary t.1) (P1.T6₁ k).Φ,
      (∀ k, Pairwise fun t₁ t₂ => Disjoint (G7_pos k t₁).grope.carrier (G7_pos k t₂).grope.carrier) ∧
      (∀ k l, k ≠ l → ∀ t₁ t₂, Disjoint (G7_pos k t₁).grope.carrier (G7_pos l t₂).grope.carrier) ∧
      (∀ k t, Disjoint ((G7_pos k t).grope.carrier \ range (G7_pos k t).b.map) (P1.T6₁ k).baseCarrier) ∧
      (∀ k t l, k ≠ l → Disjoint (G7_pos k t).grope.carrier (P1.T6₁ l).baseCarrier) ∧
      (∀ k t l j₁, Disjoint (G7_pos k t).grope.carrier (P0.S_raw l j₁).mvfClosedCarrier) ∧
      (∀ k t, ∀ x ∈ (G7_pos k t).grope.carrier,
        P1BStep3MixedChain r ε 3 10 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
  classical
  let A := Σ k : OG.κ, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
  obtain ⟨Δ2, hΔ2_open, hΔ2_rng, hΔ2_pw, hΔ2_sign, hΔ2_fin, hΔ2_nt, hΔ2_bal⟩ :=
    step1_contract_sub2_caps P2
  have hΔ2_disj12 (a : A) (s : Step1Height4Sub2Idx (P2.G4_pos a.1 a.2)) :
      Disjoint ((Δ2 a s).disc.framing '' {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2})
        (step1Stage12Body (P2.G4_pos a.1 a.2)) :=
    (P2.hR_disj_stage12 _ a.1 a.2).mono_left (hΔ2_open a s)
  have hG7_ex :
      ∃ G7_pos : ∀ k (t : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}),
        P1BStep3OutletHeight2Grope P.orient OG.obstacleWExt
          ((P1.T6₁ k).tower.terminalBoundary t.1) (P1.T6₁ k).Φ,
        (∀ k t, (G7_pos k t).b = P2.b_pos k t) ∧
        (∀ a : A, (G7_pos a.1 a.2).grope.bodyCarrier = step1Stage12Body (P2.G4_pos a.1 a.2)) ∧
        (∀ a : A, (G7_pos a.1 a.2).grope.capsCarrier ⊆
          ⋃ q : Step1Height4Sub2Idx (P2.G4_pos a.1 a.2), range (Δ2 a q).disc.framing) :=
    ⟨fun k t =>
      step1BuildOutletHeight2Grope P.orient (P2.G4_pos k t) (P2.hCol k t)
        (Δ2 ⟨k, t⟩) (hΔ2_disj12 ⟨k, t⟩)
        (fun s₁ s₂ hne => @hΔ2_pw ⟨⟨k, t⟩, s₁⟩ ⟨⟨k, t⟩, s₂⟩
          (fun h => hne (eq_of_heq (Sigma.mk.inj h).2)))
        (hΔ2_sign ⟨k, t⟩) (hΔ2_fin ⟨k, t⟩) (hΔ2_nt ⟨k, t⟩) (hΔ2_bal ⟨k, t⟩),
      fun _ _ => rfl,
      fun _ => step1GraftHeight4Caps_body _ _ _,
      fun _ => step1GraftHeight4Caps_caps_sub _ _ _⟩
  obtain ⟨G7_pos, hG7_b, hG2_body, hG2_caps_sub⟩ := hG7_ex
  have hG7_carrier_sub (a : A) :
      (G7_pos a.1 a.2).grope.carrier ⊆
        (P2.G4_pos a.1 a.2).bodyCarrier ∪
          ⋃ s : Step1Height4Sub2Idx (P2.G4_pos a.1 a.2), P2.R_room (P2.roomOf a s) := by
    rintro z (hB | hC)
    · exact Or.inl (step1Stage12Body_sub_body _ (hG2_body a ▸ hB))
    · rcases mem_iUnion.mp (hG2_caps_sub a hC) with ⟨s, hs⟩
      rcases hΔ2_rng a s hs with hR | hb
      · exact Or.inr (mem_iUnion.mpr ⟨s, hR⟩)
      · exact Or.inl (step1Stage12Body_sub_body _ (step1Sub2_bdy_sub_stage12 _ _ hb))
  have hG7_pw_all : Pairwise fun a₁ a₂ : A =>
      Disjoint (G7_pos a₁.1 a₁.2).grope.carrier (G7_pos a₂.1 a₂.2).grope.carrier := by
    intro a₁ a₂ hne
    have hB_pw : Disjoint (G7_pos a₁.1 a₁.2).grope.bodyCarrier (G7_pos a₂.1 a₂.2).grope.bodyCarrier :=
      (P2.hBody_pw hne).mono ((hG2_body a₁).subset.trans (step1Stage12Body_sub_body _))
        ((hG2_body a₂).subset.trans (step1Stage12Body_sub_body _))
    have hC_B : ∀ {u v : A}, u ≠ v →
        Disjoint (G7_pos u.1 u.2).grope.capsCarrier (G7_pos v.1 v.2).grope.bodyCarrier := fun {u v} huv =>
      Disjoint.mono (hG2_caps_sub u) (hG2_body v).subset (disjoint_iUnion_left.mpr fun s =>
        Disjoint.mono_left (hΔ2_rng u s) (Disjoint.union_left (P2.hR_disj_stage12 _ v.1 v.2)
          ((P2.hBody_pw huv).mono
            ((step1Sub2_bdy_sub_stage12 _ _).trans (step1Stage12Body_sub_body _)) (step1Stage12Body_sub_body _))))
    have hC_pw : Disjoint (G7_pos a₁.1 a₁.2).grope.capsCarrier (G7_pos a₂.1 a₂.2).grope.capsCarrier :=
      Disjoint.mono (hG2_caps_sub a₁) (hG2_caps_sub a₂)
        (disjoint_iUnion_left.mpr fun s₁ => disjoint_iUnion_right.mpr fun s₂ =>
          @hΔ2_pw ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ (fun h => hne (congrArg Sigma.fst h)))
    exact Disjoint.union_left (Disjoint.union_right hB_pw (hC_B hne.symm).symm)
      (Disjoint.union_right (hC_B hne) hC_pw)
  refine ⟨G7_pos,
    fun k t₁ t₂ hne => hG7_pw_all (show (⟨k, t₁⟩ : A) ≠ ⟨k, t₂⟩ from fun h => hne (eq_of_heq (Sigma.mk.inj h).2)),
    fun k l hne t₁ t₂ => hG7_pw_all (show (⟨k, t₁⟩ : A) ≠ ⟨l, t₂⟩ from fun h => hne (congrArg Sigma.fst h)),
    fun k t => Set.disjoint_left.mpr fun z ⟨hzC, hznb⟩ hzBase => by
      rcases hG7_carrier_sub ⟨k, t⟩ hzC with hB | hR
      · exact Set.disjoint_left.mp (P2.hBody_open_own k t) ⟨hB, by rwa [← hG7_b k t]⟩ hzBase
      · rcases mem_iUnion.mp hR with ⟨s, hs⟩
        exact Set.disjoint_left.mp (P2.hR_disj_base _ k) hs hzBase,
    fun k t l hne => Disjoint.mono_left (hG7_carrier_sub ⟨k, t⟩)
      (Disjoint.union_left (P2.hBody_foreign_base k t l hne)
        (disjoint_iUnion_left.mpr fun _ => P2.hR_disj_base _ l)),
    fun k t l j₁ => Disjoint.mono_left (hG7_carrier_sub ⟨k, t⟩)
      (Disjoint.union_left (P2.hBody_disj_SrawMVF k t l j₁)
        (disjoint_iUnion_left.mpr fun _ => P2.hR_disj_SrawMVF _ l j₁)),
    fun k t x hx => by
      rcases hG7_carrier_sub ⟨k, t⟩ hx with hB | hR
      · exact P2.hBody_mixed k t x hB
      · rcases mem_iUnion.mp hR with ⟨s, hs⟩
        exact P2.hRoom_mixed ⟨k, t⟩ s x hs⟩

/-! ## Section 3 — Main Step 1 Assembly Theorem (`step3_prop181_step1_of_pieces`, `k = 3`) -/

/-- **BKKPR Prop. 18.1 Step 1 Assembly Theorem (`step3_prop181_step1_of_pieces`)**:
Discharges literal **`P1BStep3Prop181_Step1_Half1Height2AndR6Minus`** (`Step3_Sub1DClose_02_Prop181Interface4D`)
from **`k = 3`** explicit geometric pieces (`P₁`, `P₂`, `P₃`), unconditionally proving inside its
body all four `T6₁_dual_*` clearances, `collar_L_shrunk₁`, all of `F_cont` at `(1, 4)` (from
`P0.U_clean_iness`), full room-by-room height `4 → 2` balanced contraction `G4_pos → G7_pos` at
`(3, 10)` (via `Close3A_01`), and full `S_clean` (`P1BStep3Stage2DualSphere` at `(7, 24)`) assembly! -/
theorem step3_prop181_step1_of_pieces
    (hP1 : P1BStep3Step1Piece1_MinusR6AndFPlus)
    (hP2 : P1BStep3Step1Piece2_PlusCapsToHeight4)
    (hP3 : P1BStep3Step1Piece3_ClearStage2DualsOffG7Pos) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0
  classical
  -- Execute Piece 1 (`T6₁`, `dec₁`, `U_A1`, `U_A2`, `F_pos4`, `S_r3`)
  obtain ⟨P1⟩ := hP1 ε P OG D H5 C1 hCol S0 P0
  -- Execute Piece 2 (`G4_pos` + isolated rooms) and contract room-by-room (`4 → 2`) into `G7_pos`!
  obtain ⟨P2⟩ := hP2 ε P OG D H5 C1 hCol S0 P0 P1
  obtain ⟨G7_pos, hG7_pw_same, hG7_pw_cross, hG7_open_own, hG7_foreign, hG7_SrawMVF, hG7_mixed⟩ :=
    step1_contract_G4_to_G7_pos P2
  -- Execute Piece 3 (`Δ0_clean` at `(7, 24)` off `G7_pos`)
  obtain ⟨P3⟩ := hP3 ε P OG D H5 C1 hCol S0 P0 P1 G7_pos
    hG7_pw_same hG7_pw_cross hG7_open_own hG7_foreign hG7_mixed
  -- (A) Unconditional `collar_L_shrunk₁` and all 4 `T6₁_dual_*` clearances!
  have hUclean_disj_colL (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) :
      Disjoint (range (P1.T6₁ k).collar.collarMap ∪ (P1.T6₁ k).Φ '' (P1.T6₁ k).L) (P0.U_clean k i₁) := by
    rw [P1.hCol_eq k, P1.hΦ_eq k, P1.hL_eq k]
    refine (P0.U_clean_disj_r1_L_col k i₁).symm.mono ?_ subset_closure
    rintro x (hxC | hxL)
    · exact Or.inr hxC
    · exact Or.inl (image_mono subset_union_right hxL)
  have hColShrunk₁ : ∀ k (dec : SixLevelTowerDecomp (P1.T6₁ k).tower) (i₁ : dec.r₁.Outlet),
      Disjoint (range (P1.T6₁ k).collar.collarMap ∪ (P1.T6₁ k).Φ '' (P1.T6₁ k).L)
        ((P1.T6₁ k).Φ '' (dec.h₁ i₁).support) := by
    intro k dec i₁
    obtain ⟨hR, hH⟩ := step1_tower_attach_inj (dec.eq₁.symm.trans (P1.dec₁ k).eq₁)
    rw [hH i₁]
    refine Disjoint.mono_right (P1.h1_sub k (hR ▸ i₁)) (Disjoint.union_right ?_ (hUclean_disj_colL k _))
    rw [P1.hCol_eq k, P1.hΦ_eq k, P1.hL_eq k]
    exact hCol k (S0.dec k) _
  have hDual_foreign : ∀ k l, k ≠ l → Disjoint (range (D.Q.dual k).framing) (P1.T6₁ l).baseCarrier := fun k l hne =>
    Disjoint.mono_right (P1.hbase_sub l) (Disjoint.union_right (C1.T6_dual_foreign_clear k l hne)
      (disjoint_iUnion_right.mpr fun i₁ => (P0.U_clean_disj_Qdual l i₁ k).symm.mono_right subset_closure))
  have hDual_collar : ∀ k, Disjoint (range (D.Q.dual k).framing) (range (P1.T6₁ k).collar.collarMap) := fun k => by
    rw [P1.hCol_eq k]; exact C1.T6_dual_collar_clear k
  have hDual_outside : ∀ k,
      Disjoint ((D.Q.dual k).framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range (D.Q.patch k)})
        ((P1.T6₁ k).Φ '' ((P1.T6₁ k).tower.support ∪ (P1.T6₁ k).L)) := fun k => by
    refine Set.disjoint_left.mpr fun x hxD hxT => ?_
    have hxB : x ∈ (P1.T6₁ k).baseCarrier := Or.inl hxT
    rcases P1.hbase_sub k hxB with (hxOld | hxCol) | hxU
    · exact Set.disjoint_left.mp (C1.T6_dual_outside_patch_clear k) hxD hxOld
    · exact Set.disjoint_left.mp (C1.T6_dual_collar_clear k) (image_subset_range _ _ hxD) hxCol
    · rcases mem_iUnion.mp hxU with ⟨i₁, hi₁⟩
      exact Set.disjoint_left.mp (P0.U_clean_disj_Qdual k i₁ k) (subset_closure hi₁) (image_subset_range _ _ hxD)
  have hDual_higher : ∀ k (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
      (P1.T6₁ k).tower = Tower.attach r₁ h₁ →
      ∀ i : r₁.Outlet, Disjoint (range (D.Q.dual k).framing) ((P1.T6₁ k).Φ '' (h₁ i).support) := by
    intro k r₁ h₁ hEq i
    obtain ⟨hR, hH⟩ := step1_tower_attach_inj (hEq.symm.trans (P1.dec₁ k).eq₁)
    rw [hH i]
    refine Disjoint.mono_right (P1.h1_sub k (hR ▸ i)) (Disjoint.union_right ?_
      ((P0.U_clean_disj_Qdual k _ k).symm.mono_right subset_closure))
    exact C1.T6_dual_higher_clear k (S0.dec k).r₁ (S0.dec k).h₁ (S0.dec k).eq₁ _
  -- (B) Unconditional `F_cont` at `(1, 4)` directly from `P0.U_clean_iness`!
  have hFcont_ex : ∀ k (t : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = false}),
      ∃ F : C(ClosedD2, M),
        range F ⊆ P0.W_pi1_clean k ∧
        ∀ z : BoundaryS1, F (boundaryS1ToD2 z) =
          (P1.T6₁ k).Φ (((P1.T6₁ k).tower.terminalBoundary t.1).chart (complexToEuc2CLE_A8.symm z.1, 0)) := by
    intro k t
    have hIness_all : InessentialIn (P0.W_pi1_clean k) (⋃ i₁, P0.U_clean k i₁) :=
      routeB_inessentialIn_disjoint_open_iUnion (P0.U_clean_open k)
        (fun i₁ i₁' hne => (P0.U_clean_pw k hne).mono subset_closure subset_closure)
        (P0.U_clean_iness k)
    exact p1bStep3_exists_continuousFill_of_inessential hIness_all
      (iUnion_subset (P0.U_clean_sub_W_pi1 k))
      (P1.T6₁ k).smooth.continuousOn ((P1.T6₁ k).tower.terminalBoundary t.1)
      (((P1.T6₁ k).tower.outlet_subset t.1).trans
        (subset_union_left.trans (P1.T6₁ k).base_sub))
      (P1.hminus_term_sub k t)
  choose F_cont hFcont_W hFcont_bdy using hFcont_ex
  -- (C) Unconditional `S_clean` (`P1BStep3Stage2DualSphere` at `(7, 24)`) assembly!
  let S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁ :=
    fun k i₁ =>
      let i₁' : (S0.dec k).r₁.Outlet := P1.hr1_eq k ▸ i₁
      let SR := P0.S_raw k i₁'
      have hU_disj_SR : ∀ l j₁, Disjoint (P0.U_clean l j₁) SR.closedCarrier := fun l j₁ =>
        (P0.U_clean_disj_Sraw l j₁ k i₁').mono_left subset_closure
      { b_F := SR.b_F, F_patch := SR.F_patch, z_patch := SR.z_patch
        b_m := SR.b_m, Δ0 := P3.Δ0_clean k i₁', M0 := SR.M0, V_seam := SR.V_seam
        x_end := SR.x_end, r_hit := SR.r_hit, r_z := SR.r_z, x_safe := SR.x_safe
        F_inj := SR.F_inj, F_bij := SR.F_bij
        F_range_sub := by rw [P1.hΦ_eq k, P1.hW_eq k]; exact SR.F_range_sub
        F_disj_other_base := by
          refine Set.disjoint_left.mpr fun y hyF ⟨hyB, hyNotR2⟩ => ?_
          rcases P1.hbase_sub k hyB with hyOld | hyU
          · rw [P1.hΦ_eq k, P1.hr2_eq k i₁] at hyNotR2
            exact Set.disjoint_left.mp SR.F_disj_other_base hyF ⟨hyOld, hyNotR2⟩
          · rcases mem_iUnion.mp hyU with ⟨j₁, hj₁⟩
            exact Set.disjoint_left.mp (hU_disj_SR k j₁) hj₁ (Or.inr hyF)
        z_cont := SR.z_cont, z_inj := SR.z_inj, z_open_img := SR.z_open_img
        z_props := fun x => by rw [P1.hΦ_eq k, P1.hr2_eq k i₁]; exact SR.z_props x
        M_clV_sub_W := by rw [P1.hΦ_eq k, P1.hW_eq k]; exact SR.M_clV_sub_W
        V_seam_open := SR.V_seam_open, V_seam_bdy := SR.V_seam_bdy
        V_seam_cpt_cl := SR.V_seam_cpt_cl, V_seam_cl_obs := SR.V_seam_cl_obs
        M0_inj := SR.M0_inj
        Δ_open_disj_M := P3.hΔ_open_disj_M k i₁'
        Δ_sign := P3.hΔ_sign k i₁', Δ_fin := P3.hΔ_fin k i₁'
        Δ_nt := P3.hΔ_nt k i₁', Δ_bal := P3.hΔ_bal k i₁', Δ_obs := P3.hΔ_obs k i₁'
        Δ_clV_disj_base := Disjoint.union_left (P3.hΔ_disj_all_base k i₁' k)
          (Disjoint.mono_right (P1.hbase_sub k) (Disjoint.union_right
            (SR.Δ_clV_disj_base.mono_left subset_union_right)
            (disjoint_iUnion_right.mpr fun j₁ =>
              (hU_disj_SR k j₁).symm.mono_left (fun _ hx => Or.inl (Or.inr hx)))))
        M_col_disj_base := Disjoint.mono_right (P1.hbase_sub k) (Disjoint.union_right SR.M_col_disj_base
          (disjoint_iUnion_right.mpr fun j₁ =>
            (hU_disj_SR k j₁).symm.mono_left ((image_subset_range _ _).trans
              (fun _ hx => Or.inl (Or.inl (Or.inr hx))))))
        hr_hit := SR.hr_hit, hr_z := SR.hr_z, x_end_open := SR.x_end_open
        M_hit_eq := SR.M_hit_eq, M_hit_transv := SR.M_hit_transv, M_hit_uniq := SR.M_hit_uniq
        M_base_loc := fun p hp => by
          rcases P1.hbase_sub k hp with hyOld | hyU
          · exact SR.M_base_loc p hyOld
          · rcases mem_iUnion.mp hyU with ⟨j₁, hj₁⟩
            exact (Set.disjoint_left.mp (hU_disj_SR k j₁) hj₁ (Or.inl (Or.inl (Or.inr ⟨p, rfl⟩)))).elim
        z_ball_sub := by rw [P1.hr2_eq k i₁]; exact SR.z_ball_sub
        z_ball_cover := SR.z_ball_cover
        hx_safe_open := SR.hx_safe_open
        hx_safe_out := SR.hx_safe_out }
  have hSclean_car (k : OG.κ) (i₁ : (P1.dec₁ k).r₁.Outlet) :
      (S_clean k i₁).closedCarrier ⊆
        range (P3.Δ0_clean k (P1.hr1_eq k ▸ i₁)).disc.framing ∪
          (P0.S_raw k (P1.hr1_eq k ▸ i₁)).mvfClosedCarrier := by
    rintro x (((hΔ | hM) | hV) | hF)
    · exact Or.inl hΔ
    · exact Or.inr (Or.inl (Or.inl hM))
    · exact Or.inr (Or.inl (Or.inr hV))
    · exact Or.inr (Or.inr hF)
  have hMVF_sub_closed (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) :
      (P0.S_raw k i₁).mvfClosedCarrier ⊆ (P0.S_raw k i₁).closedCarrier := by
    rintro x ((hM | hV) | hF)
    · exact Or.inl (Or.inl (Or.inr hM))
    · exact Or.inl (Or.inr hV)
    · exact Or.inr hF
  exact ⟨{
    T6₁ := P1.T6₁, dec₁ := P1.dec₁, collar_L_shrunk₁ := hColShrunk₁
    T6₁_dual_foreign_clear := hDual_foreign, T6₁_dual_collar_clear := hDual_collar
    T6₁_dual_outside_patch_clear := hDual_outside, T6₁_dual_higher_clear := hDual_higher
    G7_pos := G7_pos, G7_pos_pw_same := hG7_pw_same, G7_pos_pw_cross := hG7_pw_cross
    G7_pos_open_own := hG7_open_own, G7_pos_foreign_base := hG7_foreign, G7_pos_mixed := hG7_mixed
    S_clean := S_clean
    S_clean_foreign_base := fun k i₁ l hne => Disjoint.mono_left (hSclean_car k i₁)
      (Disjoint.union_left (P3.hΔ_disj_all_base k _ l)
        (Disjoint.mono_right (P1.hbase_sub l) (Disjoint.union_right
          ((P0.S_raw_foreign_base k _ l hne).mono_left (hMVF_sub_closed k _))
          (disjoint_iUnion_right.mpr fun j₁ =>
            (P0.U_clean_disj_Sraw l j₁ k _).symm.mono (hMVF_sub_closed k _) subset_closure))))
    S_clean_disj_G7_pos := fun k i₁ l s => Disjoint.mono_left (hSclean_car k i₁)
      (Disjoint.union_left (P3.hΔ_disj_G7 k _ l s) (hG7_SrawMVF l s k _).symm)
    S_clean_mixed := fun k i₁ x hx => by
      rcases hSclean_car k i₁ hx with hΔ | hM
      · exact P3.hΔ_mixed k _ x hΔ
      · rw [P1.hCol_eq k]
        exact p1bStep3_mixedChain_mono (by omega) (by omega)
          (P0.S_raw_mixed k _ x (hMVF_sub_closed k _ hM))
    F_cont := F_cont, F_cont_bdy := hFcont_bdy
    F_cont_obs := fun k t => (P0.W_pi1_clean_obs k).mono_left (hFcont_W k t)
    F_cont_disj_r1 := fun k t => by
      rw [P1.hΦ_eq k, P1.hr1_eq k, P1.hL_eq k, P1.hCol_eq k]
      exact (P0.W_pi1_clean_disj_r1 k).mono_left (hFcont_W k t)
    F_cont_foreign_base := fun k t l hne =>
      (P0.W_pi1_clean_disj_foreign k l hne).mono (hFcont_W k t)
        ((P1.hbase_sub l).trans (union_subset_union_right _ (iUnion_mono fun _ => subset_closure)))
    F_cont_mixed := fun k t x hx => by
      rw [P1.hCol_eq k]; exact P0.W_pi1_clean_mixed k x (hFcont_W k t hx) }⟩

end Step1Assembly

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.step3_prop181_step1_of_pieces
