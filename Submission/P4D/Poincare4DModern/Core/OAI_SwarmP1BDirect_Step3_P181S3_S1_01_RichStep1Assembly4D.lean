import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S1_00_HP1BV3OfStep1Only4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_03_Step1Assembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_04C1_DisjointH4PatchNecks4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C2B_Half2SlotsAndFPlus4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Rich Top-Down Assembly for BKKPR Prop. 18.1 Step 1 (`k = 3 → 0`)
(`OAI_SwarmP1BDirect_Step3_P181S3_S1_01_RichStep1Assembly4D`)

Assembly-Theorem-First closure of literal **`P1BStep3Prop181_Step1_Half1Height2AndR6Minus`**
and frozen **`Poincare4DModern.Core.hP1B_v3`** from three clean, interface-bug-free geometric
pieces:
1. **`P1BStep3P181S3_S1_Piece1Rich`** (`P1_rich`):
   - Localized `(-)`-side Stage-6 replacement `T6₁` strictly inside `P0.U_clean` (`CdxS1_02`),
   - Normal-thinned `S_raw_thin` (shrinking `P0.S_raw.F_patch` off handle tori `K_tor`),
   - Precompact clean handle rooms `U_A1, U_A2, V_ext, O_F ⊆ W_h ⊆ H5.U k` (avoiding
     `OG.obstacleWExt`, `S_raw_thin`, `cap7_pos`, and foreign handles),
   - Embedded planar patches `(F_patch, z_patch)` on `r₃⁺`, height-3 exterior `(+)`-duals
     `(F_pos3, D_pos3)` hitting `F_patch` uniquely and transversely at `u₀`, and on-demand
     Stage-3 dual-sphere factory `hDS_r3` in `U_A2 ∪ T6₁.Φ '' T6₁.W`.
2. **`P1BStep3P181S3_S1_ClearSrawRich`** (`P3_pre_rich`):
   - Clears `S_raw_thin → S_clean` at `(4, 6)` off ALL `(T6₁ l).baseCarrier`, ALL `cap7_pos`,
     ALL `closure U_A1`, AND ALL `range (D_pos3 h).disc.core`!
3. **`P1BStep3P181S3_S1_Piece2Rich`** (`P2_rich`):
   - Normal-thins `D_pos3` off `S_clean`, unembeds `cap7_pos`, pushes down `h₂⁺ → r₃⁺`, slides
     hits into `F_patch`, and tubes into globally pairwise full-carrier-disjoint height-4 gropes
     `G4_pos` with exact OAI collars avoiding `T6₁.baseCarrier` and `S_clean` at `(3, 10)`!

Proves UNCONDITIONALLY inside this module:
- Room extraction (`p1bStep3_uniDrv_isolated_rooms_of_disjointCarriers_h4`) + room-by-room
  balanced `4 → 2` contraction (`p1bStep3_height2_family_balanced_contract`) → `G7_pos`,
- All `T6₁_dual_*` clearances, `collar_L_shrunk₁`, and `r₁`-free continuous fills `F_cont`
  at `(1, 4)` via `P0.U_clean_iness`,
- **`p1bStep3_p181s3_step1_of_rich_pieces`** & **`p1bStep3_p181s3_hP1B_v3_of_rich_pieces`**!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private step1_tower_attach_inj step1Stage12Body step1Stage12Body_sub_body
  step1Sub2_body_sub_G4 step1Sub2_openCaps_sub_G4 step1Sub2_bdy_sub_stage12
  step1Sub2_body_pw_same step1GraftHeight4Caps_body step1GraftHeight4Caps_caps_sub
  step1BuildOutletHeight2Grope from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_03_Step1Assembly4D

section RichStep1Assembly

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Index of a `(+)`-side Stage-2 handle `(k, i₁, i₂)` on a family of six-level towers. -/
abbrev P181S3PlusHdl
    (T6₁ : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    (dec₁ : ∀ k, SixLevelTowerDecomp (T6₁ k).tower) : Type :=
  Σ (k : OG.κ) (i₁ : (dec₁ k).r₁.Outlet),
    {i₂ : ((dec₁ k).r₂ i₁).Outlet // (dec₁ k).isPlus2 i₂ = true}

/-- **Enriched Step 1 Piece 1 Data (`P1BStep3P181S3_Step1Piece1RichData`)**:
Complete, interface-bug-free output of Step 1 Piece 1:
- Localized `(-)`-side Stage-6 replacement `T6₁` strictly inside `P0.U_clean`,
- Normal-thinned `S_raw_thin` avoiding all handle tori `K_tor`,
- Clean handle rooms `U_A1, U_A2, V_ext, O_F ⊆ W_h ⊆ H5.U k`,
- Embedded planar patches `(F_patch, z_patch)` on `r₃⁺` + height-3 exterior `(+)`-duals
  `(F_pos3, D_pos3)` hitting `F_patch` uniquely and transversely at `u₀`,
- On-demand Stage-3 dual-sphere factory `hDS_r3` in `U_A2 ∪ T6₁.Φ '' T6₁.W`. -/
structure P1BStep3P181S3_Step1Piece1RichData
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (S0 : P1BStep3Stage0Data C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0) where
  -- (A) Localized `(-)`-side Stage-6 grafted towers & retagged `(+)`-side Stage-7 caps:
  T6₁ : ∀ k, P1BDirectRerootedSixLevel D H5.U k
  dec₁ : ∀ k, SixLevelTowerDecomp (T6₁ k).tower
  hL_img_sub : ∀ k, (T6₁ k).Φ '' (T6₁ k).L ⊆ (C1.T6 k).Φ '' (C1.T6 k).L
  hΦ_eqOn_r1r2 : ∀ k, EqOn (T6₁ k).Φ (C1.T6 k).Φ
    ((S0.dec k).r₁.surface.image ∪ ⋃ i₁, ((S0.dec k).r₂ i₁).surface.image)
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
  hPlus_h2_img_eq : ∀ k (i₁ : (dec₁ k).r₁.Outlet) (i₂ : ((dec₁ k).r₂ i₁).Outlet),
    (dec₁ k).isPlus2 i₂ = true →
    (T6₁ k).Φ '' ((dec₁ k).h₂ i₁ i₂).support =
      (C1.T6 k).Φ '' ((S0.dec k).h₂ (hr1_eq k ▸ i₁) (hr2_eq k i₁ ▸ i₂)).support
  ePlusTerm : ∀ k,
    {t : (T6₁ k).tower.Terminal // (dec₁ k).isPlusTerminal t = true} ≃
      {t₀ : (C1.T6 k).tower.Terminal // (S0.dec k).isPlusTerminal t₀ = true}
  cap7_pos : ∀ k (t : {t : (T6₁ k).tower.Terminal // (dec₁ k).isPlusTerminal t = true}),
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((T6₁ k).tower.terminalBoundary t.1) (T6₁ k).Φ ((T6₁ k).D_o t.1) ((T6₁ k).U_mod t.1)
  hcap7_pos_core : ∀ k t (u : ClosedD2),
    (cap7_pos k t).disc.disc.core u = (S0.cap7_gp k (ePlusTerm k t).1).disc.disc.core u
  hcap7_pos_fr : ∀ k t,
    range (cap7_pos k t).disc.disc.framing = range (S0.cap7_gp k (ePlusTerm k t).1).disc.disc.framing
  -- (B) Normal-thinned `S_raw` (preserving `closedCarrier ⊆ P0.S_raw.closedCarrier` & `mvf ⊆ T6₁.Φ '' T6₁.W`):
  S_raw_thin : ∀ k (i₁ : (S0.dec k).r₁.Outlet), P1BStep3Stage2DualSphere (C1.T6 k) (S0.dec k) i₁
  hSraw_thin_car : ∀ k i₁, (S_raw_thin k i₁).closedCarrier ⊆ (P0.S_raw k i₁).closedCarrier
  hSraw_thin_mvf : ∀ k i₁, (S_raw_thin k i₁).mvfClosedCarrier ⊆ (P0.S_raw k i₁).mvfClosedCarrier
  hSraw_thin_in_W : ∀ k (i₁ : (S0.dec k).r₁.Outlet),
    range (S_raw_thin k i₁).F_patch.framing ∪ range (S_raw_thin k i₁).M0.disc.framing ∪
      closure (S_raw_thin k i₁).V_seam ⊆ (T6₁ k).Φ '' (T6₁ k).W
  -- (C) Pairwise-disjoint clean handle rooms `U_A1, V_ext, O_F ⊆ W_h ⊆ H5.U h.1`:
  W_h : P181S3PlusHdl T6₁ dec₁ → Set M
  U_A1 : P181S3PlusHdl T6₁ dec₁ → Set M
  V_ext : P181S3PlusHdl T6₁ dec₁ → Set M
  O_F : P181S3PlusHdl T6₁ dec₁ → Set M
  hWh_open : ∀ h, IsOpen (W_h h)
  hWh_sub_H5U : ∀ h, W_h h ⊆ H5.U h.1
  hWh_pw : Pairwise fun h₁ h₂ => Disjoint (W_h h₁) (W_h h₂)
  hWh_disj_Sraw : ∀ h l j₁, Disjoint (W_h h) (S_raw_thin l j₁).closedCarrier
  hWh_disj_cap7 : ∀ h l t, Disjoint (W_h h) (range (cap7_pos l t).disc.disc.core)
  hWh_disj_other_h2 : ∀ h₁ h₂, h₁ ≠ h₂ →
    Disjoint (W_h h₁) ((T6₁ h₂.1).Φ '' ((dec₁ h₂.1).h₂ h₂.2.1 h₂.2.2.1).support)
  hUA1_open : ∀ h, IsOpen (U_A1 h)
  hUA1_cpt : ∀ h, IsCompact (closure (U_A1 h))
  hUA1_cl_sub : ∀ h, closure (U_A1 h) ⊆ W_h h \ (T6₁ h.1).baseCarrier
  hVext_open : ∀ h, IsOpen (V_ext h)
  hVext_sub_W : ∀ h, V_ext h ⊆ W_h h
  hOF_open : ∀ h, IsOpen (O_F h)
  hOF_sub_W : ∀ h, O_F h ⊆ W_h h
  hUA1_disj_OF : ∀ h, Disjoint (U_A1 h) (O_F h)
  -- (D) Embedded planar patch `(F_patch, z_patch)` on `r₃⁺` + exterior height-3 dual `(F_pos3, D_pos3)`:
  b_F : P181S3PlusHdl T6₁ dec₁ → FramedDiskBoundary M OG.obstacleWExt
  F_patch : ∀ h, CInfFramedDisc (b_F h)
  z_patch : P181S3PlusHdl T6₁ dec₁ → ClosedD2 → ℂ
  hF_inj : ∀ h, Function.Injective (F_patch h).framing
  hF_bij : ∀ h (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((F_patch h).extMap (handleToEuc4 p)) ∘ (F_patch h).extMap) (handleToEuc4 p))
  hF_sub_OF : ∀ h, range (F_patch h).framing ⊆ O_F h
  hz_cont : ∀ h, Continuous (z_patch h)
  hz_inj : ∀ h, Function.Injective (z_patch h)
  hz_props : ∀ h (x : ClosedD2),
    let r₃ := (dec₁ h.1).r₃ h.2.1 h.2.2.1
    z_patch h x ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2) ∧
    (F_patch h).core x = (T6₁ h.1).Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion (z_patch h x)))
  hF_transv_of_plane : ∀ h (α : Euc 2 → M) (y x : Euc 2) (hx : x ∈ OpenD2),
    let r₃ := (dec₁ h.1).r₃ h.2.1 h.2.2.1
    α y = discCoreMap4D (F_patch h) x →
    manifoldTransverseSign4D P.orient α
      (fun u => p1bStep2_planeChartMap r₃.surface (T6₁ h.1).Φ (euc2ProdToEuc4 (u, 0)))
      y (complexToEuc2CLE_A8 (z_patch h ⟨x, ball_subset_closedBall hx⟩)) ≠ 0 →
    manifoldTransverseSign4D P.orient α (discCoreMap4D (F_patch h)) y x ≠ 0
  b_pos3 : P181S3PlusHdl T6₁ dec₁ → FramedDiskBoundary M OG.obstacleWExt
  F_pos3 : ∀ h, SmoothModelGrope4D (b_pos3 h) 3
  D_pos3 : ∀ h, SmoothCap4D (b_pos3 h)
  u₀ : P181S3PlusHdl T6₁ dec₁ → Euc2
  hu₀_open : ∀ h, u₀ h ∈ OpenD2
  hFpos3_sub : ∀ h, (F_pos3 h).carrier ⊆ U_A1 h
  hDpos3_sub_Vext : ∀ h, range (D_pos3 h).disc.framing ⊆ V_ext h
  hFpos3_inter_D : ∀ h, (F_pos3 h).bodyCarrier ∩ range (D_pos3 h).disc.framing = range (b_pos3 h).map
  hFpos3_open_disj_D : ∀ h, Disjoint (F_pos3 h).openCapsCarrier (range (D_pos3 h).disc.framing)
  hDpos3_inj : ∀ h, InjOn (D_pos3 h).disc.framing univ
  hDpos3_hit0 : ∀ h, (D_pos3 h).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
    (F_patch h).extMap (euc2ProdToEuc4 (u₀ h, 0))
  hDpos3_uniq0 : ∀ h (x : ClosedD2), (D_pos3 h).disc.core x ∈ range (F_patch h).core →
    x = ⟨0, mem_closedBall_self zero_le_one⟩
  hDpos3_tr0 : ∀ h, IsManifoldTransverseAt 4 (discCoreMap4D (D_pos3 h).disc)
    (fun u : Euc2 => (F_patch h).extMap (euc2ProdToEuc4 (u, 0))) 0 (u₀ h)
  hDpos3_core_inter_base : ∀ h (x : ClosedD2), (D_pos3 h).disc.core x ∈ (T6₁ h.1).baseCarrier →
    x = ⟨0, mem_closedBall_self zero_le_one⟩
  hDpos3_fr_disj_otherBase : ∀ h,
    Disjoint (range (D_pos3 h).disc.framing) ((T6₁ h.1).baseCarrier \ range (F_patch h).core)
  -- (E) Live height-2 Stage-3 dual slot in `W_h h` (100% immune to `CdxS1_05` adversarial obstacle!):
  env_r3 : ∀ h : P181S3PlusHdl T6₁ dec₁,
    P1BStep3UniDualHandleEnv (T6₁ h.1) (dec₁ h.1) h.2.1 h.2.2.1 (W_h h)
  slot_r3 : ∀ h : P181S3PlusHdl T6₁ dec₁, P1BStep3UniDualHandleSlot (env_r3 h)
  hSlot_disj_UA1 : ∀ h, Disjoint (slot_r3 h).closedCarrier (closure (U_A1 h))
  hSlot_disj_Dpos3 : ∀ h, Disjoint (slot_r3 h).closedCarrier (range (D_pos3 h).disc.core)

/-- **Piece 1 (`P1_rich`)**: produces `P1BStep3P181S3_Step1Piece1RichData C1 S0 P0`. -/
def P1BStep3P181S3_S1_Piece1Rich : Prop :=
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
    Nonempty (P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)

/-- **Piece 3-Pre (`P3_pre_rich`)**: clears `S_raw_thin → S_clean` at `(4, 6)` off ALL
`(T6₁ l).baseCarrier` (foreign), ALL `cap7_pos`, ALL `closure U_A1`, AND ALL
`range (D_pos3 h).disc.core`! -/
def P1BStep3P181S3_S1_ClearSrawRich : Prop :=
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
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0),
    ∃ S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁,
      (∀ k i₁ l, k ≠ l → Disjoint (S_clean k i₁).closedCarrier (P1.T6₁ l).baseCarrier) ∧
      (∀ k i₁ l t, Disjoint (S_clean k i₁).closedCarrier (range (P1.cap7_pos l t).disc.disc.core)) ∧
      (∀ k i₁ h, Disjoint (S_clean k i₁).closedCarrier (closure (P1.U_A1 h))) ∧
      (∀ k i₁ h, Disjoint (S_clean k i₁).closedCarrier (range (P1.D_pos3 h).disc.core)) ∧
      (∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
        P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt))

/-- **Piece 2 (`P2_rich`)**: given `P1_rich` and `S_clean` (avoiding `cap7_pos`, `closure U_A1`,
and `range (D_pos3 h).disc.core`), builds globally pairwise full-carrier-disjoint height-4 `(+)`-side
gropes `G4_pos` with exact OAI collars avoiding `T6₁.baseCarrier` and `S_clean` within `(3, 10)`! -/
def P1BStep3P181S3_S1_Piece2Rich : Prop :=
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
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁),
    (∀ k i₁ l, k ≠ l → Disjoint (S_clean k i₁).closedCarrier (P1.T6₁ l).baseCarrier) →
    (∀ k i₁ l t, Disjoint (S_clean k i₁).closedCarrier (range (P1.cap7_pos l t).disc.disc.core)) →
    (∀ k i₁ h, Disjoint (S_clean k i₁).closedCarrier (closure (P1.U_A1 h))) →
    (∀ k i₁ h, Disjoint (S_clean k i₁).closedCarrier (range (P1.D_pos3 h).disc.core)) →
    (∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) →
    ∃ (b_pos : ∀ k (_ : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}),
        FramedDiskBoundary M OG.obstacleWExt)
      (G4_pos : ∀ k t, SmoothModelGrope4D (b_pos k t) 4),
      (∀ k t,
        ((P1.T6₁ k).Φ ∘ ((P1.T6₁ k).tower.terminalBoundary t.1).chart) =ᶠ[𝓝ˢ attachingCircle]
          ((G4_pos k t).stage.baseMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Pairwise (fun a₁ a₂ : Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true} =>
        Disjoint (G4_pos a₁.1 a₁.2).carrier (G4_pos a₂.1 a₂.2).carrier) ∧
      (∀ k t, Disjoint ((G4_pos k t).carrier \ range (b_pos k t).map) (P1.T6₁ k).baseCarrier) ∧
      (∀ k t l, k ≠ l → Disjoint (G4_pos k t).carrier (P1.T6₁ l).baseCarrier) ∧
      (∀ k t l j₁, Disjoint (G4_pos k t).carrier (S_clean l j₁).closedCarrier) ∧
      (∀ k t, ∀ x ∈ (G4_pos k t).carrier,
        P1BStep3MixedChain r ε 3 10 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt))

/-! ## Unconditional Balanced `4 → 2` Contraction & Full Step 1 Assembly -/

set_option maxHeartbeats 1600000 in
private lemma s1_01_contract_disjoint_G4_to_G7_pos
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {S0 : P1BStep3Stage0Data C1}
    {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    (hSmix : ∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt))
    (b_pos : ∀ k (_ : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}),
      FramedDiskBoundary M OG.obstacleWExt)
    (G4_pos : ∀ k t, SmoothModelGrope4D (b_pos k t) 4)
    (hCol : ∀ k t,
      ((P1.T6₁ k).Φ ∘ ((P1.T6₁ k).tower.terminalBoundary t.1).chart) =ᶠ[𝓝ˢ attachingCircle]
        ((G4_pos k t).stage.baseMap ∘ complexTwoToEuc4CLE_A8))
    (hPw : Pairwise fun a₁ a₂ : Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true} =>
      Disjoint (G4_pos a₁.1 a₁.2).carrier (G4_pos a₂.1 a₂.2).carrier)
    (hOwn : ∀ k t, Disjoint ((G4_pos k t).carrier \ range (b_pos k t).map) (P1.T6₁ k).baseCarrier)
    (hFor : ∀ k t l, k ≠ l → Disjoint (G4_pos k t).carrier (P1.T6₁ l).baseCarrier)
    (hS : ∀ k t l j₁, Disjoint (G4_pos k t).carrier (S_clean l j₁).closedCarrier)
    (hMix : ∀ k t, ∀ x ∈ (G4_pos k t).carrier,
      P1BStep3MixedChain r ε 3 10 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) :
    ∃ G7_pos : ∀ k (t : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}),
      P1BStep3OutletHeight2Grope P.orient OG.obstacleWExt
        ((P1.T6₁ k).tower.terminalBoundary t.1) (P1.T6₁ k).Φ,
      (∀ k, Pairwise fun t₁ t₂ => Disjoint (G7_pos k t₁).grope.carrier (G7_pos k t₂).grope.carrier) ∧
      (∀ k l, k ≠ l → ∀ t₁ t₂, Disjoint (G7_pos k t₁).grope.carrier (G7_pos l t₂).grope.carrier) ∧
      (∀ k t, Disjoint ((G7_pos k t).grope.carrier \ range (G7_pos k t).b.map) (P1.T6₁ k).baseCarrier) ∧
      (∀ k t l, k ≠ l → Disjoint (G7_pos k t).grope.carrier (P1.T6₁ l).baseCarrier) ∧
      (∀ k t l j₁, Disjoint (G7_pos k t).grope.carrier (S_clean l j₁).closedCarrier) ∧
      (∀ k t, ∀ x ∈ (G7_pos k t).grope.carrier,
        P1BStep3MixedChain r ε 3 10 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
  let A := Σ k : OG.κ, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
  let B := Σ k : OG.κ, (P1.dec₁ k).r₁.Outlet
  let Z_all : Set M := (⋃ l, (P1.T6₁ l).baseCarrier) ∪ (⋃ a : B, (S_clean a.1 a.2).closedCarrier)
  have hB_lf : LocallyFinite (fun k => (P1.T6₁ k).baseCarrier) :=
    p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega)
      _ fun k x hx => p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ k) hx
  have hS_lf : LocallyFinite (fun a : B => (S_clean a.1 a.2).closedCarrier) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 4) (m_del := 6) (by omega) (by omega) _ hSmix
  have hZ_cl : IsClosed Z_all :=
    (hB_lf.isClosed_iUnion fun k => (P1.T6₁ k).isCompact_baseCarrier.isClosed).union
      (hS_lf.isClosed_iUnion fun a => (S_clean a.1 a.2).isCompact_closedCarrier.isClosed)
  let Ω_ctrl (a : A) : Set M :=
    {x | P1BStep3MixedChain r ε 3 10 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)}
  have hG_lf : LocallyFinite (fun a : A => (G4_pos a.1 a.2).carrier) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 3) (m_del := 10) (by omega) (by omega) _ hMix
  have hG_Z (a : A) : Disjoint ((G4_pos a.1 a.2).carrier \ range (b_pos a.1 a.2).map) Z_all := by
    rw [disjoint_left]; rintro x hx (hBase | hClean)
    · rcases mem_iUnion.mp hBase with ⟨l, hl⟩
      by_cases heq : l = a.1
      · subst l; exact disjoint_left.mp (hOwn a.1 a.2) hx hl
      · exact disjoint_left.mp (hFor a.1 a.2 l (Ne.symm heq)) hx.1 hl
    · rcases mem_iUnion.mp hClean with ⟨b, hb⟩
      exact disjoint_left.mp (hS a.1 a.2 b.1 b.2) hx.1 hb
  obtain ⟨R, hRo, hRK, hRpw, hRZ, hR12, hRsub, hRctrl, _⟩ :=
    p1bStep3_uniDrv_isolated_rooms_of_disjointCarriers_h4 OG.isClosed_obstacleWExt
      (fun a : A => G4_pos a.1 a.2) hPw hG_lf Ω_ctrl
      (fun a => p1bStep3_mixedChain_isOpen_left P.continuous_r (Or.inl (by omega)) _)
      (fun a => hMix a.1 a.2) Z_all hZ_cl hG_Z
  -- Contract each `G4_pos a`'s Stage-(3,4) height-2 sub-gropes independently inside `R a`!
  have hCon_one : ∀ a : A,
      ∃ Δ : ∀ s : Step1Height4Sub2Idx (G4_pos a.1 a.2), SmoothCap4D (step1Height4Sub2Bdy (G4_pos a.1 a.2) s),
        (∀ s, (Δ s).disc.framing '' {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2} ⊆ R a) ∧
        (∀ s, range (Δ s).disc.framing ⊆ R a ∪ range (step1Height4Sub2Bdy (G4_pos a.1 a.2) s).map) ∧
        Pairwise (fun s₁ s₂ => Disjoint (range (Δ s₁).disc.framing) (range (Δ s₂).disc.framing)) ∧
        (∀ s (u v : ClosedD2), u ≠ v → (Δ s).disc.core u = (Δ s).disc.core v →
          manifoldTransverseSign4D P.orient (discCoreMap4D (Δ s).disc) (discCoreMap4D (Δ s).disc) u.1 v.1 ≠ 0) ∧
        (∀ s, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Δ s).disc.core p.1 = (Δ s).disc.core p.2}.Finite) ∧
        (∀ s (u v w : ClosedD2), u ≠ v → u ≠ w → v ≠ w →
          (Δ s).disc.core u = (Δ s).disc.core v → (Δ s).disc.core u ≠ (Δ s).disc.core w) ∧
        (∀ s, discSelfInterSignSum P.orient (Δ s).disc = 0) := fun a => by
    let _ : Fintype (Step1Height4Sub2Idx (G4_pos a.1 a.2)) := inferInstance
    obtain ⟨Δ, _, _, _, hOpen, hRng, hPwΔ, hSign, hFin, hNt, hBal⟩ :=
      p1bStep3_height2_family_balanced_contract P.orient
        (fun s => step1Height4Sub2Grope (G4_pos a.1 a.2) s)
        (fun _ _ hne => step1Sub2_body_pw_same (G4_pos a.1 a.2) hne)
        (fun s₁ s₂ => (m2_04c1_openCaps_disj_body (G4_pos a.1 a.2)).mono
          (step1Sub2_openCaps_sub_G4 _ s₁) (step1Sub2_body_sub_G4 _ s₂))
        (R a) (hRo a) (hRK a) ∅ isClosed_empty
        (fun s => by simpa only [sdiff_empty] using hRsub a s)
    exact ⟨Δ, fun s => by simpa only [sdiff_empty] using hOpen s,
      fun s => by simpa only [sdiff_empty] using hRng s, hPwΔ, hSign, hFin, hNt, hBal⟩
  choose Δ hΔ_open hΔ_rng hΔ_pw hΔ_sign hΔ_fin hΔ_nt hΔ_bal using hCon_one
  let G7_pos : ∀ k (t : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}),
      P1BStep3OutletHeight2Grope P.orient OG.obstacleWExt
        ((P1.T6₁ k).tower.terminalBoundary t.1) (P1.T6₁ k).Φ := fun k t =>
    step1BuildOutletHeight2Grope P.orient (G4_pos k t) (hCol k t) (Δ ⟨k, t⟩)
      (fun s => (hR12 ⟨k, t⟩ ⟨k, t⟩).mono_left (hΔ_open ⟨k, t⟩ s))
      (hΔ_pw ⟨k, t⟩) (hΔ_sign ⟨k, t⟩) (hΔ_fin ⟨k, t⟩) (hΔ_nt ⟨k, t⟩) (hΔ_bal ⟨k, t⟩)
  have hG7_body (a : A) : (G7_pos a.1 a.2).grope.bodyCarrier = step1Stage12Body (G4_pos a.1 a.2) :=
    step1GraftHeight4Caps_body _ _ _
  have hG7_caps (a : A) : (G7_pos a.1 a.2).grope.capsCarrier ⊆
      ⋃ s : Step1Height4Sub2Idx (G4_pos a.1 a.2), range (Δ a s).disc.framing :=
    step1GraftHeight4Caps_caps_sub _ _ _
  have hG7_sub (a : A) : (G7_pos a.1 a.2).grope.carrier ⊆ (G4_pos a.1 a.2).bodyCarrier ∪ R a :=
    union_subset (hG7_body a ▸ (step1Stage12Body_sub_body _).trans subset_union_left)
      ((hG7_caps a).trans (iUnion_subset fun s => (hΔ_rng a s).trans
        (union_subset subset_union_right
          (((step1Sub2_bdy_sub_stage12 _ _).trans (step1Stage12Body_sub_body _)).trans subset_union_left))))
  -- Clean pairwise disjointness via `step1Stage12Body` + `hR12` + `hRpw`:
  have hG7_pw_clean : ∀ a₁ a₂ : A, a₁ ≠ a₂ →
      Disjoint (G7_pos a₁.1 a₁.2).grope.carrier (G7_pos a₂.1 a₂.2).grope.carrier := fun a₁ a₂ hne => by
    have hSub12 (a : A) : (G7_pos a.1 a.2).grope.carrier ⊆ step1Stage12Body (G4_pos a.1 a.2) ∪ R a :=
      union_subset (hG7_body a ▸ subset_union_left)
        ((hG7_caps a).trans (iUnion_subset fun s => (hΔ_rng a s).trans
          (union_subset subset_union_right ((step1Sub2_bdy_sub_stage12 _ _).trans subset_union_left))))
    exact Disjoint.mono (hSub12 a₁) (hSub12 a₂)
      (Disjoint.union_left
        (Disjoint.union_right
          ((hPw hne).mono ((step1Stage12Body_sub_body _).trans subset_union_left)
            ((step1Stage12Body_sub_body _).trans subset_union_left))
          (hR12 a₂ a₁).symm)
        (Disjoint.union_right (hR12 a₁ a₂) (hRpw hne)))
  refine ⟨G7_pos,
    fun k t₁ t₂ hne => hG7_pw_clean ⟨k, t₁⟩ ⟨k, t₂⟩ (fun h => hne (eq_of_heq (Sigma.mk.inj h).2)),
    fun k l hne t₁ t₂ => hG7_pw_clean ⟨k, t₁⟩ ⟨l, t₂⟩ (fun h => hne (congrArg Sigma.fst h)),
    fun k t => ?_,
    fun k t l hne => Disjoint.mono_left (hG7_sub ⟨k, t⟩)
      (Disjoint.union_left ((hFor k t l hne).mono_left subset_union_left)
        ((hRZ ⟨k, t⟩).mono_right ((subset_iUnion (fun l => (P1.T6₁ l).baseCarrier) l).trans subset_union_left))),
    fun k t l j₁ => Disjoint.mono_left (hG7_sub ⟨k, t⟩)
      (Disjoint.union_left ((hS k t l j₁).mono_left subset_union_left)
        ((hRZ ⟨k, t⟩).mono_right ((subset_iUnion (fun b : B => (S_clean b.1 b.2).closedCarrier) ⟨l, j₁⟩).trans subset_union_right))),
    fun k t x hx => by
      rcases hG7_sub ⟨k, t⟩ hx with hxB | hxR
      · exact hMix k t x (Or.inl hxB)
      · exact hRctrl ⟨k, t⟩ hxR⟩
  rw [disjoint_left]; rintro x ⟨hxC, hxnB⟩ hxBase
  rcases hG7_sub ⟨k, t⟩ hxC with hxB | hxR
  · exact disjoint_left.mp (hOwn k t) ⟨Or.inl hxB, hxnB⟩ hxBase
  · exact disjoint_left.mp (hRZ ⟨k, t⟩) hxR (Or.inl (mem_iUnion.mpr ⟨k, hxBase⟩))

set_option maxHeartbeats 1600000 in
/-- **Top-Down Rich Assembly Theorem for Prop. 18.1 Step 1 (`k = 3`)**:
Unconditionally discharges balanced `4 → 2` contraction, `collar_L_shrunk₁`, all four `T6₁_dual_*`
clearances, and `r₁`-free continuous `(-)`-side fills `F_cont` at `(1, 4)`! -/
theorem p1bStep3_p181s3_step1_of_rich_pieces
    (hP1 : P1BStep3P181S3_S1_Piece1Rich)
    (hP3 : P1BStep3P181S3_S1_ClearSrawRich)
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0
  obtain ⟨P1⟩ := hP1 ε P OG D H5 C1 hCol S0 P0
  obtain ⟨S_clean, hS_for, hS_cap7, hS_UA1, hS_Dpos3, hS_mix46⟩ := hP3 ε P OG D H5 C1 hCol S0 P0 P1
  obtain ⟨b_pos, G4_pos, hG4_col, hG4_pw, hG4_own, hG4_for, hG4_S, hG4_mix⟩ :=
    hP2 ε P OG D H5 C1 hCol S0 P0 P1 S_clean hS_for hS_cap7 hS_UA1 hS_Dpos3 hS_mix46
  obtain ⟨G7_pos, hG7_pw_same, hG7_pw_cross, hG7_own, hG7_for, hG7_S, hG7_mix⟩ :=
    s1_01_contract_disjoint_G4_to_G7_pos P1 S_clean hS_mix46 b_pos G4_pos
      hG4_col hG4_pw hG4_own hG4_for hG4_S hG4_mix
  have hCL_sub (k : OG.κ) :
      range (P1.T6₁ k).collar.collarMap ∪ (P1.T6₁ k).Φ '' (P1.T6₁ k).L ⊆
        range (C1.T6 k).collar.collarMap ∪ (C1.T6 k).Φ '' (C1.T6 k).L :=
    union_subset (P1.hCol_eq k ▸ subset_union_left) ((P1.hL_img_sub k).trans subset_union_right)
  have hUclean_disj_colL (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) :
      Disjoint (range (P1.T6₁ k).collar.collarMap ∪ (P1.T6₁ k).Φ '' (P1.T6₁ k).L) (P0.U_clean k i₁) := by
    refine Disjoint.mono_left (hCL_sub k) ((P0.U_clean_disj_r1_L_col k i₁).symm.mono ?_ subset_closure)
    rintro x (hxC | hxL); exact Or.inr hxC; exact Or.inl (image_mono subset_union_right hxL)
  have hColShrunk₁ : ∀ k (dec : SixLevelTowerDecomp (P1.T6₁ k).tower) (i₁ : dec.r₁.Outlet),
      Disjoint (range (P1.T6₁ k).collar.collarMap ∪ (P1.T6₁ k).Φ '' (P1.T6₁ k).L)
        ((P1.T6₁ k).Φ '' (dec.h₁ i₁).support) := by
    intro k dec i₁
    obtain ⟨hR, hH⟩ := step1_tower_attach_inj (dec.eq₁.symm.trans (P1.dec₁ k).eq₁)
    rw [hH i₁]
    refine Disjoint.mono_right (P1.h1_sub k (hR ▸ i₁)) (Disjoint.union_right ?_ (hUclean_disj_colL k _))
    exact Disjoint.mono_left (hCL_sub k) (hCol k (S0.dec k) _)
  have hDual_foreign : ∀ k l, k ≠ l → Disjoint (range (D.Q.dual k).framing) (P1.T6₁ l).baseCarrier := fun k l hne =>
    Disjoint.mono_right (P1.hbase_sub l) (Disjoint.union_right (C1.T6_dual_foreign_clear k l hne)
      (disjoint_iUnion_right.mpr fun i₁ => (P0.U_clean_disj_Qdual l i₁ k).symm.mono_right subset_closure))
  have hDual_collar : ∀ k, Disjoint (range (D.Q.dual k).framing) (range (P1.T6₁ k).collar.collarMap) := fun k => by
    rw [P1.hCol_eq k]; exact C1.T6_dual_collar_clear k
  have hDual_outside : ∀ k,
      Disjoint ((D.Q.dual k).framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range (D.Q.patch k)})
        ((P1.T6₁ k).Φ '' ((P1.T6₁ k).tower.support ∪ (P1.T6₁ k).L)) := fun k => by
    rw [disjoint_left]; intro x hxD hxT
    rcases P1.hbase_sub k (Or.inl hxT) with (hxOld | hxCol) | hxU
    · exact disjoint_left.mp (C1.T6_dual_outside_patch_clear k) hxD hxOld
    · exact disjoint_left.mp (C1.T6_dual_collar_clear k) (image_subset_range _ _ hxD) hxCol
    · rcases mem_iUnion.mp hxU with ⟨i₁, hi₁⟩
      exact disjoint_left.mp (P0.U_clean_disj_Qdual k i₁ k) (subset_closure hi₁) (image_subset_range _ _ hxD)
  have hDual_higher : ∀ k (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
      (P1.T6₁ k).tower = Tower.attach r₁ h₁ →
      ∀ i : r₁.Outlet, Disjoint (range (D.Q.dual k).framing) ((P1.T6₁ k).Φ '' (h₁ i).support) := by
    intro k r₁ h₁ hEq i
    obtain ⟨hR, hH⟩ := step1_tower_attach_inj (hEq.symm.trans (P1.dec₁ k).eq₁)
    rw [hH i]
    refine Disjoint.mono_right (P1.h1_sub k (hR ▸ i)) (Disjoint.union_right ?_
      ((P0.U_clean_disj_Qdual k _ k).symm.mono_right subset_closure))
    exact C1.T6_dual_higher_clear k (S0.dec k).r₁ (S0.dec k).h₁ (S0.dec k).eq₁ _
  have hFcont_ex : ∀ k (t : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = false}),
      ∃ F : C(ClosedD2, M),
        range F ⊆ P0.W_pi1_clean k ∧
        ∀ z : BoundaryS1, F (boundaryS1ToD2 z) =
          (P1.T6₁ k).Φ (((P1.T6₁ k).tower.terminalBoundary t.1).chart (complexToEuc2CLE_A8.symm z.1, 0)) := fun k t =>
    p1bStep3_exists_continuousFill_of_inessential
      (routeB_inessentialIn_disjoint_open_iUnion (P0.U_clean_open k)
        (fun _ _ hne => (P0.U_clean_pw k hne).mono subset_closure subset_closure) (P0.U_clean_iness k))
      (iUnion_subset (P0.U_clean_sub_W_pi1 k))
      (P1.T6₁ k).smooth.continuousOn ((P1.T6₁ k).tower.terminalBoundary t.1)
      (((P1.T6₁ k).tower.outlet_subset t.1).trans (subset_union_left.trans (P1.T6₁ k).base_sub))
      (P1.hminus_term_sub k t)
  choose F_cont hFcont_W hFcont_bdy using hFcont_ex
  exact ⟨{
    T6₁ := P1.T6₁, dec₁ := P1.dec₁, collar_L_shrunk₁ := hColShrunk₁
    T6₁_dual_foreign_clear := hDual_foreign, T6₁_dual_collar_clear := hDual_collar
    T6₁_dual_outside_patch_clear := hDual_outside, T6₁_dual_higher_clear := hDual_higher
    G7_pos := G7_pos, G7_pos_pw_same := hG7_pw_same, G7_pos_pw_cross := hG7_pw_cross
    G7_pos_open_own := hG7_own, G7_pos_foreign_base := hG7_for, G7_pos_mixed := hG7_mix
    S_clean := S_clean, S_clean_foreign_base := hS_for
    S_clean_disj_G7_pos := fun k i₁ l s => (hG7_S l s k i₁).symm
    S_clean_mixed := fun k i₁ x hx => p1bStep3_mixedChain_mono (by omega) (by omega) (hS_mix46 k i₁ x hx)
    F_cont := F_cont, F_cont_bdy := hFcont_bdy
    F_cont_obs := fun k t => (P0.W_pi1_clean_obs k).mono_left (hFcont_W k t)
    F_cont_disj_r1 := fun k t => by
      refine (P0.W_pi1_clean_disj_r1 k).mono (hFcont_W k t) ?_
      rintro y (⟨z, hzR | hzL, rfl⟩ | hyCol)
      · rcases hzR with hzI | ⟨h, _⟩
        · have hzI' : z ∈ (S0.dec k).r₁.surface.image := P1.hr1_eq k ▸ hzI
          exact Or.inl ⟨z, Or.inl (Or.inl hzI'), (P1.hΦ_eqOn_r1r2 k (Or.inl hzI')).symm⟩
        · cases h
      · rcases P1.hL_img_sub k ⟨z, hzL, rfl⟩ with ⟨w, hwL, hwEq⟩
        exact Or.inl ⟨w, Or.inr hwL, hwEq⟩
      · exact Or.inr (P1.hCol_eq k ▸ hyCol)
    F_cont_foreign_base := fun k t l hne =>
      (P0.W_pi1_clean_disj_foreign k l hne).mono (hFcont_W k t)
        ((P1.hbase_sub l).trans (union_subset_union_right _ (iUnion_mono fun _ => subset_closure)))
    F_cont_mixed := fun k t x hx => by
      rw [P1.hCol_eq k]; exact P0.W_pi1_clean_mixed k x (hFcont_W k t hx) }⟩

/-- **Top-Down Rich Assembly Theorem for Frozen `Poincare4DModern.Core.hP1B_v3` (`k = 3`)**! -/
theorem p1bStep3_p181s3_hP1B_v3_of_rich_pieces
    (hP1 : P1BStep3P181S3_S1_Piece1Rich)
    (hP3 : P1BStep3P181S3_S1_ClearSrawRich)
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_p181s3_hP1B_v3_of_step1_only (p1bStep3_p181s3_step1_of_rich_pieces hP1 hP3 hP2)

end RichStep1Assembly

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_p181s3_step1_of_rich_pieces
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_hP1B_v3_of_rich_pieces
