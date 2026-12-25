import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_03_Step1Assembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A2_ClearOneCap7Pos4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Unconditional Piece 3 (`P₃`) Closure & `k = 2` Step 1 Assembly
(`OAI_SwarmP1BDirect_Step3_Close3A_04A3_CloseP3AndAssemblyK2_4D`)

Drops BKKPR Proposition 18.1 Step 1 (`P1BStep3Prop181_Step1_Half1Height2AndR6Minus`) from
**`k = 3 → k = 2`** by unconditionally discharging Piece 3 (`S_raw → S_clean`) BEFORE height-4
tubing (`P₁ → [unconditional P₃_pre] → P₂ → [unconditional 4→2 contraction]`):

1. **`close3A_clear_Sraw_off_cap7Pos_uncond`**: given ANY `P1 : P1BStep3Step1Piece1V2Data C1 S0 P0`,
   clears EVERY `(P0.S_raw k i₁).Δ0` off ALL `(+)`-side Stage-7 caps `P1.cap7_pos`, ALL
   `(P1.T6₁ l).baseCarrier`, and ALL `closure (P1.U_A1 l j₁ j₂)` inside a precompact open
   `(4, 6)`-mixed-chain room `Ω_pre \ range M0.disc.framing` (preserving exact `b_m`,
   `Δ_open_disj_M`, `Δ_sign`, `Δ_fin`, `Δ_nt`, `Δ_bal = 0`, `Δ_obs`, and `(4, 6) ≤ (7, 24)`
   control diameter) by iterating `Close3A_04A2.close3A_clear_cap_off_handle_cap7Pos` over the
   finitely many hit `(+)`-side Stage-2 handles (with ZERO cascade thanks to compact `K_static`!).
2. **`close3A_contract_G4_to_G7_pos_avoid_Sclean`**: executes room-by-room balanced `4 → 2`
   contraction (`Close3A_01`) on `P₂_v2`'s `G4_pos` inside `R_room`, unconditionally preserving
   `Disjoint (S_clean k i₁).closedCarrier (G7_pos l s).grope.carrier`.
3. **`step3_prop181_step1_of_two_pieces`**: **`k = 2`** assembly
   `P1BStep3Step1Piece1V2_MinusR6AndDuals → P1BStep3Step1Piece2V2_PlusCapsToHeight4AvoidSclean →
   P1BStep3Prop181_Step1_Half1Height2AndR6Minus`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private step1_tower_attach_inj step1Stage12Body step1Stage12Body_sub_body
  step1Sub2_body_sub_G4 step1Sub2_openCaps_sub_G4 step1Sub2_bdy_sub_stage12
  step1Sub2_body_pw_same step1GraftHeight4Caps_body step1GraftHeight4Caps_caps_sub
  step1BuildOutletHeight2Grope from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_03_Step1Assembly4D

section CloseP3AndAssemblyK2

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-! ## Section 1 — Refined `k = 2` Geometric Pieces (`P₁_v2`, `P₂_v2`) -/

/-- **Piece 1 V2 Data (`P1BStep3Step1Piece1V2Data`)**:
Localized `(-)`-side Stage-6 replacement `T6₁` strictly inside `P0.U_clean` (matching
`UniEng_P181_04A0.p1bStep3_uniEng_replace_minus_stage6_with_Kextra` verbatim: preserving `collar`,
`r₁`, `r₂`, `Φ` on `r₁ ∪ r₂`, `Φ '' L ⊆ old Φ '' L`, `S_raw` patches/meridians/seams inside
`T6₁.Φ '' T6₁.W`, all `(+)`-side sub-tower images `Φ '' h₂⁺`, and all retagged `(+)`-side
Stage-7 caps `cap7_pos`), together with precompact clean open rooms `U_A1`, `U_A2` inside
`P0.U_clean \ T6₁.baseCarrier`, height-3 exterior `(+)`-duals `(F_pos3, D_pos3)` in `U_A1`, and
on-demand Stage-3 dual sphere factory `hDS_r3` inside `U_A2 ∪ T6₁.Φ '' T6₁.W`. -/
structure P1BStep3Step1Piece1V2Data
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (S0 : P1BStep3Stage0Data C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0) where
  T6₁ : ∀ k, P1BDirectRerootedSixLevel D H5.U k
  dec₁ : ∀ k, SixLevelTowerDecomp (T6₁ k).tower
  hL_img_sub : ∀ k, (T6₁ k).Φ '' (T6₁ k).L ⊆ (C1.T6 k).Φ '' (C1.T6 k).L
  hΦ_eqOn_r1r2 : ∀ k, EqOn (T6₁ k).Φ (C1.T6 k).Φ
    ((S0.dec k).r₁.surface.image ∪ ⋃ i₁, ((S0.dec k).r₂ i₁).surface.image)
  hSR_in_W : ∀ k (i₁ : (S0.dec k).r₁.Outlet),
    range (P0.S_raw k i₁).F_patch.framing ∪ range (P0.S_raw k i₁).M0.disc.framing ∪
      closure (P0.S_raw k i₁).V_seam ⊆ (T6₁ k).Φ '' (T6₁ k).W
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
  -- Preserved `(+)`-side sub-tower images and retagged `S0.cap7_gp⁺`:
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
  -- Precompact clean dual rooms `U_A1`, `U_A2` inside `P0.U_clean \ T6₁.baseCarrier`:
  U_A1 : ∀ k (i₁ : (dec₁ k).r₁.Outlet),
    {i₂ : ((dec₁ k).r₂ i₁).Outlet // (dec₁ k).isPlus2 i₂ = true} → Set M
  U_A2 : ∀ k (i₁ : (dec₁ k).r₁.Outlet),
    {i₂ : ((dec₁ k).r₂ i₁).Outlet // (dec₁ k).isPlus2 i₂ = true} → Set M
  hUA1_open : ∀ k i₁ i₂, IsOpen (U_A1 k i₁ i₂)
  hUA2_open : ∀ k i₁ i₂, IsOpen (U_A2 k i₁ i₂)
  hUA1_cpt : ∀ k i₁ i₂, IsCompact (closure (U_A1 k i₁ i₂))
  hUA2_cpt : ∀ k i₁ i₂, IsCompact (closure (U_A2 k i₁ i₂))
  hUA1_cl_sub : ∀ k i₁ i₂, closure (U_A1 k i₁ i₂) ⊆ P0.U_clean k (hr1_eq k ▸ i₁) \ (T6₁ k).baseCarrier
  hUA2_cl_sub : ∀ k i₁ i₂, closure (U_A2 k i₁ i₂) ⊆ P0.U_clean k (hr1_eq k ▸ i₁) \ (T6₁ k).baseCarrier
  hUA1_cl_disj_UA2_cl : ∀ k i₁ i₂ k' i₁' i₂', Disjoint (closure (U_A1 k i₁ i₂)) (closure (U_A2 k' i₁' i₂'))
  hUA1_cl_pw : ∀ k i₁, Pairwise fun i₂ i₂' => Disjoint (closure (U_A1 k i₁ i₂)) (closure (U_A1 k i₁ i₂'))
  hUA2_cl_pw : ∀ k i₁, Pairwise fun i₂ i₂' => Disjoint (closure (U_A2 k i₁ i₂)) (closure (U_A2 k i₁ i₂'))
  -- Height-3 exterior `(+)`-duals in `U_A1` & Stage-3 dual-sphere factory in `U_A2`:
  b_pos3 : ∀ k (i₁ : (dec₁ k).r₁.Outlet),
    {i₂ : ((dec₁ k).r₂ i₁).Outlet // (dec₁ k).isPlus2 i₂ = true} → FramedDiskBoundary M OG.obstacleWExt
  F_pos3 : ∀ k i₁ i₂, SmoothModelGrope4D (b_pos3 k i₁ i₂) 3
  D_pos3 : ∀ k i₁ i₂, SmoothCap4D (b_pos3 k i₁ i₂)
  hFpos3_sub : ∀ k i₁ i₂, (F_pos3 k i₁ i₂).carrier ⊆ U_A1 k i₁ i₂
  hDpos3_sub : ∀ k i₁ i₂, range (D_pos3 k i₁ i₂).disc.framing ⊆ U_A1 k i₁ i₂ ∪ (T6₁ k).Φ '' (T6₁ k).W
  hDS_r3 : ∀ k (i₁ : (dec₁ k).r₁.Outlet)
    (i₂ : {i₂ : ((dec₁ k).r₂ i₁).Outlet // (dec₁ k).isPlus2 i₂ = true})
    (K_avoid : Set M),
    IsClosed K_avoid →
    Disjoint K_avoid (U_A2 k i₁ i₂) →
    (K_avoid ∩ (T6₁ k).Φ '' (((dec₁ k).r₃ i₁ i₂.1).surface.parametrization ''
      ((dec₁ k).r₃ i₁ i₂.1).surface.sites.regularInterior)).Finite →
    ∀ N : ℕ,
      Nonempty (P1BStep3SurfaceDualSpheres P.orient OG.obstacleWExt
        ((dec₁ k).r₃ i₁ i₂.1).surface (T6₁ k).Φ (U_A2 k i₁ i₂ ∪ (T6₁ k).Φ '' (T6₁ k).W) K_avoid N)

/-- **Piece 2 V2 Data (`P1BStep3Step1Piece2V2Data`)**:
Given ALREADY-BUILT `S_clean` (disjoint from ALL `P1.cap7_pos`, ALL `(P1.T6₁ l).baseCarrier`, and
ALL `closure (P1.U_A1)`), builds globally pairwise body-disjoint height-4 `(+)`-side gropes
`G4_pos` at `(3, 10)` and isolated open rooms `R_room` avoiding every `(S_clean l j₁).closedCarrier`! -/
structure P1BStep3Step1Piece2V2Data
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (S0 : P1BStep3Stage0Data C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0)
    (P1 : P1BStep3Step1Piece1V2Data C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁) where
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
  hBody_disj_Sclean : ∀ k t l j₁,
    Disjoint (G4_pos k t).bodyCarrier (S_clean l j₁).closedCarrier
  hBody_mixed : ∀ k t, ∀ x ∈ (G4_pos k t).bodyCarrier,
    P1BStep3MixedChain r ε 3 10 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)
  -- Globally pairwise-disjoint isolated open rooms housing all Stage-(3,4) height-2 sub-gropes:
  RoomIdx : Type
  R_room : RoomIdx → Set M
  hR_open : ∀ ρ, IsOpen (R_room ρ)
  hR_obs : ∀ ρ, Disjoint (R_room ρ) OG.obstacleWExt
  hR_pw : Pairwise fun ρ₁ ρ₂ => Disjoint (R_room ρ₁) (R_room ρ₂)
  hR_disj_base : ∀ ρ l, Disjoint (R_room ρ) (P1.T6₁ l).baseCarrier
  hR_disj_Sclean : ∀ ρ l j₁, Disjoint (R_room ρ) (S_clean l j₁).closedCarrier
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

/-- **Named Piece 1 V2 (`P₁_v2`)**. -/
def P1BStep3Step1Piece1V2_MinusR6AndDuals : Prop :=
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
    Nonempty (P1BStep3Step1Piece1V2Data C1 S0 P0)

/-- **Named Piece 2 V2 (`P₂_v2`)**: builds height-4 `G4_pos` and isolated rooms `R_room` avoiding
the ALREADY-CONSTRUCTED locally-finite closed `S_clean` family (disjoint from all `cap7_pos`, all
`T6₁.baseCarrier`, and all `closure U_A1`)! -/
def P1BStep3Step1Piece2V2_PlusCapsToHeight4AvoidSclean : Prop :=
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
    (P1 : P1BStep3Step1Piece1V2Data C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁),
    (∀ k i₁ l, k ≠ l → Disjoint (S_clean k i₁).closedCarrier (P1.T6₁ l).baseCarrier) →
    (∀ k i₁ l t, Disjoint (S_clean k i₁).closedCarrier (range (P1.cap7_pos l t).disc.disc.core)) →
    (∀ k i₁ l j₁ j₂, Disjoint (S_clean k i₁).closedCarrier (closure (P1.U_A1 l j₁ j₂))) →
    (∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) →
    Nonempty (P1BStep3Step1Piece2V2Data C1 S0 P0 P1 S_clean)

/-! ## Section 2 — Helper Lemmas for Precompact Rooms & `U_dual` Restriction -/

private lemma close3A_eqRec_ne {α : Type*} {Q : α → Type*} {a b : α} (h : a = b)
    {x y : Q a} (hne : x ≠ y) : (h ▸ x) ≠ (h ▸ y) := by cases h; exact hne

omit [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma close3A_dep_room_disj {α β : Type*} (f : α → β)
    (F : ∀ b : β, {a : α // f a = b} → Set M)
    (hPw : ∀ b, Pairwise fun x y : {a : α // f a = b} => Disjoint (F b x) (F b y))
    {a₁ a₂ : α} (hne : a₁ ≠ a₂) {b₁ b₂ : β} (hb₁ : f a₁ = b₁) (hb₂ : f a₂ = b₂) (hEq : b₁ = b₂) :
    Disjoint (F b₁ ⟨a₁, hb₁⟩) (F b₂ ⟨a₂, hb₂⟩) := by
  subst hEq
  exact hPw b₁ (fun h => hne (congrArg Subtype.val h))

private lemma close3A_t6_collar_disj_foreign_H5U
    {l l₀ : OG.κ} (T6l : P1BDirectRerootedSixLevel D H5.U l) (hne : l ≠ l₀) :
    Disjoint (range T6l.collar.collarMap) (H5.U l₀) := by
  refine Set.disjoint_left.mpr fun x hxCol hxU0 => ?_
  have hxSt1 : x ∈ (H5.G5 l).stage.toThickened.thickening := by
    rw [H5.stage1_eq l]; exact T6l.collar_sub_stage1 hxCol
  have hxCar : x ∈ (H5.G5 l).carrier :=
    Or.inl (subset_union_left.trans subset_union_left <| hxSt1)
  by_cases hB : x ∈ range (OG.b_W l).map
  · rcases hB with ⟨p, rfl⟩
    let q : outerCollarAnnulus :=
      ⟨(⟨(1 / 2 : ℝ) • (p.1.1 : Euc2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
            mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2), by
        change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc2)‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
        norm_num⟩
    have hq_mem : (OG.b_W l).map p ∈ OG.obstacleWExt := Or.inr (mem_iUnion.mpr ⟨l, ⟨q, by
      change (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc2)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
      norm_num, (OG.outerCollar l).seam_eq p⟩⟩)
    exact H5.U_sub_ext l₀ hxU0 hq_mem
  · exact Set.disjoint_left.mp (H5.U_pw hne) (H5.carrier_sdiff_sub l ⟨hxCar, hB⟩) hxU0

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma close3A_exists_precompact_open
    {K_c U_o : Set M} (hK_cpt : IsCompact K_c) (hU_open : IsOpen U_o) (hKU : K_c ⊆ U_o) :
    ∃ Ω : Set M, IsOpen Ω ∧ K_c ⊆ Ω ∧ IsCompact (closure Ω) ∧ closure Ω ⊆ U_o := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hpt : ∀ x ∈ K_c, ∃ Vx : Set M, IsOpen Vx ∧ x ∈ Vx ∧ IsCompact (closure Vx) ∧ closure Vx ⊆ U_o := by
    intro x hx
    obtain ⟨Kx, hKx_cpt, hKx_int, hKx_U⟩ := exists_compact_subset hU_open (hKU hx)
    refine ⟨interior Kx, isOpen_interior, hKx_int,
      hKx_cpt.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hKx_cpt.isClosed),
      (closure_minimal interior_subset hKx_cpt.isClosed).trans hKx_U⟩
  choose Vx hVx_o hVx_mem hVx_cpt hVx_U using hpt
  obtain ⟨F, hF_cov⟩ := hK_cpt.elim_finite_subcover (fun x : K_c => Vx x.1 x.2)
    (fun x => hVx_o x.1 x.2) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hVx_mem x hx⟩)
  have hcl : closure (⋃ x ∈ F, Vx x.1 x.2) ⊆ ⋃ x ∈ F, closure (Vx x.1 x.2) :=
    closure_minimal (iUnion₂_mono fun _ _ => subset_closure)
      (F.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure)
  exact ⟨⋃ x ∈ F, Vx x.1 x.2, isOpen_biUnion fun x _ => hVx_o x.1 x.2, hF_cov,
    (F.finite_toSet.isCompact_biUnion fun x _ => hVx_cpt x.1 x.2).of_isClosed_subset isClosed_closure hcl,
    hcl.trans (iUnion₂_subset fun x _ => hVx_U x.1 x.2)⟩

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma close3A_locallyFinite_finite_inter_compact
    {ι' : Type*} {f : ι' → Set M} (hf : LocallyFinite f) {K_c : Set M} (hK_cpt : IsCompact K_c) :
    {i : ι' | (f i ∩ K_c).Nonempty}.Finite := by
  have hpt : ∀ x ∈ K_c, ∃ Vx : Set M, IsOpen Vx ∧ x ∈ Vx ∧ {i : ι' | (f i ∩ Vx).Nonempty}.Finite := by
    intro x _
    obtain ⟨U, hUx, hfin⟩ := hf x
    obtain ⟨V, hVU, hVo, hxV⟩ := _root_.mem_nhds_iff.mp hUx
    exact ⟨V, hVo, hxV, hfin.subset fun i ⟨y, hyf, hyV⟩ => ⟨y, hyf, hVU hyV⟩⟩
  choose Vx hVx_o hVx_mem hVx_fin using hpt
  obtain ⟨F, hF_cov⟩ := hK_cpt.elim_finite_subcover (fun x : K_c => Vx x.1 x.2)
    (fun x => hVx_o x.1 x.2) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hVx_mem x hx⟩)
  refine (F.finite_toSet.biUnion fun x _ => hVx_fin x.1 x.2).subset ?_
  rintro i ⟨y, hyf, hyK⟩
  obtain ⟨x, hxF, hyV⟩ := mem_iUnion₂.mp (hF_cov hyK)
  exact mem_biUnion hxF ⟨y, hyf, hyV⟩

omit [SecondCountableTopology M] in
private def close3A_surfaceDualSpheres_mono_Udual
    {K_obs : Set M} {S : FramedSurface} {Φ_emb : complexTwoSpace → M}
    {U₁ U₂ K₁ K₂ : Set M} {N : ℕ}
    (DS : P1BStep3SurfaceDualSpheres P.orient K_obs S Φ_emb U₁ K₁ N)
    (hSub : U₁ \ K₁ ⊆ U₂ \ K₂) :
    P1BStep3SurfaceDualSpheres P.orient K_obs S Φ_emb U₂ K₂ N where
  b_F := DS.b_F
  F_patch := DS.F_patch
  z_patch := DS.z_patch
  b_m := DS.b_m
  Δ0 := DS.Δ0
  M0 := DS.M0
  V_seam := DS.V_seam
  x_end := DS.x_end
  F_inj := DS.F_inj
  F_bij := DS.F_bij
  F_range_sub := DS.F_range_sub.trans hSub
  F_off_core_disj_S := DS.F_off_core_disj_S
  z_cont := DS.z_cont
  z_inj := DS.z_inj
  z_open_img := DS.z_open_img
  z_props := DS.z_props
  F_transv_of_plane := DS.F_transv_of_plane
  sp_sub := fun q => (DS.sp_sub q).trans hSub
  V_seam_props := DS.V_seam_props
  sp_pw := DS.sp_pw
  M0_inj := DS.M0_inj
  Δ_open_disj_M := DS.Δ_open_disj_M
  Δ_sign := DS.Δ_sign
  Δ_fin := DS.Δ_fin
  Δ_nt := DS.Δ_nt
  Δ_bal := DS.Δ_bal
  Δ_V_disj_S := DS.Δ_V_disj_S
  M_col_disj_S := DS.M_col_disj_S
  M_core_S_only := DS.M_core_S_only
  x_end_open := DS.x_end_open
  x_end_inj := DS.x_end_inj
  M_hit_eq := DS.M_hit_eq
  M_hit_transv := DS.M_hit_transv
  M_hit_uniq := DS.M_hit_uniq

/-! ## Section 3 — Unconditional `P₃` Closure (`S_raw → S_clean` Off All `cap7_pos`, Bases & `U_A1`) -/

set_option maxHeartbeats 3200000 in
/-- **Unconditional Stage-2 Dual-Sphere Clearing (`close3A_clear_Sraw_off_cap7Pos_uncond`)**:
Clears every `(P0.S_raw k i₁).Δ0` off ALL `(+)`-side Stage-7 caps `P1.cap7_pos l t`, ALL
`(P1.T6₁ l).baseCarrier`, and ALL `closure (P1.U_A1 l j₁ j₂)` within `(4, 6) ≤ (7, 24)` around
`anchor(k)`, unconditionally discharging Piece 3 of Proposition 18.1 Step 1! -/
theorem close3A_clear_Sraw_off_cap7Pos_uncond
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (hCol : P1BStep3CollarAndLShrunk C1)
    {S0 : P1BStep3Stage0Data C1}
    {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3Step1Piece1V2Data C1 S0 P0) :
    ∃ S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁,
      (∀ k i₁ l, k ≠ l → Disjoint (S_clean k i₁).closedCarrier (P1.T6₁ l).baseCarrier) ∧
      (∀ k i₁ l t, Disjoint (S_clean k i₁).closedCarrier (range (P1.cap7_pos l t).disc.disc.core)) ∧
      (∀ k i₁ l j₁ j₂, Disjoint (S_clean k i₁).closedCarrier (closure (P1.U_A1 l j₁ j₂))) ∧
      (∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
        P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  -- Step A: Basic global properties of `P1.T6₁`, `P1.cap7_pos`, `P1.U_A1`, `P1.U_A2` + local finiteness.
  have hColShrunk₁ : ∀ l (i₁ : (P1.dec₁ l).r₁.Outlet),
      Disjoint (range (P1.T6₁ l).collar.collarMap ∪ (P1.T6₁ l).Φ '' (P1.T6₁ l).L)
        ((P1.T6₁ l).Φ '' ((P1.dec₁ l).h₁ i₁).support) := fun l i₁ => by
    have hCL_sub : range (P1.T6₁ l).collar.collarMap ∪ (P1.T6₁ l).Φ '' (P1.T6₁ l).L ⊆
        range (C1.T6 l).collar.collarMap ∪ (C1.T6 l).Φ '' (C1.T6 l).L :=
      union_subset (P1.hCol_eq l ▸ subset_union_left) ((P1.hL_img_sub l).trans subset_union_right)
    refine Disjoint.mono hCL_sub (P1.h1_sub l i₁) (Disjoint.union_right
      (hCol l (S0.dec l) (P1.hr1_eq l ▸ i₁)) ?_)
    refine (P0.U_clean_disj_r1_L_col l (P1.hr1_eq l ▸ i₁)).symm.mono ?_ subset_closure
    rintro x (hxC | hxL); exact Or.inr hxC; exact Or.inl (image_mono subset_union_right hxL)
  have hCap7_mixed : ∀ l (t : {t : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal t = true}),
      ∀ x ∈ range (P1.cap7_pos l t).disc.disc.core,
        P1BStep3MixedChain r ε 1 1 x ((P1.T6₁ l).collar.collarMap p1bStep3_t6_anchorCollarPt) := by
    intro l t x hx
    let z1 : BoundaryS1 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp⟩
    let y_bdy : M := (P1.cap7_pos l t).disc.disc.core (boundaryS1ToD2 z1)
    have hx_fr : x ∈ range (S0.cap7_gp l (P1.ePlusTerm l t).1).disc.disc.framing :=
      P1.hcap7_pos_fr l t ▸ (P1.cap7_pos l t).disc.disc.range_core_subset hx
    have hyb_fr : y_bdy ∈ range (S0.cap7_gp l (P1.ePlusTerm l t).1).disc.disc.framing :=
      P1.hcap7_pos_fr l t ▸ (P1.cap7_pos l t).disc.disc.range_core_subset (mem_range_self _)
    have hyb_U : y_bdy ∈ H5.U l := by
      have hmem : y_bdy ∈ (P1.T6₁ l).Φ '' ((P1.T6₁ l).tower.terminalBoundary t.1).support := by
        rw [← p1bStep3_outletDisk_core_bdy_eq (P1.cap7_pos l t)]
        exact ⟨boundaryS1ToD2 z1, by simp [boundaryS1ToD2, z1, EuclideanSpace.norm_eq], rfl⟩
      rcases hmem with ⟨z, hz, hzEq⟩
      rw [← hzEq]
      exact (P1.T6₁ l).image_sub ⟨z, (P1.T6₁ l).base_sub (Or.inl ((P1.T6₁ l).tower.outlet_subset t.1 hz)), rfl⟩
    exact p1bStep3_mixedChain_trans
      (p1bStep3_mixedChain_singleEps
        (S0.cap7_small l (P1.ePlusTerm l t).1 x hx_fr y_bdy hyb_fr)
        (S0.cap7_small l (P1.ePlusTerm l t).1 y_bdy hyb_fr x hx_fr))
      (p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ l) hyb_U)
  have hCap7_open_own : ∀ l (t : {t : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal t = true})
      (u : Euc2), ‖u‖ < 1 → (P1.cap7_pos l t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P1.T6₁ l).baseCarrier := by
    intro l t u hu hB
    let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu.le⟩
    have hcore : (P1.cap7_pos l t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) =
        (P1.cap7_pos l t).disc.disc.core uD :=
      (P1.cap7_pos l t).disc.disc.extMap_eq (uD, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hcore, P1.hcap7_pos_core l t uD] at hB
    rcases P1.hbase_sub l hB with hOld | hU
    · exact disjoint_left.mp (S0.cap7_open_base l (P1.ePlusTerm l t).1 l)
        ⟨(uD, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu, rfl⟩ hOld
    · rcases mem_iUnion.mp hU with ⟨i₁', hi₁'⟩
      exact disjoint_left.mp (P0.U_clean_disj_own_plus_cap7 l i₁' (P1.ePlusTerm l t).1 (P1.ePlusTerm l t).2)
        (subset_closure hi₁') (mem_range_self uD)
  have hCap7_foreign_base : ∀ l t l', l ≠ l' →
      Disjoint (range (P1.cap7_pos l t).disc.disc.core) (P1.T6₁ l').baseCarrier := fun l t l' hne => by
    have hEq : range (P1.cap7_pos l t).disc.disc.core = range (S0.cap7_gp l (P1.ePlusTerm l t).1).disc.disc.core := by
      ext y; simp [P1.hcap7_pos_core l t]
    rw [hEq]
    refine Disjoint.mono_right (P1.hbase_sub l') (Disjoint.union_right
      ((S0.cap7_foreign_base l (P1.ePlusTerm l t).1 l' hne).mono_left (S0.cap7_gp l _).disc.disc.range_core_subset)
      (disjoint_iUnion_right.mpr fun j₁ =>
        (P0.U_clean_disj_for_cap7 l' j₁ l hne.symm (P1.ePlusTerm l t).1).symm.mono_right subset_closure))
  have hCap7_obs : ∀ l t, Disjoint (range (P1.cap7_pos l t).disc.disc.core) OG.obstacleWExt := fun l t =>
    (P1.cap7_pos l t).disc.disc.disjoint_K.mono_left (P1.cap7_pos l t).disc.disc.range_core_subset
  -- Locally finite families:
  let PlusHdl := Σ l : OG.κ, Σ i₁ : (P1.dec₁ l).r₁.Outlet,
    {i₂ : ((P1.dec₁ l).r₂ i₁).Outlet // (P1.dec₁ l).isPlus2 i₂ = true}
  let PlusTermIdx := Σ l : OG.κ, {t : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal t = true}
  have hLF_cap7 : LocallyFinite (fun a : PlusTermIdx => range (P1.cap7_pos a.1 a.2).disc.disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (by omega) (by omega)
      (fun l t => range (P1.cap7_pos l t).disc.disc.core) hCap7_mixed
  have hLF_base : LocallyFinite (fun l : OG.κ => (P1.T6₁ l).baseCarrier) :=
    p1bStep3_mixedRad_locallyFinite P1.T6₁ (by omega) (by omega)
      (fun l => (P1.T6₁ l).baseCarrier) (fun l x hx => p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ l) hx)
  have hLF_UA1 : LocallyFinite (fun h : PlusHdl => closure (P1.U_A1 h.1 h.2.1 h.2.2)) := by
    have h1 := p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁
      (I := fun l => Σ i₁ : (P1.dec₁ l).r₁.Outlet, {i₂ : ((P1.dec₁ l).r₂ i₁).Outlet // (P1.dec₁ l).isPlus2 i₂ = true})
      (by omega) (by omega) (fun l p => closure (P1.U_A1 l p.1 p.2))
      (fun l p x hx => p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ l)
        (P0.U_clean_cl_sub_H5U l (P1.hr1_eq l ▸ p.1) (subset_closure (P1.hUA1_cl_sub l p.1 p.2 hx).1)))
    exact h1
  -- Helper: handle of any `(+)`-terminal `t` of `T6₁ l` is a `(+)`-handle!
  let termHandle (l : OG.κ) (t : {t : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal t = true}) : PlusHdl :=
    ⟨l, ((P1.dec₁ l).terminalToSigma t.1).1.1,
      ⟨((P1.dec₁ l).terminalToSigma t.1).1.2.1, t.2⟩⟩
  -- Step B: Clear each `(k, i₁)` independently!
  have hClean_one : ∀ (k : OG.κ) (i₁ : (P1.dec₁ k).r₁.Outlet),
      ∃ Δ0_clean : SmoothCap4D (P0.S_raw k (P1.hr1_eq k ▸ i₁)).b_m,
        Disjoint (Δ0_clean.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          ((P0.S_raw k (P1.hr1_eq k ▸ i₁)).M0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
        (∀ x y : ClosedD2, x ≠ y → Δ0_clean.disc.core x = Δ0_clean.disc.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D Δ0_clean.disc)
            (discCoreMap4D Δ0_clean.disc) x.1 y.1 ≠ 0) ∧
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Δ0_clean.disc.core p.1 = Δ0_clean.disc.core p.2}.Finite ∧
        (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
          Δ0_clean.disc.core x = Δ0_clean.disc.core y → Δ0_clean.disc.core x ≠ Δ0_clean.disc.core z) ∧
        discSelfInterSignSum P.orient Δ0_clean.disc = 0 ∧
        Disjoint (range Δ0_clean.disc.framing) OG.obstacleWExt ∧
        (∀ l, Disjoint (range Δ0_clean.disc.framing) (P1.T6₁ l).baseCarrier) ∧
        (∀ l t, Disjoint (range Δ0_clean.disc.framing) (range (P1.cap7_pos l t).disc.disc.core)) ∧
        (∀ l j₁ j₂, Disjoint (range Δ0_clean.disc.framing) (closure (P1.U_A1 l j₁ j₂))) ∧
        (∀ x ∈ range Δ0_clean.disc.framing,
          P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
    intro k i₁
    let i₁' : (S0.dec k).r₁.Outlet := P1.hr1_eq k ▸ i₁
    let SR := P0.S_raw k i₁'
    let anchor_k : M := (P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt
    have hSR_mixed : ∀ x ∈ SR.closedCarrier, P1BStep3MixedChain r ε 1 4 x anchor_k := fun x hx => by
      dsimp only [anchor_k]; rw [P1.hCol_eq k]; exact P0.S_raw_mixed k i₁' x hx
    have hΔ0_fr_sub_SR : range SR.Δ0.disc.framing ⊆ SR.closedCarrier :=
      subset_union_left.trans (subset_union_left.trans subset_union_left)
    have hM0_fr_sub_MVF : range SR.M0.disc.framing ⊆ SR.mvfClosedCarrier :=
      subset_union_left.trans subset_union_left
    have hMVF_sub_SR : SR.mvfClosedCarrier ⊆ SR.closedCarrier := by
      rintro x ((hM | hV) | hF)
      · exact Or.inl (Or.inl (Or.inr hM))
      · exact Or.inl (Or.inr hV)
      · exact Or.inr hF
    have hbm_sub_MVF : range SR.b_m.map ⊆ SR.mvfClosedCarrier :=
      SR.V_seam_bdy.trans (subset_closure.trans (subset_union_right.trans subset_union_left))
    have hMVF_disj_cap7 : ∀ l t, Disjoint SR.mvfClosedCarrier (range (P1.cap7_pos l t).disc.disc.core) := fun l t => by
      have hEq : range (P1.cap7_pos l t).disc.disc.core = range (S0.cap7_gp l (P1.ePlusTerm l t).1).disc.disc.core := by
        ext y; simp [P1.hcap7_pos_core l t]
      rw [hEq]; exact P0.S_raw_MVF_disj_cap7 k i₁' l (P1.ePlusTerm l t).1
    have hMVF_disj_h2 : ∀ h : PlusHdl, Disjoint SR.mvfClosedCarrier ((P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support) := by
      intro h
      rcases h with ⟨l, j₁, j₂⟩; dsimp only
      rw [P1.hPlus_h2_img_eq l j₁ j₂.1 j₂.2]
      by_cases hkl : l = k
      · subst hkl; exact P0.S_raw_MVF_disj_h2 l i₁' _ _
      · refine ((P0.S_raw_foreign_base k i₁' l (Ne.symm hkl)).mono_left hMVF_sub_SR).mono_right ?_
        rintro _ ⟨z, hz, rfl⟩
        have hz1 : z ∈ ((S0.dec l).h₁ (P1.hr1_eq l ▸ j₁)).support := by
          rw [(S0.dec l).eq₂ (P1.hr1_eq l ▸ j₁)]
          exact Tower.child_subset ((S0.dec l).h₂ (P1.hr1_eq l ▸ j₁)) (P1.hr2_eq l j₁ ▸ j₂.1) hz
        have hzT : z ∈ (C1.T6 l).tower.support := by
          rw [(S0.dec l).eq₁]
          exact Tower.child_subset (S0.dec l).h₁ (P1.hr1_eq l ▸ j₁) hz1
        exact Or.inl ⟨z, Or.inl hzT, rfl⟩
    have hΔ0_disj_base_all : ∀ l : OG.κ, Disjoint (range SR.Δ0.disc.framing) (P1.T6₁ l).baseCarrier := fun l => by
      refine Disjoint.mono_right (P1.hbase_sub l) (Disjoint.union_right ?_
        (disjoint_iUnion_right.mpr fun j₁ =>
          (P0.U_clean_disj_Sraw l j₁ k i₁').symm.mono hΔ0_fr_sub_SR subset_closure))
      by_cases hkl : l = k
      · subst hkl; exact SR.Δ_clV_disj_base.mono_left subset_union_left
      · exact (P0.S_raw_foreign_base k i₁' l (Ne.symm hkl)).mono_left hΔ0_fr_sub_SR
    have hSR_disj_UA1 : ∀ h : PlusHdl, Disjoint SR.closedCarrier (closure (P1.U_A1 h.1 h.2.1 h.2.2)) := fun h =>
      (P0.U_clean_disj_Sraw h.1 (P1.hr1_eq h.1 ▸ h.2.1) k i₁').symm.mono_right
        ((P1.hUA1_cl_sub h.1 h.2.1 h.2.2).trans (sdiff_subset.trans subset_closure))
    have hSR_disj_UA2 : ∀ h : PlusHdl, Disjoint SR.closedCarrier (closure (P1.U_A2 h.1 h.2.1 h.2.2)) := fun h =>
      (P0.U_clean_disj_Sraw h.1 (P1.hr1_eq h.1 ▸ h.2.1) k i₁').symm.mono_right
        ((P1.hUA2_cl_sub h.1 h.2.1 h.2.2).trans (sdiff_subset.trans subset_closure))
    have hΔ0_gen : P1BStep2GenericCap P.orient SR.Δ0 :=
      { dp_open := fun u hu v hv hne hEq => by
          have hcore : SR.Δ0.disc.core ⟨u, hu⟩ = SR.Δ0.disc.core ⟨v, hv⟩ := by
            rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]
          have hnot1 : ∀ a (ha : a ∈ ClosedD2) b (hb : b ∈ ClosedD2), a ≠ b →
              SR.Δ0.disc.core ⟨a, ha⟩ = SR.Δ0.disc.core ⟨b, hb⟩ → ‖a‖ < 1 := by
            intro a ha b hb hab hEq'
            refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp ha) fun ha1 => ?_
            let pa : attachingRegion := ⟨(⟨a, ha⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr ha1⟩
            have hba : SR.Δ0.disc.core ⟨a, ha⟩ = SR.b_m.map pa := SR.Δ0.disc.agrees_boundary pa
            by_cases hb1 : ‖b‖ < 1
            · exact disjoint_left.mp SR.Δ0.open_disj_bdy
                ⟨(⟨b, hb⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hb1, rfl⟩
                ⟨pa, (hEq'.symm.trans hba).symm⟩
            · have hb_eq1 : ‖b‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hb) (not_lt.mp hb1)
              let pb : attachingRegion := ⟨(⟨b, hb⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hb_eq1⟩
              have hpa_pb := SR.b_m.isEmbedding.injective (hba.symm.trans (hEq'.trans (SR.Δ0.disc.agrees_boundary pb)))
              exact hab (congrArg (fun q : attachingRegion => (q.1.1 : Euc2)) hpa_pb)
          exact ⟨hnot1 u hu v hv hne hcore, hnot1 v hv u hu hne.symm hcore.symm⟩
        transverse := fun u hu v hv hne hEq =>
          (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp
            (SR.Δ_sign ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Subtype.val h))
              (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]))
        no_triple := fun u hu v hv w hw h12 h13 => by
          by_contra hnot; push Not at hnot
          exact SR.Δ_nt ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
            (fun h => hnot.1 (congrArg Subtype.val h))
            (fun h => hnot.2.1 (congrArg Subtype.val h))
            (fun h => hnot.2.2 (congrArg Subtype.val h))
            (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])
            (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])
        dp_fin := SR.Δ_fin }
    -- Finite set of hit `(+)`-terminals and their `(+)`-handles `H_hit`!
    have hHitTerm_fin : {a : PlusTermIdx |
        (range (P1.cap7_pos a.1 a.2).disc.disc.core ∩ range SR.Δ0.disc.framing).Nonempty}.Finite :=
      close3A_locallyFinite_finite_inter_compact hLF_cap7 (isCompact_range SR.Δ0.disc.framing.continuous)
    let H_hit_set : Set PlusHdl := (fun a : PlusTermIdx => termHandle a.1 a.2) ''
      {a : PlusTermIdx | (range (P1.cap7_pos a.1 a.2).disc.disc.core ∩ range SR.Δ0.disc.framing).Nonempty}
    have hHhit_fin : H_hit_set.Finite := hHitTerm_fin.image _
    let H_hit : Finset PlusHdl := hHhit_fin.toFinset
    -- Every `h ∈ H_hit` has `anchor(h.1)` within `(2, 5)` of `anchor_k`, so `h₂(h) ∪ cl(U_A2 h) ∪ cap7(h)` lies in `(3, 6)`!
    have hHhit_anchor : ∀ h ∈ H_hit,
        P1BStep3MixedChain r ε 2 5
          ((P1.T6₁ h.1).collar.collarMap p1bStep3_t6_anchorCollarPt) anchor_k := by
      intro h hh
      obtain ⟨⟨l, t⟩, ⟨x, hxC, hxΔ⟩, rfl⟩ := hHhit_fin.mem_toFinset.mp hh
      have h1 := p1bStep3_mixedChain_symm (hCap7_mixed l t x hxC)
      have h2 := hSR_mixed x (hΔ0_fr_sub_SR hxΔ)
      simpa using p1bStep3_mixedChain_trans h1 h2
    -- Compact envelope `K_env ⊆ Ω_46 := {x | MixedChain 4 6 x anchor_k} ∩ OG.obstacleWExtᶜ`!
    let K_hdl_caps (h : PlusHdl) : Set M :=
      ⋃ (t : {t : (P1.T6₁ h.1).tower.Terminal // (P1.dec₁ h.1).isPlusTerminal t = true})
        (_ : termHandle h.1 t = h), range (P1.cap7_pos h.1 t).disc.disc.core
    have hKhdl_caps_cpt (h : PlusHdl) : IsCompact (K_hdl_caps h) :=
      isCompact_iUnion fun t => isCompact_iUnion fun _ => isCompact_range (P1.cap7_pos h.1 t).disc.disc.core.continuous
    let K_hdl_h2 (h : PlusHdl) : Set M := (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support
    have hKhdl_h2_W (h : PlusHdl) : ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ (P1.T6₁ h.1).W := by
      have h1 : ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ ((P1.dec₁ h.1).h₁ h.2.1).support :=
        congrArg Tower.support ((P1.dec₁ h.1).eq₂ h.2.1) ▸ Tower.child_subset _ h.2.2.1
      have h2 : ((P1.dec₁ h.1).h₁ h.2.1).support ⊆ (P1.T6₁ h.1).tower.support :=
        congrArg Tower.support (P1.dec₁ h.1).eq₁ ▸ Tower.child_subset _ h.2.1
      exact (h1.trans h2).trans (subset_union_left.trans (P1.T6₁ h.1).base_sub)
    have hKhdl_h2_cpt (h : PlusHdl) : IsCompact (K_hdl_h2 h) :=
      ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).compact_support.image_of_continuousOn
        ((P1.T6₁ h.1).smooth.continuousOn.mono (hKhdl_h2_W h))
    let K_env : Set M :=
      range SR.Δ0.disc.framing ∪
        ⋃ h ∈ H_hit, (K_hdl_h2 h ∪ closure (P1.U_A2 h.1 h.2.1 h.2.2) ∪ K_hdl_caps h)
    have hKenv_cpt : IsCompact K_env :=
      (isCompact_range SR.Δ0.disc.framing.continuous).union
        (H_hit.finite_toSet.isCompact_biUnion fun h _ =>
          ((hKhdl_h2_cpt h).union (P1.hUA2_cpt h.1 h.2.1 h.2.2)).union (hKhdl_caps_cpt h))
    let Ω_46 : Set M := {x : M | P1BStep3MixedChain r ε 4 6 x anchor_k} ∩ OG.obstacleWExtᶜ
    have hΩ46_open : IsOpen Ω_46 :=
      (p1bStep3_mixedChain_isOpen_left P.continuous_r (Or.inl (by omega)) anchor_k).inter
        OG.isClosed_obstacleWExt.isOpen_compl
    have hKenv_Ω46 : K_env ⊆ Ω_46 := by
      rintro x (hxΔ | hxH)
      · exact ⟨p1bStep3_mixedChain_mono (by omega) (by omega) (hSR_mixed x (hΔ0_fr_sub_SR hxΔ)),
          disjoint_left.mp SR.Δ_obs hxΔ⟩
      · obtain ⟨h, hh, (hx2 | hxU) | hxC⟩ := mem_iUnion₂.mp hxH
        · have hxU' : x ∈ H5.U h.1 := (P1.T6₁ h.1).image_sub (image_mono (hKhdl_h2_W h) hx2)
          exact ⟨p1bStep3_mixedChain_mono (by omega) (by omega)
            (p1bStep3_mixedChain_trans (p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ h.1) hxU') (hHhit_anchor h hh)),
            H5.U_sub_ext h.1 hxU'⟩
        · have hxU' : x ∈ H5.U h.1 :=
            P0.U_clean_cl_sub_H5U h.1 (P1.hr1_eq h.1 ▸ h.2.1) (subset_closure (P1.hUA2_cl_sub h.1 h.2.1 h.2.2 hxU).1)
          exact ⟨p1bStep3_mixedChain_mono (by omega) (by omega)
            (p1bStep3_mixedChain_trans (p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ h.1) hxU') (hHhit_anchor h hh)),
            H5.U_sub_ext h.1 hxU'⟩
        · obtain ⟨t, -, hxt⟩ := mem_iUnion₂.mp hxC
          exact ⟨p1bStep3_mixedChain_mono (by omega) (by omega)
            (p1bStep3_mixedChain_trans (hCap7_mixed h.1 t x hxt) (hHhit_anchor h hh)),
            disjoint_left.mp (hCap7_obs h.1 t) hxt⟩
    obtain ⟨Ω_pre, hΩpre_o, hKenv_Ωpre, hΩpre_cpt, hΩpre_sub46⟩ :=
      close3A_exists_precompact_open hKenv_cpt hΩ46_open hKenv_Ω46
    let Ω_all : Set M := Ω_pre \ range SR.M0.disc.framing
    have hΩall_open : IsOpen Ω_all := hΩpre_o.sdiff (isCompact_range SR.M0.disc.framing.continuous).isClosed
    have hΔ0_open_Ωall : SR.Δ0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ Ω_all := by
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨hKenv_Ωpre (Or.inl ⟨p, rfl⟩), ?_⟩
      rintro ⟨q, hqEq⟩
      by_cases hqo : (q.1 : Euc2) ∈ OpenD2
      · exact disjoint_left.mp SR.Δ_open_disj_M ⟨p, hp, rfl⟩ ⟨q, hqo, hqEq⟩
      · have hq1 : ‖(q.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp fun h => hqo (mem_ball_zero_iff.mpr h))
        let qa : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩
        exact disjoint_left.mp SR.Δ0.open_disj_bdy ⟨p, hp, rfl⟩ ⟨qa, (hqEq.symm.trans (SR.M0.disc.agrees_boundary qa)).symm⟩
    -- Compact near-`closure Ω_pre` index sets (`L_near`, `T_unhit_near`, `UA1_near`)!
    have hLnear_fin : {l : OG.κ | ((P1.T6₁ l).baseCarrier ∩ closure Ω_pre).Nonempty}.Finite :=
      close3A_locallyFinite_finite_inter_compact hLF_base hΩpre_cpt
    let L_near : Finset OG.κ := hLnear_fin.toFinset
    have hTnear_fin : {a : PlusTermIdx |
        (range (P1.cap7_pos a.1 a.2).disc.disc.core ∩ closure Ω_pre).Nonempty}.Finite :=
      close3A_locallyFinite_finite_inter_compact hLF_cap7 hΩpre_cpt
    let T_near : Finset PlusTermIdx := hTnear_fin.toFinset
    let T_unhit : Finset PlusTermIdx := T_near.filter fun a => termHandle a.1 a.2 ∉ H_hit
    have hUA1near_fin : {h : PlusHdl | (closure (P1.U_A1 h.1 h.2.1 h.2.2) ∩ closure Ω_pre).Nonempty}.Finite :=
      close3A_locallyFinite_finite_inter_compact hLF_UA1 hΩpre_cpt
    let UA1_near : Finset PlusHdl := hUA1near_fin.toFinset
    let K_unhit_caps : Set M := ⋃ a ∈ T_unhit, range (P1.cap7_pos a.1 a.2).disc.disc.core
    let K_UA1_near : Set M := ⋃ h ∈ UA1_near, closure (P1.U_A1 h.1 h.2.1 h.2.2)
    have hKunhit_cpt : IsCompact K_unhit_caps :=
      T_unhit.finite_toSet.isCompact_biUnion fun a _ => isCompact_range (P1.cap7_pos a.1 a.2).disc.disc.core.continuous
    have hKUA1_cpt : IsCompact K_UA1_near :=
      UA1_near.finite_toSet.isCompact_biUnion fun h _ => P1.hUA1_cpt h.1 h.2.1 h.2.2
    -- Helper: any `cap7_pos l' t'` whose `termHandle` ≠ `h` is disjoint from `K_hdl_h2 h`!
    have hCap7_diffHdl_disj_h2 : ∀ (a : PlusTermIdx) (h : PlusHdl),
        termHandle a.1 a.2 ≠ h →
        Disjoint (range (P1.cap7_pos a.1 a.2).disc.disc.core) (K_hdl_h2 h) := by
      rintro ⟨l', t'⟩ ⟨l, j₁, j₂⟩ hne
      by_cases hll : l' = l
      · subst hll
        rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨z, hz, hEq⟩
        have hz1 : z ∈ ((P1.dec₁ l').h₁ j₁).support :=
          (congrArg Tower.support ((P1.dec₁ l').eq₂ j₁) ▸ Tower.child_subset _ j₂.1) hz
        have hzT : z ∈ (P1.T6₁ l').tower.support :=
          (congrArg Tower.support (P1.dec₁ l').eq₁ ▸ Tower.child_subset _ j₁) hz1
        by_cases hu : ‖(u : Euc2)‖ < 1
        · have hcore : (P1.cap7_pos l' t').disc.disc.core u =
              (P1.cap7_pos l' t').disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
            ((P1.cap7_pos l' t').disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
          exact hCap7_open_own l' t' u.1 hu (hcore ▸ hEq ▸ Or.inl ⟨z, Or.inl hzT, rfl⟩)
        · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
          have hmem : (P1.T6₁ l').Φ z ∈ (P1.T6₁ l').Φ '' ((P1.T6₁ l').tower.terminalBoundary t'.1).support := by
            rw [← p1bStep3_outletDisk_core_bdy_eq (P1.cap7_pos l' t')]; exact hEq ▸ ⟨u, hu1, rfl⟩
          obtain ⟨w, hw, hwEq⟩ := hmem
          have hwz := (P1.T6₁ l').injective
            ((subset_union_left.trans (P1.T6₁ l').base_sub) ((P1.T6₁ l').tower.outlet_subset t'.1 hw))
            ((subset_union_left.trans (P1.T6₁ l').base_sub) hzT) hwEq
          -- `w ∈ terminalBoundary t'.1 ⊆ ((dec₁ l').h₂ a₁ a₂).interiorSupport`, disjoint from `((dec₁ l').h₂ j₁ j₂.1).support`!
          have ha₁ : (Tower.attach (P1.dec₁ l').r₁ (P1.dec₁ l').h₁).Admissible := (P1.dec₁ l').eq₁ ▸ (P1.T6₁ l').admissible
          have hterm_int : ∀ s : (P1.T6₁ l').tower.Terminal,
              let σ := (P1.dec₁ l').terminalToSigma s
              ((P1.T6₁ l').tower.terminalBoundary s).support ⊆ ((P1.dec₁ l').h₂ σ.1.1 σ.1.2.1).interiorSupport := by
            intro s; dsimp only
            have hs_eq : s = (P1.dec₁ l').terminalToSigma.symm ((P1.dec₁ l').terminalToSigma s) :=
              ((P1.dec₁ l').terminalToSigma.symm_apply_apply s).symm
            conv_lhs => rw [hs_eq, (P1.dec₁ l').terminalBoundary_symm]
            rcases (P1.dec₁ l').terminalToSigma s with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩
            have ha₂' : (Tower.attach ((P1.dec₁ l').r₂ a₁) ((P1.dec₁ l').h₂ a₁)).Admissible := (P1.dec₁ l').eq₂ a₁ ▸ ha₁.sub a₁
            have ha₃' : (Tower.attach ((P1.dec₁ l').r₃ a₁ a₂) ((P1.dec₁ l').h₃ a₁ a₂)).Admissible := (P1.dec₁ l').eq₃ a₁ a₂ ▸ ha₂'.sub a₂
            have ha₄' : (Tower.attach ((P1.dec₁ l').r₄ a₁ a₂ a₃) ((P1.dec₁ l').h₄ a₁ a₂ a₃)).Admissible := (P1.dec₁ l').eq₄ a₁ a₂ a₃ ▸ ha₃'.sub a₃
            have ha₅' : (Tower.attach ((P1.dec₁ l').r₅ a₁ a₂ a₃ a₄) ((P1.dec₁ l').h₅ a₁ a₂ a₃ a₄)).Admissible := (P1.dec₁ l').eq₅ a₁ a₂ a₃ a₄ ▸ ha₄'.sub a₄
            have ha₆' : (Tower.attach ((P1.dec₁ l').r₆ a₁ a₂ a₃ a₄ a₅) ((P1.dec₁ l').h₆ a₁ a₂ a₃ a₄ a₅)).Admissible := (P1.dec₁ l').eq₆ a₁ a₂ a₃ a₄ a₅ ▸ ha₅'.sub a₅
            rw [(ha₆'.entry ao).framedCircle_image_eq]
            have h6 : (((P1.dec₁ l').r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).support ⊆ ((P1.dec₁ l').h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport :=
              (((P1.dec₁ l').r₆ a₁ a₂ a₃ a₄ a₅).surface.outgoingBoundary_subset_interior ao.1).trans
                (subset_union_left.trans (congrArg Tower.interiorSupport ((P1.dec₁ l').eq₆ a₁ a₂ a₃ a₄ a₅) ▸ Tower.stageInterior_subset _))
            have h5 : ((P1.dec₁ l').h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport ⊆ ((P1.dec₁ l').h₄ a₁ a₂ a₃ a₄).interiorSupport :=
              congrArg Tower.interiorSupport ((P1.dec₁ l').eq₅ a₁ a₂ a₃ a₄) ▸ (((P1.dec₁ l').h₅ a₁ a₂ a₃ a₄ a₅).nostrict.trans (ha₅'.inside a₅))
            have h4 : ((P1.dec₁ l').h₄ a₁ a₂ a₃ a₄).interiorSupport ⊆ ((P1.dec₁ l').h₃ a₁ a₂ a₃).interiorSupport :=
              congrArg Tower.interiorSupport ((P1.dec₁ l').eq₄ a₁ a₂ a₃) ▸ (((P1.dec₁ l').h₄ a₁ a₂ a₃ a₄).nostrict.trans (ha₄'.inside a₄))
            have h3 : ((P1.dec₁ l').h₃ a₁ a₂ a₃).interiorSupport ⊆ ((P1.dec₁ l').h₂ a₁ a₂).interiorSupport :=
              congrArg Tower.interiorSupport ((P1.dec₁ l').eq₃ a₁ a₂) ▸ (((P1.dec₁ l').h₃ a₁ a₂ a₃).nostrict.trans (ha₃'.inside a₃))
            exact ((h6.trans h5).trans h4).trans h3
          have hw2 := hterm_int t'.1 hw
          dsimp only [termHandle] at hne
          by_cases h1 : ((P1.dec₁ l').terminalToSigma t'.1).1.1 = j₁
          · subst h1
            have h2ne : ((P1.dec₁ l').terminalToSigma t'.1).1.2.1 ≠ j₂.1 := by
              intro h2; apply hne
              exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext h2))))
            have ha₂' : (Tower.attach ((P1.dec₁ l').r₂ ((P1.dec₁ l').terminalToSigma t'.1).1.1)
                ((P1.dec₁ l').h₂ ((P1.dec₁ l').terminalToSigma t'.1).1.1)).Admissible :=
              (P1.dec₁ l').eq₂ _ ▸ ha₁.sub _
            exact disjoint_left.mp (ha₂'.sibling_interior_disjoint h2ne) hw2 (hwz ▸ hz)
          · let a1' : (P1.dec₁ l').r₁.Outlet := ((P1.dec₁ l').terminalToSigma t'.1).1.1
            have ha₂' : (Tower.attach ((P1.dec₁ l').r₂ a1') ((P1.dec₁ l').h₂ a1')).Admissible :=
              (P1.dec₁ l').eq₂ a1' ▸ ha₁.sub a1'
            have hw1 : w ∈ ((P1.dec₁ l').h₁ a1').interiorSupport := by
              rw [(P1.dec₁ l').eq₂ a1']
              exact (((P1.dec₁ l').h₂ a1' ((P1.dec₁ l').terminalToSigma t'.1).1.2.1).nostrict.trans
                (ha₂'.inside ((P1.dec₁ l').terminalToSigma t'.1).1.2.1)) hw2
            exact disjoint_left.mp (ha₁.sibling_interior_disjoint h1) hw1 (hwz ▸ hz1)
      · exact (hCap7_foreign_base l' t' l hll).mono_right (by
          rintro _ ⟨z, hz, rfl⟩
          have hz1 : z ∈ ((P1.dec₁ l).h₁ j₁).support :=
            (congrArg Tower.support ((P1.dec₁ l).eq₂ j₁) ▸ Tower.child_subset _ j₂.1) hz
          have hzT : z ∈ (P1.T6₁ l).tower.support :=
            (congrArg Tower.support (P1.dec₁ l).eq₁ ▸ Tower.child_subset _ j₁) hz1
          exact Or.inl ⟨z, Or.inl hzT, rfl⟩)
    -- Helper: pairwise disjointness of `closure (P1.U_A2 h₁)` and `closure (P1.U_A2 h₂)` for `h₁ ≠ h₂`!
    have hUA2_cl_pw_all : Pairwise fun h₁ h₂ : PlusHdl =>
        Disjoint (closure (P1.U_A2 h₁.1 h₁.2.1 h₁.2.2)) (closure (P1.U_A2 h₂.1 h₂.2.1 h₂.2.2)) := by
      rintro ⟨l₁, a₁, a₂⟩ ⟨l₂, b₁, b₂⟩ hne
      by_cases hll : l₁ = l₂
      · subst hll
        by_cases h1 : a₁ = b₁
        · subst h1
          exact P1.hUA2_cl_pw l₁ a₁ (fun h => hne (by subst h; rfl))
        · have h1' : (P1.hr1_eq l₁ ▸ a₁) ≠ (P1.hr1_eq l₁ ▸ b₁) :=
            close3A_eqRec_ne (Q := fun r : TowerStage .uncapped => r.Outlet) (P1.hr1_eq l₁) h1
          exact (P0.U_clean_pw l₁ h1').mono
            ((P1.hUA2_cl_sub l₁ a₁ a₂).trans (sdiff_subset.trans subset_closure))
            ((P1.hUA2_cl_sub l₁ b₁ b₂).trans (sdiff_subset.trans subset_closure))
      · exact (H5.U_pw hll).mono
          (((P1.hUA2_cl_sub l₁ a₁ a₂).trans (sdiff_subset.trans subset_closure)).trans (P0.U_clean_cl_sub_H5U l₁ _))
          (((P1.hUA2_cl_sub l₂ b₁ b₂).trans (sdiff_subset.trans subset_closure)).trans (P0.U_clean_cl_sub_H5U l₂ _))
    -- Enumerate `H_hit` (`r := H_hit.card`) and iterate `close3A_clear_cap_off_handle_cap7Pos`!
    let r_hit : ℕ := H_hit.card
    let eH : Fin r_hit ≃ H_hit := (Fintype.equivFinOfCardEq (by simp [r_hit])).symm
    let hSeq : Fin r_hit → PlusHdl := fun p => (eH p).1
    have hhSeq_inj : Injective hSeq := fun p₁ p₂ hEq => eH.injective (Subtype.ext hEq)
    have hhSeq_mem : ∀ p : Fin r_hit, hSeq p ∈ H_hit := fun p => (eH p).2
    have hLoop : ∀ n : ℕ, n ≤ r_hit →
        ∃ C_n : SmoothCap4D SR.b_m,
          C_n.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ Ω_all ∧
          P1BStep2GenericCap P.orient C_n ∧
          discSelfInterSignSum P.orient C_n.disc = 0 ∧
          Disjoint (range C_n.disc.core) K_unhit_caps ∧
          Disjoint (range C_n.disc.core) K_UA1_near ∧
          (∀ l ∈ L_near, Disjoint (range C_n.disc.core) (P1.T6₁ l).baseCarrier) ∧
          (∀ p : Fin r_hit, p.1 < n → Disjoint (range C_n.disc.core) (K_hdl_caps (hSeq p))) ∧
          (∀ q : Fin r_hit, n ≤ q.1 → Disjoint (range C_n.disc.core) (closure (P1.U_A2 (hSeq q).1 (hSeq q).2.1 (hSeq q).2.2))) := by
      intro n; induction n with
      | zero =>
        intro _
        refine ⟨SR.Δ0, hΔ0_open_Ωall, hΔ0_gen, SR.Δ_bal, ?_, ?_,
          fun l _ => (hΔ0_disj_base_all l).mono_left SR.Δ0.disc.range_core_subset,
          fun _ h => (Nat.not_lt_zero _ h).elim,
          fun q _ => (hSR_disj_UA2 (hSeq q)).mono_left (SR.Δ0.disc.range_core_subset.trans hΔ0_fr_sub_SR)⟩
        · refine disjoint_iUnion₂_right.mpr fun a ha => Set.disjoint_left.mpr fun x hxC hxA => ?_
          have hnotH : termHandle a.1 a.2 ∉ H_hit := (Finset.mem_filter.mp ha).2
          exact hnotH (hHhit_fin.mem_toFinset.mpr ⟨a, ⟨x, hxA, SR.Δ0.disc.range_core_subset hxC⟩, rfl⟩)
        · exact disjoint_iUnion₂_right.mpr fun h _ => (hSR_disj_UA1 h).mono_left (SR.Δ0.disc.range_core_subset.trans hΔ0_fr_sub_SR)
      | succ n ih =>
        intro hnle
        obtain ⟨C_n, hCn_open, hCn_gen, hCn_bal, hCn_unhit, hCn_UA1, hCn_base, hCn_done, hCn_futUA2⟩ :=
          ih (Nat.le_of_succ_le hnle)
        let p₀ : Fin r_hit := ⟨n, hnle⟩
        let h₀ : PlusHdl := hSeq p₀
        let l₀ : OG.κ := h₀.1
        let j₁₀ : (P1.dec₁ l₀).r₁.Outlet := h₀.2.1
        let j₂₀ : {i₂ : ((P1.dec₁ l₀).r₂ j₁₀).Outlet // (P1.dec₁ l₀).isPlus2 i₂ = true} := h₀.2.2
        -- All `(+)`-terminals of `T6₁ l₀` belonging to handle `h₀`:
        let T_p0_set : Set {t : (P1.T6₁ l₀).tower.Terminal // (P1.dec₁ l₀).isPlusTerminal t = true} :=
          {t | termHandle l₀ t = h₀}
        let T_p0_fin : Finset {t : (P1.T6₁ l₀).tower.Terminal // (P1.dec₁ l₀).isPlusTerminal t = true} :=
          (Set.toFinite T_p0_set).toFinset
        let m₀ : ℕ := T_p0_fin.card
        let eT : Fin m₀ ≃ T_p0_fin := (Fintype.equivFinOfCardEq (by simp [m₀])).symm
        let tSeq : Fin m₀ → {t : (P1.T6₁ l₀).tower.Terminal // (P1.dec₁ l₀).isPlusTerminal t = true} := fun j => (eT j).1
        let sSeq : Fin m₀ → (P1.T6₁ l₀).tower.Terminal := fun j => (tSeq j).1
        have hs_inj : Injective sSeq := fun a b hEq => eT.injective (Subtype.ext (Subtype.ext hEq))
        have hs_hdl_eq : ∀ j : Fin m₀, termHandle l₀ (tSeq j) = h₀ := fun j =>
          (Set.toFinite T_p0_set).mem_toFinset.mp (eT j).2
        have hs_handle : ∀ j : Fin m₀,
            (⟨((P1.dec₁ l₀).terminalToSigma (sSeq j)).1.1, ((P1.dec₁ l₀).terminalToSigma (sSeq j)).1.2.1⟩ :
              Σ a₁ : (P1.dec₁ l₀).r₁.Outlet, ((P1.dec₁ l₀).r₂ a₁).Outlet) = ⟨j₁₀, j₂₀.1⟩ := by
          intro j
          have hh := hs_hdl_eq j
          have h1 : (⟨((P1.dec₁ l₀).terminalToSigma (sSeq j)).1.1,
              ⟨((P1.dec₁ l₀).terminalToSigma (sSeq j)).1.2.1, (tSeq j).2⟩⟩ :
              Σ a₁ : (P1.dec₁ l₀).r₁.Outlet, {i₂ : ((P1.dec₁ l₀).r₂ a₁).Outlet // (P1.dec₁ l₀).isPlus2 i₂ = true}) =
              ⟨j₁₀, j₂₀⟩ := eq_of_heq (Sigma.mk.inj hh).2
          exact congrArg
            (fun q : Σ a₁ : (P1.dec₁ l₀).r₁.Outlet,
                {i₂ : ((P1.dec₁ l₀).r₂ a₁).Outlet // (P1.dec₁ l₀).isPlus2 i₂ = true} =>
              (⟨q.1, q.2.1⟩ : Σ a₁ : (P1.dec₁ l₀).r₁.Outlet, ((P1.dec₁ l₀).r₂ a₁).Outlet)) h1
        let GSeq : ∀ j : Fin m₀, SwarmLevel4OutletDisk P.orient OG.obstacleWExt
            ((P1.T6₁ l₀).tower.terminalBoundary (sSeq j)) (P1.T6₁ l₀).Φ ((P1.T6₁ l₀).D_o (sSeq j)) ((P1.T6₁ l₀).U_mod (sSeq j)) :=
          fun j => P1.cap7_pos l₀ (tSeq j)
        -- Compact `K_keep_n` protecting unhit caps, `UA1_near`, foreign `L_near` bases, done `p < n` caps, and future `q > n` `closure U_A2`!
        let K_for_base : Set M := ⋃ (l ∈ L_near) (_ : l ≠ l₀), (P1.T6₁ l).baseCarrier
        let K_done_caps : Set M := ⋃ (p : Fin r_hit) (_ : p.1 < n), K_hdl_caps (hSeq p)
        let K_fut_UA2 : Set M := ⋃ (q : Fin r_hit) (_ : n + 1 ≤ q.1), closure (P1.U_A2 (hSeq q).1 (hSeq q).2.1 (hSeq q).2.2)
        let K_keep_n : Set M := K_unhit_caps ∪ K_UA1_near ∪ K_for_base ∪ K_done_caps ∪ K_fut_UA2
        have hKkeep_cpt : IsCompact K_keep_n :=
          (((hKunhit_cpt.union hKUA1_cpt).union
            (L_near.finite_toSet.isCompact_biUnion fun l _ => isCompact_iUnion fun _ => p1bStep3_t6_baseCarrier_isCompact (P1.T6₁ l))).union
            (isCompact_iUnion fun p => isCompact_iUnion fun _ => hKhdl_caps_cpt (hSeq p))).union
            (isCompact_iUnion fun q => isCompact_iUnion fun _ => P1.hUA2_cpt (hSeq q).1 (hSeq q).2.1 (hSeq q).2.2)
        have hl0_near : l₀ ∈ L_near := by
          rw [hLnear_fin.mem_toFinset]
          have hmem_h0 : h₀ ∈ H_hit := hhSeq_mem p₀
          obtain ⟨⟨l', t'⟩, ⟨_, _, _⟩, hEqH⟩ := hHhit_fin.mem_toFinset.mp hmem_h0
          have hll : l' = l₀ := congrArg Sigma.fst hEqH
          subst hll
          let z1 : BoundaryS1 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
            rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp⟩
          let y0 : M := (P1.cap7_pos l₀ t').disc.disc.core (boundaryS1ToD2 z1)
          have hy0_bdy : y0 ∈ (P1.T6₁ l₀).Φ '' ((P1.T6₁ l₀).tower.terminalBoundary t'.1).support := by
            rw [← p1bStep3_outletDisk_core_bdy_eq (P1.cap7_pos l₀ t')]
            exact ⟨boundaryS1ToD2 z1, by simp [boundaryS1ToD2, z1, EuclideanSpace.norm_eq], rfl⟩
          have hy0_base : y0 ∈ (P1.T6₁ l₀).baseCarrier := by
            rcases hy0_bdy with ⟨z, hz, hzEq⟩
            rw [← hzEq]
            exact Or.inl ⟨z, Or.inl ((P1.T6₁ l₀).tower.outlet_subset t'.1 hz), rfl⟩
          have hy0_caps : y0 ∈ K_hdl_caps h₀ :=
            mem_iUnion₂.mpr ⟨t', hEqH, ⟨boundaryS1ToD2 z1, rfl⟩⟩
          exact ⟨y0, hy0_base, subset_closure (hKenv_Ωpre (Or.inr (mem_iUnion₂.mpr ⟨h₀, hmem_h0, Or.inr hy0_caps⟩)))⟩
        have hb_sub_Δ0fr : range SR.b_m.map ⊆ range SR.Δ0.disc.framing := by
          rintro _ ⟨pa, rfl⟩; exact ⟨pa.1, SR.Δ0.disc.agrees_boundary pa⟩
        have hCn_disj_Kkeep : Disjoint (range C_n.disc.core) K_keep_n := by
          dsimp only [K_keep_n]
          rw [disjoint_union_right, disjoint_union_right, disjoint_union_right, disjoint_union_right]
          exact ⟨⟨⟨⟨hCn_unhit, hCn_UA1⟩,
            disjoint_iUnion₂_right.mpr fun l hl => disjoint_iUnion_right.mpr fun _ => hCn_base l hl⟩,
            disjoint_iUnion₂_right.mpr fun p hp => hCn_done p hp⟩,
            disjoint_iUnion₂_right.mpr fun q hq => hCn_futUA2 q (Nat.le_of_succ_le hq)⟩
        have hb_disj_Kkeep : Disjoint (range SR.b_m.map) K_keep_n := by
          dsimp only [K_keep_n]
          rw [disjoint_union_right, disjoint_union_right, disjoint_union_right, disjoint_union_right]
          exact ⟨⟨⟨⟨disjoint_iUnion₂_right.mpr fun a _ => (hMVF_disj_cap7 a.1 a.2).mono_left hbm_sub_MVF,
            disjoint_iUnion₂_right.mpr fun h _ => (hSR_disj_UA1 h).mono_left (hbm_sub_MVF.trans hMVF_sub_SR)⟩,
            disjoint_iUnion₂_right.mpr fun l _ => disjoint_iUnion_right.mpr fun _ =>
              (hΔ0_disj_base_all l).mono_left hb_sub_Δ0fr⟩,
            disjoint_iUnion₂_right.mpr fun p _ => disjoint_iUnion₂_right.mpr fun t _ =>
              (hMVF_disj_cap7 (hSeq p).1 t).mono_left hbm_sub_MVF⟩,
            disjoint_iUnion₂_right.mpr fun q _ => (hSR_disj_UA2 (hSeq q)).mono_left (hbm_sub_MVF.trans hMVF_sub_SR)⟩
        have hG_fin_m0 : ∀ j₁ j₂ : Fin m₀,
            {p : ClosedD2 × ClosedD2 | (j₁, p.1) ≠ (j₂, p.2) ∧
              (GSeq j₁).disc.disc.core p.1 = (GSeq j₂).disc.disc.core p.2}.Finite := fun j₁ j₂ => by
          have hfin := S0.cap7_fin ⟨l₀, (P1.ePlusTerm l₀ (tSeq j₁)).1⟩ ⟨l₀, (P1.ePlusTerm l₀ (tSeq j₂)).1⟩
          refine hfin.subset fun p ⟨hne, hEq⟩ => ⟨?_, ?_⟩
          · intro hEq'
            apply hne
            have h1 := Prod.mk.inj hEq'
            have ht : tSeq j₁ = tSeq j₂ := (P1.ePlusTerm l₀).injective (Subtype.ext (eq_of_heq (Sigma.mk.inj h1.1).2))
            exact Prod.ext (hs_inj (congrArg Subtype.val ht)) h1.2
          · simpa only [GSeq, P1.hcap7_pos_core] using hEq
        have hKkeep_G_fin : ∀ j : Fin m₀, {u : ClosedD2 | (GSeq j).disc.disc.core u ∈ K_keep_n}.Finite := by
          intro j
          have hsub_u : {u : ClosedD2 | (GSeq j).disc.disc.core u ∈ K_keep_n} ⊆
              (⋃ a ∈ T_unhit, {u : ClosedD2 | (GSeq j).disc.disc.core u ∈ range (P1.cap7_pos a.1 a.2).disc.disc.core}) ∪
              (⋃ (p : Fin r_hit) (_ : p.1 < n),
                ⋃ (t : {t : (P1.T6₁ (hSeq p).1).tower.Terminal // (P1.dec₁ (hSeq p).1).isPlusTerminal t = true})
                  (_ : termHandle (hSeq p).1 t = hSeq p),
                  {u : ClosedD2 | (GSeq j).disc.disc.core u ∈ range (P1.cap7_pos (hSeq p).1 t).disc.disc.core}) := by
            intro u hu
            rcases hu with (((h1 | h2) | h3) | h4) | h5
            · obtain ⟨a, ha, hmem⟩ := mem_iUnion₂.mp h1
              exact Or.inl (mem_iUnion₂.mpr ⟨a, ha, hmem⟩)
            · exfalso
              obtain ⟨⟨lh, h1, h2⟩, _, hU1⟩ := mem_iUnion₂.mp h2
              have hU1_cl := (P1.hUA1_cl_sub lh h1 h2 hU1).1
              have hEqc : (GSeq j).disc.disc.core u = (S0.cap7_gp l₀ (P1.ePlusTerm l₀ (tSeq j)).1).disc.disc.core u :=
                P1.hcap7_pos_core l₀ (tSeq j) u
              by_cases hll : lh = l₀
              · subst hll
                exact disjoint_left.mp (P0.U_clean_disj_own_plus_cap7 l₀ (P1.hr1_eq l₀ ▸ h1)
                  (P1.ePlusTerm l₀ (tSeq j)).1 (P1.ePlusTerm l₀ (tSeq j)).2) (subset_closure hU1_cl) ⟨u, hEqc.symm⟩
              · exact disjoint_left.mp (P0.U_clean_disj_for_cap7 lh (P1.hr1_eq lh ▸ h1) l₀ hll
                  (P1.ePlusTerm l₀ (tSeq j)).1) (subset_closure hU1_cl) ⟨u, hEqc.symm⟩
            · exfalso
              obtain ⟨l, _, hB1⟩ := mem_iUnion₂.mp h3
              obtain ⟨hne, hB⟩ := mem_iUnion.mp hB1
              exact disjoint_left.mp (hCap7_foreign_base l₀ (tSeq j) l hne.symm) ⟨u, rfl⟩ hB
            · obtain ⟨p, hp, hmem⟩ := mem_iUnion₂.mp h4
              obtain ⟨t, ht, hmt⟩ := mem_iUnion₂.mp hmem
              exact Or.inr (mem_iUnion₂.mpr ⟨p, hp, mem_iUnion₂.mpr ⟨t, ht, hmt⟩⟩)
            · exfalso
              obtain ⟨q, _, hU2⟩ := mem_iUnion₂.mp h5
              rcases hq_eq : hSeq q with ⟨lq, q1, q2⟩
              rw [hq_eq] at hU2
              have hU2_cl := (P1.hUA2_cl_sub lq q1 q2 hU2).1
              have hEqc : (GSeq j).disc.disc.core u = (S0.cap7_gp l₀ (P1.ePlusTerm l₀ (tSeq j)).1).disc.disc.core u :=
                P1.hcap7_pos_core l₀ (tSeq j) u
              by_cases hll : lq = l₀
              · subst hll
                exact disjoint_left.mp (P0.U_clean_disj_own_plus_cap7 l₀ (P1.hr1_eq l₀ ▸ q1)
                  (P1.ePlusTerm l₀ (tSeq j)).1 (P1.ePlusTerm l₀ (tSeq j)).2) (subset_closure hU2_cl) ⟨u, hEqc.symm⟩
              · exact disjoint_left.mp (P0.U_clean_disj_for_cap7 lq (P1.hr1_eq lq ▸ q1) l₀ hll
                  (P1.ePlusTerm l₀ (tSeq j)).1) (subset_closure hU2_cl) ⟨u, hEqc.symm⟩
          have hfin_pair : ∀ (a : PlusTermIdx), termHandle a.1 a.2 ≠ h₀ →
              {u : ClosedD2 | (GSeq j).disc.disc.core u ∈ range (P1.cap7_pos a.1 a.2).disc.disc.core}.Finite := by
            rintro ⟨la, ta⟩ hne
            have hne_idx : (⟨l₀, (P1.ePlusTerm l₀ (tSeq j)).1⟩ : Σ m, (C1.T6 m).tower.Terminal) ≠
                ⟨la, (P1.ePlusTerm la ta).1⟩ := by
              intro hEq
              have hll : la = l₀ := (congrArg Sigma.fst hEq).symm
              subst hll
              have ht : tSeq j = ta := (P1.ePlusTerm l₀).injective (Subtype.ext (eq_of_heq (Sigma.mk.inj hEq).2))
              exact hne (ht ▸ hs_hdl_eq j)
            refine ((S0.cap7_fin ⟨l₀, (P1.ePlusTerm l₀ (tSeq j)).1⟩ ⟨la, (P1.ePlusTerm la ta).1⟩).image Prod.fst).subset ?_
            rintro u ⟨w, hw⟩
            refine ⟨(u, w), ⟨fun h => hne_idx (Prod.mk.inj h).1, ?_⟩, rfl⟩
            rw [← P1.hcap7_pos_core l₀ (tSeq j) u, ← P1.hcap7_pos_core la ta w]; exact hw.symm
          refine ((T_unhit.finite_toSet.biUnion fun a ha => hfin_pair a (fun h => (Finset.mem_filter.mp ha).2 (h ▸ hhSeq_mem p₀))).union
            (finite_iUnion fun p => finite_iUnion fun hp => finite_iUnion fun t => finite_iUnion fun ht =>
              hfin_pair ⟨(hSeq p).1, t⟩ (fun h => by
                have := congrArg Fin.val (hhSeq_inj (ht.symm.trans h)); dsimp only [p₀] at this; omega))).subset hsub_u
        have hKkeep_disj_h2 : Disjoint K_keep_n ((P1.T6₁ l₀).Φ '' ((P1.dec₁ l₀).h₂ j₁₀ j₂₀.1).support) := by
          dsimp only [K_keep_n]
          rw [disjoint_union_left, disjoint_union_left, disjoint_union_left, disjoint_union_left]
          refine ⟨⟨⟨⟨disjoint_iUnion₂_left.mpr fun a ha =>
              hCap7_diffHdl_disj_h2 a h₀ (fun h => (Finset.mem_filter.mp ha).2 (h ▸ hhSeq_mem p₀)),
            disjoint_iUnion₂_left.mpr fun ⟨lh, h1, h2⟩ _ => ?_⟩,
            disjoint_iUnion₂_left.mpr fun l _ => disjoint_iUnion_left.mpr fun hne => ?_⟩,
            disjoint_iUnion₂_left.mpr fun p hp => disjoint_iUnion₂_left.mpr fun t ht =>
              hCap7_diffHdl_disj_h2 ⟨(hSeq p).1, t⟩ h₀ (fun h => by
                have := congrArg Fin.val (hhSeq_inj (ht.symm.trans h)); dsimp only [p₀] at this; omega)⟩,
            disjoint_iUnion₂_left.mpr fun q _ => ?_⟩
          · by_cases hll : lh = l₀
            · subst hll
              exact Set.disjoint_left.mpr fun x hxU hx2 => (P1.hUA1_cl_sub l₀ h1 h2 hxU).2
                (by rcases hx2 with ⟨z, hz, rfl⟩
                    have hz1 : z ∈ ((P1.dec₁ l₀).h₁ j₁₀).support :=
                      (congrArg Tower.support ((P1.dec₁ l₀).eq₂ j₁₀) ▸ Tower.child_subset _ j₂₀.1) hz
                    have hzT : z ∈ (P1.T6₁ l₀).tower.support :=
                      (congrArg Tower.support (P1.dec₁ l₀).eq₁ ▸ Tower.child_subset _ j₁₀) hz1
                    exact Or.inl ⟨z, Or.inl hzT, rfl⟩)
            · exact (H5.U_pw hll).mono
                (((P1.hUA1_cl_sub lh h1 h2).trans (sdiff_subset.trans subset_closure)).trans (P0.U_clean_cl_sub_H5U lh _))
                ((image_mono (hKhdl_h2_W h₀)).trans (P1.T6₁ l₀).image_sub)
          · exact (H5.U_pw hne).mono_right ((image_mono (hKhdl_h2_W h₀)).trans (P1.T6₁ l₀).image_sub) |> fun hD =>
              Set.disjoint_left.mpr fun x hxB hx2 => by
                rcases hxB with hxC | hxCol
                · exact disjoint_left.mp hD (p1bStep3_t6_chart_sub_U (P1.T6₁ l) hxC) hx2
                · exact disjoint_left.mp (close3A_t6_collar_disj_foreign_H5U (P1.T6₁ l) hne) hxCol
                    ((P1.T6₁ l₀).image_sub (image_mono (hKhdl_h2_W h₀) hx2))
          · rcases hq_eq : hSeq q with ⟨lq, q1, q2⟩
            dsimp only
            by_cases hll : lq = l₀
            · subst hll
              exact Set.disjoint_left.mpr fun x hxU hx2 =>
                (P1.hUA2_cl_sub l₀ q1 q2 hxU).2 (by
                  rcases hx2 with ⟨z, hz, rfl⟩
                  have hz1 : z ∈ ((P1.dec₁ l₀).h₁ j₁₀).support :=
                    (congrArg Tower.support ((P1.dec₁ l₀).eq₂ j₁₀) ▸ Tower.child_subset _ j₂₀.1) hz
                  have hzT : z ∈ (P1.T6₁ l₀).tower.support :=
                    (congrArg Tower.support (P1.dec₁ l₀).eq₁ ▸ Tower.child_subset _ j₁₀) hz1
                  exact Or.inl ⟨z, Or.inl hzT, rfl⟩)
            · exact (H5.U_pw hll).mono
                (((P1.hUA2_cl_sub lq q1 q2).trans (sdiff_subset.trans subset_closure)).trans
                  (P0.U_clean_cl_sub_H5U lq _))
                ((image_mono (hKhdl_h2_W h₀)).trans (P1.T6₁ l₀).image_sub)
        have hUA2_cl_disj_G : ∀ j : Fin m₀, Disjoint (closure (P1.U_A2 l₀ j₁₀ j₂₀)) (range (GSeq j).disc.disc.core) := by
          intro j
          have hEqc : range (GSeq j).disc.disc.core = range (S0.cap7_gp l₀ (P1.ePlusTerm l₀ (tSeq j)).1).disc.disc.core := by
            ext y; simp [GSeq, P1.hcap7_pos_core]
          rw [hEqc]
          exact (P0.U_clean_disj_own_plus_cap7 l₀ (P1.hr1_eq l₀ ▸ j₁₀)
            (P1.ePlusTerm l₀ (tSeq j)).1 (P1.ePlusTerm l₀ (tSeq j)).2).mono_left
            ((P1.hUA2_cl_sub l₀ j₁₀ j₂₀).trans (sdiff_subset.trans subset_closure))
        have hUA2_disj_Kkeep : Disjoint (P1.U_A2 l₀ j₁₀ j₂₀) K_keep_n := by
          dsimp only [K_keep_n]
          rw [disjoint_union_right, disjoint_union_right, disjoint_union_right, disjoint_union_right]
          refine ⟨⟨⟨⟨disjoint_iUnion₂_right.mpr fun ⟨la, ta⟩ _ => ?_,
            disjoint_iUnion₂_right.mpr fun h _ => (P1.hUA1_cl_disj_UA2_cl h.1 h.2.1 h.2.2 l₀ j₁₀ j₂₀).symm.mono_left subset_closure⟩,
            disjoint_iUnion₂_right.mpr fun l _ => disjoint_iUnion_right.mpr fun hne => ?_⟩,
            disjoint_iUnion₂_right.mpr fun p _ => disjoint_iUnion₂_right.mpr fun t _ => ?_⟩,
            disjoint_iUnion₂_right.mpr fun q hq =>
              (hUA2_cl_pw_all (show h₀ ≠ hSeq q from fun h => by
                have := congrArg Fin.val (hhSeq_inj h); dsimp only [p₀] at this; omega)).mono_left subset_closure⟩
          · have hEqc : range (P1.cap7_pos la ta).disc.disc.core =
                range (S0.cap7_gp la (P1.ePlusTerm la ta).1).disc.disc.core := by
              ext y; simp [P1.hcap7_pos_core]
            rw [hEqc]
            by_cases hll : la = l₀
            · subst hll
              exact (P0.U_clean_disj_own_plus_cap7 l₀ (P1.hr1_eq l₀ ▸ j₁₀)
                (P1.ePlusTerm l₀ ta).1 (P1.ePlusTerm l₀ ta).2).mono_left
                (subset_closure.trans ((P1.hUA2_cl_sub l₀ j₁₀ j₂₀).trans (sdiff_subset.trans subset_closure)))
            · exact (P0.U_clean_disj_for_cap7 l₀ (P1.hr1_eq l₀ ▸ j₁₀) la (Ne.symm hll)
                (P1.ePlusTerm la ta).1).mono_left
                (subset_closure.trans ((P1.hUA2_cl_sub l₀ j₁₀ j₂₀).trans (sdiff_subset.trans subset_closure)))
          · have hU_H5 : P1.U_A2 l₀ j₁₀ j₂₀ ⊆ H5.U l₀ :=
              subset_closure.trans (((P1.hUA2_cl_sub l₀ j₁₀ j₂₀).trans (sdiff_subset.trans subset_closure)).trans
                (P0.U_clean_cl_sub_H5U l₀ _))
            exact Set.disjoint_left.mpr fun x hxU hxB => by
              rcases hxB with hxC | hxCol
              · exact disjoint_left.mp (H5.U_pw hne.symm) (hU_H5 hxU) (p1bStep3_t6_chart_sub_U (P1.T6₁ l) hxC)
              · exact disjoint_left.mp (close3A_t6_collar_disj_foreign_H5U (P1.T6₁ l) hne) hxCol (hU_H5 hxU)
          · generalize hSeq p = hp at t ⊢
            rcases hp with ⟨lp, p1, p2⟩
            dsimp only at t ⊢
            have hEqc : range (P1.cap7_pos lp t).disc.disc.core =
                range (S0.cap7_gp lp (P1.ePlusTerm lp t).1).disc.disc.core := by
              ext y; simp [P1.hcap7_pos_core]
            rw [hEqc]
            by_cases hll : lp = l₀
            · subst hll
              exact (P0.U_clean_disj_own_plus_cap7 l₀ (P1.hr1_eq l₀ ▸ j₁₀)
                (P1.ePlusTerm l₀ t).1 (P1.ePlusTerm l₀ t).2).mono_left
                (subset_closure.trans ((P1.hUA2_cl_sub l₀ j₁₀ j₂₀).trans (sdiff_subset.trans subset_closure)))
            · exact (P0.U_clean_disj_for_cap7 l₀ (P1.hr1_eq l₀ ▸ j₁₀) lp (Ne.symm hll)
                (P1.ePlusTerm lp t).1).mono_left
                (subset_closure.trans ((P1.hUA2_cl_sub l₀ j₁₀ j₂₀).trans (sdiff_subset.trans subset_closure)))
        -- Open room `Ω_W := ((P1.T6₁ l₀).Φ '' (P1.T6₁ l₀).W) ∩ Ω_all`!
        let Ω_W : Set M := ((P1.T6₁ l₀).Φ '' (P1.T6₁ l₀).W) ∩ Ω_all
        have hΩW_open : IsOpen Ω_W := (P1.T6₁ l₀).openV.inter hΩall_open
        have hΩW_h2 : (P1.T6₁ l₀).Φ '' ((P1.dec₁ l₀).h₂ j₁₀ j₂₀.1).support ⊆ Ω_W := fun x hx =>
          ⟨image_mono (hKhdl_h2_W h₀) hx,
           hKenv_Ωpre (Or.inr (mem_iUnion₂.mpr ⟨h₀, hhSeq_mem p₀, Or.inl (Or.inl hx)⟩)),
           fun hM => disjoint_left.mp (hMVF_disj_h2 h₀) (hM0_fr_sub_MVF hM) hx⟩
        have hG_Ωall : ∀ j : Fin m₀, range (GSeq j).disc.disc.core ⊆ Ω_all := fun j x hx =>
          ⟨hKenv_Ωpre (Or.inr (mem_iUnion₂.mpr ⟨h₀, hhSeq_mem p₀, Or.inr (mem_iUnion₂.mpr ⟨tSeq j, hs_hdl_eq j, hx⟩)⟩)),
           fun hM => disjoint_left.mp (hMVF_disj_cap7 l₀ (tSeq j)) (hM0_fr_sub_MVF hM) hx⟩
        have hUA2_Ωall : P1.U_A2 l₀ j₁₀ j₂₀ ⊆ Ω_all := fun x hx =>
          ⟨hKenv_Ωpre (Or.inr (mem_iUnion₂.mpr ⟨h₀, hhSeq_mem p₀, Or.inl (Or.inr (subset_closure hx))⟩)),
           fun hM => disjoint_left.mp (hSR_disj_UA2 h₀) (hMVF_sub_SR (hM0_fr_sub_MVF hM)) (subset_closure hx)⟩
        -- Call `close3A_clear_cap_off_handle_cap7Pos` (`Close3A_04A2`)!
        obtain ⟨C_next, hNext_open, _, hNext_gen, hNext_si, _, hNext_disj_G, hNext_disj_base0, hNext_disj_Kkeep⟩ :=
          close3A_clear_cap_off_handle_cap7Pos (P1.T6₁ l₀) (P1.dec₁ l₀) (hColShrunk₁ l₀) j₁₀ j₂₀.1
            sSeq hs_inj hs_handle GSeq hG_fin_m0 (fun j => hCap7_open_own l₀ (tSeq j))
            C_n hCn_gen (hCn_base l₀ hl0_near) ((hΔ0_disj_base_all l₀).mono_left hb_sub_Δ0fr)
            (fun j => (hMVF_disj_cap7 l₀ (tSeq j)).mono_left hbm_sub_MVF)
            hKkeep_cpt hCn_disj_Kkeep hb_disj_Kkeep hKkeep_G_fin hKkeep_disj_h2
            hΩall_open hG_Ωall hΩW_open hΩW_h2 (P1.hUA2_open l₀ j₁₀ j₂₀)
            (Set.disjoint_left.mpr fun _ hxU hxB => (P1.hUA2_cl_sub l₀ j₁₀ j₂₀ hxU).2 hxB)
            hUA2_cl_disj_G (hCn_futUA2 p₀ le_rfl).symm
            ((hSR_disj_UA2 h₀).symm.mono_right (hbm_sub_MVF.trans hMVF_sub_SR))
            hUA2_disj_Kkeep hΩall_open hCn_open Subset.rfl inter_subset_right hUA2_Ωall
            (fun K_avoid hKav_cl hKav_disj_UA2 hKav_fin N => by
              let K_av' : Set M := K_avoid ∪ Ω_allᶜ
              have hKav'_cl : IsClosed K_av' := hKav_cl.union hΩall_open.isClosed_compl
              have hKav'_disj_UA2 : Disjoint K_av' (P1.U_A2 l₀ j₁₀ j₂₀) :=
                hKav_disj_UA2.union_left ((disjoint_compl_left : Disjoint Ω_allᶜ Ω_all).mono_right hUA2_Ωall)
              have hKav'_fin : (K_av' ∩ (P1.T6₁ l₀).Φ '' (((P1.dec₁ l₀).r₃ j₁₀ j₂₀.1).surface.parametrization ''
                  ((P1.dec₁ l₀).r₃ j₁₀ j₂₀.1).surface.sites.regularInterior)).Finite := by
                refine hKav_fin.subset ?_
                rintro y ⟨hK | hnc, hyReg⟩
                · exact ⟨hK, hyReg⟩
                · exfalso; apply hnc
                  have hy_h2 : y ∈ (P1.T6₁ l₀).Φ '' ((P1.dec₁ l₀).h₂ j₁₀ j₂₀.1).support := by
                    rcases hyReg with ⟨_, ⟨x, hx, rfl⟩, rfl⟩
                    have hr3 : ((P1.dec₁ l₀).r₃ j₁₀ j₂₀.1).surface.image ⊆ ((P1.dec₁ l₀).h₂ j₁₀ j₂₀.1).support :=
                      congrArg Tower.support ((P1.dec₁ l₀).eq₃ j₁₀ j₂₀.1) ▸
                        ((P1.dec₁ l₀).r₃ j₁₀ j₂₀.1).body.trans (Tower.stage _)
                    exact ⟨_, hr3 (mem_image_of_mem _ hx.1.1), rfl⟩
                  exact (hΩW_h2 hy_h2).2
              obtain ⟨DS⟩ := P1.hDS_r3 l₀ j₁₀ j₂₀ K_av' hKav'_cl hKav'_disj_UA2 hKav'_fin N
              refine ⟨close3A_surfaceDualSpheres_mono_Udual DS ?_⟩
              rintro y ⟨hyU | hyW, hyNot⟩
              · exact ⟨Or.inl hyU, fun h => hyNot (Or.inl h)⟩
              · exact ⟨Or.inr ⟨hyW, by_contra fun hnc => hyNot (Or.inr hnc)⟩, fun h => hyNot (Or.inl h)⟩)
        refine ⟨C_next, hNext_open, hNext_gen, hNext_si.trans hCn_bal,
          hNext_disj_Kkeep.mono_right (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))),
          hNext_disj_Kkeep.mono_right (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))),
          fun l hl => ?_, fun p hp => ?_, fun q hq => ?_⟩
        · by_cases hll : l = l₀
          · subst hll; exact hNext_disj_base0
          · exact Set.disjoint_left.mpr fun x hxC hxB => Set.disjoint_left.mp hNext_disj_Kkeep hxC
              (Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨l, hl, mem_iUnion.mpr ⟨hll, hxB⟩⟩))))
        · by_cases hpn : p.1 = n
          · have hp0 : p = p₀ := Fin.ext hpn
            rw [hp0]
            refine disjoint_iUnion₂_right.mpr fun t ht => ?_
            have ht_mem : t ∈ T_p0_fin := (Set.toFinite T_p0_set).mem_toFinset.mpr ht
            let j : Fin m₀ := eT.symm ⟨t, ht_mem⟩
            have hj : tSeq j = t := congrArg Subtype.val (eT.apply_symm_apply ⟨t, ht_mem⟩)
            change Disjoint (range C_next.disc.core) (range (P1.cap7_pos l₀ t).disc.disc.core)
            rw [← hj]
            exact hNext_disj_G j
          · have hp_lt : p.1 < n := by omega
            exact Set.disjoint_left.mpr fun x hxC hxCap => Set.disjoint_left.mp hNext_disj_Kkeep hxC
              (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨p, hp_lt, hxCap⟩)))
        · exact Set.disjoint_left.mpr fun x hxC hxU => Set.disjoint_left.mp hNext_disj_Kkeep hxC
            (Or.inr (mem_iUnion₂.mpr ⟨q, hq, hxU⟩))
    obtain ⟨C_fin, hCfin_open, hCfin_gen, hCfin_bal, hCfin_unhit, hCfin_UA1, hCfin_base, hCfin_done, _⟩ :=
      hLoop r_hit le_rfl
    -- Final normal thinning of `C_fin` off `K_near_all` so ALL of `range Δ0_clean.disc.framing` avoids bases, `cap7_pos`, `U_A1`!
    let K_near_all : Set M :=
      (⋃ l ∈ L_near, (P1.T6₁ l).baseCarrier) ∪
      (⋃ a ∈ T_near, range (P1.cap7_pos a.1 a.2).disc.disc.core) ∪ K_UA1_near
    have hKnear_cpt : IsCompact K_near_all :=
      ((L_near.finite_toSet.isCompact_biUnion fun l _ => p1bStep3_t6_baseCarrier_isCompact (P1.T6₁ l)).union
        (T_near.finite_toSet.isCompact_biUnion fun a _ => isCompact_range (P1.cap7_pos a.1 a.2).disc.disc.core.continuous)).union
        hKUA1_cpt
    have hCfin_disj_Knear : Disjoint (range C_fin.disc.core) K_near_all := by
      rw [disjoint_union_right, disjoint_union_right]
      refine ⟨⟨disjoint_iUnion₂_right.mpr hCfin_base, disjoint_iUnion₂_right.mpr fun a ha => ?_⟩, hCfin_UA1⟩
      by_cases hH : termHandle a.1 a.2 ∈ H_hit
      · let p : Fin r_hit := eH.symm ⟨termHandle a.1 a.2, hH⟩
        have hp_eq : hSeq p = termHandle a.1 a.2 := congrArg Subtype.val (eH.apply_symm_apply ⟨_, hH⟩)
        refine (hCfin_done p p.2).mono_right ?_
        rw [hp_eq]
        exact subset_iUnion₂_of_subset a.2 rfl Subset.rfl
      · exact hCfin_unhit.mono_right (subset_iUnion₂_of_subset a (Finset.mem_filter.mpr ⟨ha, hH⟩) Subset.rfl)
    have hb_sub_Δ0fr' : range SR.b_m.map ⊆ range SR.Δ0.disc.framing := by
      rintro _ ⟨pa, rfl⟩; exact ⟨pa.1, SR.Δ0.disc.agrees_boundary pa⟩
    have hb_disj_Knear : Disjoint (range SR.b_m.map) K_near_all := by
      dsimp only [K_near_all]
      rw [disjoint_union_right, disjoint_union_right]
      exact ⟨⟨disjoint_iUnion₂_right.mpr fun l _ => (hΔ0_disj_base_all l).mono_left hb_sub_Δ0fr',
        disjoint_iUnion₂_right.mpr fun a _ => (hMVF_disj_cap7 a.1 a.2).mono_left hbm_sub_MVF⟩,
        disjoint_iUnion₂_right.mpr fun h _ => (hSR_disj_UA1 h).mono_left (hbm_sub_MVF.trans hMVF_sub_SR)⟩
    obtain ⟨Δ0_clean, hΔ_Knear, _, hΔ_open_sub, hΔ_core, hΔ_cm, _, _⟩ :=
      p1bStep3_thinNormal_into_open_of_core_and_bdy C_fin hKnear_cpt.isClosed.isOpen_compl
        hCfin_disj_Knear.subset_compl_right hb_disj_Knear.subset_compl_right
    have hΔ_fr_Ωpre : range Δ0_clean.disc.framing ⊆ Ω_pre := by
      rintro _ ⟨p, rfl⟩
      by_cases hp : ‖(p.1 : Euc2)‖ < 1
      · exact (hCfin_open (hΔ_open_sub ⟨p, mem_ball_zero_iff.mpr hp, rfl⟩)).1
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
        let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        have h1 : Δ0_clean.disc.framing p = SR.Δ0.disc.framing p :=
          (Δ0_clean.disc.agrees_boundary pa).trans (SR.Δ0.disc.agrees_boundary pa).symm
        rw [h1]; exact hKenv_Ωpre (Or.inl ⟨p, rfl⟩)
    have hΔ_fr_clΩ : range Δ0_clean.disc.framing ⊆ closure Ω_pre := hΔ_fr_Ωpre.trans subset_closure
    have hΔ_cm_eq : discCoreMap4D Δ0_clean.disc = discCoreMap4D C_fin.disc := funext hΔ_cm
    have hΔ_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Δ0_clean.disc.core p.1 = Δ0_clean.disc.core p.2}.Finite := by
      simpa only [hΔ_core] using hCfin_gen.dp_fin
    refine ⟨Δ0_clean,
      Set.disjoint_left.mpr (fun _ hx hM => (hCfin_open (hΔ_open_sub hx)).2 (image_subset_range _ _ hM)),
      fun x y hne hEq => by
        rw [hΔ_cm_eq]
        have hEq_m : discCoreMap4D C_fin.disc x.1 = discCoreMap4D C_fin.disc y.1 := by
          rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core, ← hΔ_core, ← hΔ_core]; exact hEq
        exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_m).mpr
          (hCfin_gen.transverse x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h)) hEq_m),
      hΔ_fin,
      fun x y z h12 h13 h23 hEq12 hEq13 => by
        have h1 := hCfin_gen.no_triple x.1 x.2 y.1 y.2 z.1 z.2
          (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core, ← hΔ_core, ← hΔ_core]; exact hEq12)
          (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core, ← hΔ_core, ← hΔ_core]; exact hEq13)
        rcases h1 with h | h | h
        · exact h12 (Subtype.ext h)
        · exact h13 (Subtype.ext h)
        · exact h23 (Subtype.ext h),
      (fab2_selfInterSignSum_eq_of_engine_equiv P.orient hCfin_gen.dp_fin hΔ_fin
        (Equiv.subtypeEquivRight fun p => by
          change (p.1 ≠ p.2 ∧ C_fin.disc.core p.1 = C_fin.disc.core p.2) ↔
            (p.1 ≠ p.2 ∧ Δ0_clean.disc.core p.1 = Δ0_clean.disc.core p.2)
          simp only [hΔ_core])
        (fun p => by simp only [hΔ_cm_eq]; rfl)).symm.trans hCfin_bal,
      Set.disjoint_left.mpr (fun _ hx hO => (hΩpre_sub46 (subset_closure (hΔ_fr_Ωpre hx))).2 hO),
      fun l => Set.disjoint_left.mpr (fun x hxΔ hxB => by
        have hl : l ∈ L_near := hLnear_fin.mem_toFinset.mpr ⟨x, hxB, hΔ_fr_clΩ hxΔ⟩
        exact hΔ_Knear hxΔ (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨l, hl, hxB⟩)))),
      fun l t => Set.disjoint_left.mpr (fun x hxΔ hxC => by
        have ha : (⟨l, t⟩ : PlusTermIdx) ∈ T_near := hTnear_fin.mem_toFinset.mpr ⟨x, hxC, hΔ_fr_clΩ hxΔ⟩
        exact hΔ_Knear hxΔ (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨⟨l, t⟩, ha, hxC⟩)))),
      fun l j₁ j₂ => Set.disjoint_left.mpr (fun x hxΔ hxU => by
        have hh : (⟨l, j₁, j₂⟩ : PlusHdl) ∈ UA1_near := hUA1near_fin.mem_toFinset.mpr ⟨x, hxU, hΔ_fr_clΩ hxΔ⟩
        exact hΔ_Knear hxΔ (Or.inr (mem_iUnion₂.mpr ⟨⟨l, j₁, j₂⟩, hh, hxU⟩))),
      fun x hx => (hΩpre_sub46 (subset_closure (hΔ_fr_Ωpre hx))).1⟩
  -- Step C: Assemble `S_clean : ∀ k i₁, P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁`!
  choose Δ0_clean hΔ_open_M hΔ_sign hΔ_fin hΔ_nt hΔ_bal hΔ_obs hΔ_base hΔ_cap7 hΔ_UA1 hΔ_mixed using hClean_one
  let S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁ :=
    fun k i₁ =>
      let i₁' : (S0.dec k).r₁.Outlet := P1.hr1_eq k ▸ i₁
      let SR := P0.S_raw k i₁'
      have hU_disj_SR : ∀ l j₁, Disjoint (P0.U_clean l j₁) SR.closedCarrier := fun l j₁ =>
        (P0.U_clean_disj_Sraw l j₁ k i₁').mono_left subset_closure
      { b_F := SR.b_F, F_patch := SR.F_patch, z_patch := SR.z_patch
        b_m := SR.b_m, Δ0 := Δ0_clean k i₁, M0 := SR.M0, V_seam := SR.V_seam
        x_end := SR.x_end, r_hit := SR.r_hit, r_z := SR.r_z, x_safe := SR.x_safe
        F_inj := SR.F_inj, F_bij := SR.F_bij
        F_range_sub := (subset_union_left.trans subset_union_left).trans (P1.hSR_in_W k i₁')
        F_disj_other_base := by
          refine Set.disjoint_left.mpr fun y hyF ⟨hyB, hyNotR2⟩ => ?_
          rcases P1.hbase_sub k hyB with hyOld | hyU
          · apply Set.disjoint_left.mp SR.F_disj_other_base hyF ⟨hyOld, ?_⟩
            intro ⟨z, hz, hzEq⟩
            apply hyNotR2
            refine ⟨z, P1.hr2_eq k i₁ ▸ hz, ?_⟩
            rw [P1.hΦ_eqOn_r1r2 k (Or.inr (mem_iUnion.mpr ⟨i₁', hz⟩))]; exact hzEq
          · rcases mem_iUnion.mp hyU with ⟨j₁, hj₁⟩
            exact Set.disjoint_left.mp (hU_disj_SR k j₁) hj₁ (Or.inr hyF)
        z_cont := SR.z_cont, z_inj := SR.z_inj, z_open_img := SR.z_open_img
        z_props := fun x => by
          have hz0 := SR.z_props x
          have hmem_r2 : ((S0.dec k).r₂ i₁').surface.parametrization
              (((S0.dec k).r₂ i₁').surface.sites.planeInclusion (SR.z_patch x)) ∈
              ((S0.dec k).r₂ i₁').surface.image := by
            have hz_src : SR.z_patch x ∈ ((S0.dec k).r₂ i₁').surface.sites.planeChartSource := by
              rw [HandleSites.planeChartSource, ((S0.dec k).r₂ i₁').surface.sites.remainingPlane_iff]
              intro p hp hm
              exact ((S0.dec k).r₂ i₁').surface.sites.remainingPlane_iff.mp hz0.1.2 p hp
                (closedDisk_mem.mpr ((closedDisk_mem.mp hm).trans (by norm_num)))
            have hz_surf : ((S0.dec k).r₂ i₁').surface.sites.planeInclusion (SR.z_patch x) ∈
                ((S0.dec k).r₂ i₁').surface.sites.surface :=
              (((S0.dec k).r₂ i₁').surface.sites.planeInclusion_mem_surface_iff hz_src).mpr
                (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz0.1.1).le)
            exact ⟨_, hz_surf, rfl⟩
          refine ⟨by rw [P1.hr2_eq k i₁]; exact hz0.1, ?_⟩
          rw [hz0.2]
          have heqΦ := (P1.hΦ_eqOn_r1r2 k (Or.inr (mem_iUnion.mpr ⟨i₁', hmem_r2⟩))).symm
          rw [heqΦ]; congr 1; rw [P1.hr2_eq k i₁]
        M_clV_sub_W := union_subset
          ((subset_union_right.trans subset_union_left).trans (P1.hSR_in_W k i₁'))
          (subset_union_right.trans (P1.hSR_in_W k i₁'))
        V_seam_open := SR.V_seam_open, V_seam_bdy := SR.V_seam_bdy
        V_seam_cpt_cl := SR.V_seam_cpt_cl, V_seam_cl_obs := SR.V_seam_cl_obs
        M0_inj := SR.M0_inj
        Δ_open_disj_M := hΔ_open_M k i₁
        Δ_sign := hΔ_sign k i₁, Δ_fin := hΔ_fin k i₁
        Δ_nt := hΔ_nt k i₁, Δ_bal := hΔ_bal k i₁, Δ_obs := hΔ_obs k i₁
        Δ_clV_disj_base := Disjoint.union_left (hΔ_base k i₁ k)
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
        range (Δ0_clean k i₁).disc.framing ∪ (P0.S_raw k (P1.hr1_eq k ▸ i₁)).mvfClosedCarrier := by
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
  refine ⟨S_clean,
    fun k i₁ l hne => Disjoint.mono_left (hSclean_car k i₁)
      (Disjoint.union_left (hΔ_base k i₁ l)
        (Disjoint.mono_right (P1.hbase_sub l) (Disjoint.union_right
          ((P0.S_raw_foreign_base k _ l hne).mono_left (hMVF_sub_closed k _))
          (disjoint_iUnion_right.mpr fun j₁ =>
            (P0.U_clean_disj_Sraw l j₁ k _).symm.mono (hMVF_sub_closed k _) subset_closure)))),
    fun k i₁ l t => Disjoint.mono_left (hSclean_car k i₁)
      (Disjoint.union_left (hΔ_cap7 k i₁ l t) (by
        have hEq : range (P1.cap7_pos l t).disc.disc.core =
            range (S0.cap7_gp l (P1.ePlusTerm l t).1).disc.disc.core := by
          ext y; simp [P1.hcap7_pos_core]
        rw [hEq]; exact P0.S_raw_MVF_disj_cap7 k _ l (P1.ePlusTerm l t).1)),
    fun k i₁ l j₁ j₂ => Disjoint.mono_left (hSclean_car k i₁)
      (Disjoint.union_left (hΔ_UA1 k i₁ l j₁ j₂)
        ((P0.U_clean_disj_Sraw l (P1.hr1_eq l ▸ j₁) k _).symm.mono
          (hMVF_sub_closed k _) ((P1.hUA1_cl_sub l j₁ j₂).trans (sdiff_subset.trans subset_closure)))),
    fun k i₁ x hx => by
      rcases hSclean_car k i₁ hx with hΔ | hM
      · exact hΔ_mixed k i₁ x hΔ
      · rw [P1.hCol_eq k]
        exact p1bStep3_mixedChain_mono (by omega) (by omega)
          (P0.S_raw_mixed k _ x (hMVF_sub_closed k _ hM))⟩

/-! ## Section 4 — Room-by-Room `4 → 2` Balanced Contraction & `k = 2` Step 1 Assembly -/

private lemma close3A_contract_sub2_caps_v2
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {S0 : P1BStep3Stage0Data C1}
    {P0 : P1BStep3Prop181Step0Data C1 S0}
    {P1 : P1BStep3Step1Piece1V2Data C1 S0 P0}
    {S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁}
    (P2 : P1BStep3Step1Piece2V2Data C1 S0 P0 P1 S_clean) :
    let A := Σ k : OG.κ, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
    ∃ Δ2 : ∀ (a : A) (s : Step1Height4Sub2Idx (P2.G4_pos a.1 a.2)),
        SmoothCap4D (step1Height4Sub2Bdy (P2.G4_pos a.1 a.2) s),
      (∀ a s, (Δ2 a s).disc.framing '' {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2} ⊆
        P2.R_room (P2.roomOf a s)) ∧
      (∀ a s, range (Δ2 a s).disc.framing ⊆
        P2.R_room (P2.roomOf a s) ∪ range (step1Height4Sub2Bdy (P2.G4_pos a.1 a.2) s).map) ∧
      Pairwise (fun p₁ p₂ : Σ a : A, Step1Height4Sub2Idx (P2.G4_pos a.1 a.2) =>
        Disjoint (range (Δ2 p₁.1 p₁.2).disc.framing) (range (Δ2 p₂.1 p₂.2).disc.framing)) ∧
      (∀ a s (u v : ClosedD2), u ≠ v → (Δ2 a s).disc.core u = (Δ2 a s).disc.core v →
        manifoldTransverseSign4D P.orient (discCoreMap4D (Δ2 a s).disc) (discCoreMap4D (Δ2 a s).disc) u.1 v.1 ≠ 0) ∧
      (∀ a s, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        (Δ2 a s).disc.core p.1 = (Δ2 a s).disc.core p.2}.Finite) ∧
      (∀ a s (u v w : ClosedD2), u ≠ v → u ≠ w → v ≠ w →
        (Δ2 a s).disc.core u = (Δ2 a s).disc.core v → (Δ2 a s).disc.core u ≠ (Δ2 a s).disc.core w) ∧
      (∀ a s, discSelfInterSignSum P.orient (Δ2 a s).disc = 0) := by
  classical
  let A := Σ k : OG.κ, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
  let SubIdx := Σ a : A, Step1Height4Sub2Idx (P2.G4_pos a.1 a.2)
  have hRoom_con : ∀ ρ : P2.RoomIdx,
      let Sρ : Set SubIdx := {p : SubIdx | P2.roomOf p.1 p.2 = ρ}
      ∃ Δρ : ∀ p : Sρ, SmoothCap4D (step1Height4Sub2Bdy (P2.G4_pos p.1.1.1 p.1.1.2) p.1.2),
        (∀ p, (Δρ p).disc.framing '' {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2} ⊆ P2.R_room ρ) ∧
        (∀ p, range (Δρ p).disc.framing ⊆
          P2.R_room ρ ∪ range (step1Height4Sub2Bdy (P2.G4_pos p.1.1.1 p.1.1.2) p.1.2).map) ∧
        Pairwise (fun p₁ p₂ : Sρ =>
          Disjoint (range (Δρ p₁).disc.framing) (range (Δρ p₂).disc.framing)) ∧
        (∀ p (u v : ClosedD2), u ≠ v → (Δρ p).disc.core u = (Δρ p).disc.core v →
          manifoldTransverseSign4D P.orient (discCoreMap4D (Δρ p).disc) (discCoreMap4D (Δρ p).disc) u.1 v.1 ≠ 0) ∧
        (∀ p, {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ (Δρ p).disc.core q.1 = (Δρ p).disc.core q.2}.Finite) ∧
        (∀ p (u v w : ClosedD2), u ≠ v → u ≠ w → v ≠ w →
          (Δρ p).disc.core u = (Δρ p).disc.core v → (Δρ p).disc.core u ≠ (Δρ p).disc.core w) ∧
        (∀ p, discSelfInterSignSum P.orient (Δρ p).disc = 0) := by
    intro ρ Sρ
    have hfinS : Finite Sρ := (P2.hRoom_fin ρ).to_subtype
    let _ : Fintype Sρ := Fintype.ofFinite Sρ
    obtain ⟨Δρ, _, _, _, hOpen, hRng, hPw, hSign, hFin, hNt, hBal⟩ :=
      p1bStep3_height2_family_balanced_contract P.orient
        (fun p : Sρ => step1Height4Sub2Grope (P2.G4_pos p.1.1.1 p.1.1.2) p.1.2)
        (fun p₁ p₂ hne => by
          by_cases ha : p₁.1.1 = p₂.1.1
          · rcases p₁ with ⟨⟨a₁, s₁⟩, _⟩; rcases p₂ with ⟨⟨a₂, s₂⟩, _⟩
            dsimp only at ha; subst ha
            exact step1Sub2_body_pw_same (P2.G4_pos a₁.1 a₁.2)
              (show s₁ ≠ s₂ from fun h => hne (Subtype.ext (Sigma.ext rfl (heq_of_eq h))))
          · exact (P2.hBody_pw ha).mono (step1Sub2_body_sub_G4 _ _) (step1Sub2_body_sub_G4 _ _))
        (fun p₁ p₂ => by
          by_cases ha : p₁.1.1 = p₂.1.1
          · rcases p₁ with ⟨⟨a₁, s₁⟩, _⟩; rcases p₂ with ⟨⟨a₂, s₂⟩, _⟩
            dsimp only at ha; subst ha
            exact (P2.hOpenCaps_disj_body a₁ a₁).mono (step1Sub2_openCaps_sub_G4 _ _) (step1Sub2_body_sub_G4 _ _)
          · exact (P2.hOpenCaps_disj_body p₁.1.1 p₂.1.1).mono (step1Sub2_openCaps_sub_G4 _ _) (step1Sub2_body_sub_G4 _ _))
        (P2.R_room ρ) (P2.hR_open ρ) (P2.hR_obs ρ) ∅ isClosed_empty
        (fun p => by simpa only [sdiff_empty] using (p.2 ▸ P2.hSub2_in_room p.1.1 p.1.2))
    exact ⟨Δρ,
      fun p => by simpa only [sdiff_empty] using hOpen p,
      fun p => by simpa only [sdiff_empty] using hRng p,
      hPw, hSign, hFin, hNt, hBal⟩
  choose Δρ hΔρ_open hΔρ_rng hΔρ_pw hΔρ_sign hΔρ_fin hΔρ_nt hΔρ_bal using hRoom_con
  refine ⟨fun a s => Δρ (P2.roomOf a s) ⟨⟨a, s⟩, rfl⟩,
    fun a s => hΔρ_open (P2.roomOf a s) ⟨⟨a, s⟩, rfl⟩,
    fun a s => hΔρ_rng (P2.roomOf a s) ⟨⟨a, s⟩, rfl⟩,
    fun p₁ p₂ hne => ?_,
    fun a s => hΔρ_sign (P2.roomOf a s) ⟨⟨a, s⟩, rfl⟩,
    fun a s => hΔρ_fin (P2.roomOf a s) ⟨⟨a, s⟩, rfl⟩,
    fun a s => hΔρ_nt (P2.roomOf a s) ⟨⟨a, s⟩, rfl⟩,
    fun a s => hΔρ_bal (P2.roomOf a s) ⟨⟨a, s⟩, rfl⟩⟩
  by_cases hR : P2.roomOf p₁.1 p₁.2 = P2.roomOf p₂.1 p₂.2
  · exact close3A_dep_room_disj (fun p : SubIdx => P2.roomOf p.1 p.2)
      (fun ρ p => range (Δρ ρ p).disc.framing) hΔρ_pw hne rfl rfl hR
  · refine Disjoint.mono (hΔρ_rng (P2.roomOf p₁.1 p₁.2) ⟨p₁, rfl⟩) (hΔρ_rng (P2.roomOf p₂.1 p₂.2) ⟨p₂, rfl⟩) ?_
    refine Disjoint.union_left (Disjoint.union_right (P2.hR_pw hR)
        ((P2.hR_disj_stage12 (P2.roomOf p₁.1 p₁.2) p₂.1.1 p₂.1.2).mono_right (step1Sub2_bdy_sub_stage12 _ _)))
      (Disjoint.union_right
        ((P2.hR_disj_stage12 (P2.roomOf p₂.1 p₂.2) p₁.1.1 p₁.1.2).symm.mono_left (step1Sub2_bdy_sub_stage12 _ _)) ?_)
    by_cases ha : p₁.1 = p₂.1
    · rcases p₁ with ⟨a₁, s₁⟩; rcases p₂ with ⟨a₂, s₂⟩
      dsimp only at ha; subst ha
      exact (step1Sub2_body_pw_same (P2.G4_pos a₁.1 a₁.2)
        (show s₁ ≠ s₂ from fun h => hne (Sigma.ext rfl (heq_of_eq h)))).mono
        (step1Height4Sub2Grope (P2.G4_pos a₁.1 a₁.2) s₁).bdry_subset_bodyCarrier
        (step1Height4Sub2Grope (P2.G4_pos a₁.1 a₁.2) s₂).bdry_subset_bodyCarrier
    · exact (P2.hBody_pw ha).mono
        ((step1Sub2_bdy_sub_stage12 _ _).trans (step1Stage12Body_sub_body _))
        ((step1Sub2_bdy_sub_stage12 _ _).trans (step1Stage12Body_sub_body _))

private lemma close3A_contract_G4_to_G7_pos_avoid_Sclean
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {S0 : P1BStep3Stage0Data C1}
    {P0 : P1BStep3Prop181Step0Data C1 S0}
    {P1 : P1BStep3Step1Piece1V2Data C1 S0 P0}
    {S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁}
    (P2 : P1BStep3Step1Piece2V2Data C1 S0 P0 P1 S_clean) :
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
  classical
  let A := Σ k : OG.κ, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
  obtain ⟨Δ2, hΔ2_open, hΔ2_rng, hΔ2_pw, hΔ2_sign, hΔ2_fin, hΔ2_nt, hΔ2_bal⟩ :=
    close3A_contract_sub2_caps_v2 P2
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
          ⋃ q : Step1Height4Sub2Idx (P2.G4_pos a.1 a.2), P2.R_room (P2.roomOf a q) := by
    refine union_subset
      (hG2_body a ▸ (step1Stage12Body_sub_body _).trans subset_union_left)
      ((hG2_caps_sub a).trans (iUnion_subset fun q => (hΔ2_rng a q).trans (union_subset
        ((subset_iUnion (fun q => P2.R_room (P2.roomOf a q)) q).trans subset_union_right)
        (((step1Sub2_bdy_sub_stage12 _ _).trans (step1Stage12Body_sub_body _)).trans subset_union_left))))
  have hG7_pw_any : ∀ a₁ a₂ : A, a₁ ≠ a₂ →
      Disjoint (G7_pos a₁.1 a₁.2).grope.carrier (G7_pos a₂.1 a₂.2).grope.carrier := fun a₁ a₂ hne => by
    refine Disjoint.union_left (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_)
    · rw [hG2_body a₁, hG2_body a₂]
      exact (P2.hBody_pw hne).mono (step1Stage12Body_sub_body _) (step1Stage12Body_sub_body _)
    · rw [hG2_body a₁]
      refine Disjoint.mono_right (hG2_caps_sub a₂) (disjoint_iUnion_right.mpr fun q =>
        Disjoint.mono_right (hΔ2_rng a₂ q) (Disjoint.union_right
          (P2.hR_disj_stage12 (P2.roomOf a₂ q) a₁.1 a₁.2).symm
          ((P2.hBody_pw hne).mono (step1Stage12Body_sub_body _)
            ((step1Sub2_bdy_sub_stage12 _ _).trans (step1Stage12Body_sub_body _)))))
    · rw [hG2_body a₂]
      refine Disjoint.mono_left (hG2_caps_sub a₁) (disjoint_iUnion_left.mpr fun q =>
        Disjoint.mono_left (hΔ2_rng a₁ q) (Disjoint.union_left
          (P2.hR_disj_stage12 (P2.roomOf a₁ q) a₂.1 a₂.2)
          ((P2.hBody_pw hne).mono ((step1Sub2_bdy_sub_stage12 _ _).trans (step1Stage12Body_sub_body _))
            (step1Stage12Body_sub_body _))))
    · refine Disjoint.mono (hG2_caps_sub a₁) (hG2_caps_sub a₂)
        (disjoint_iUnion_left.mpr fun q₁ => disjoint_iUnion_right.mpr fun q₂ =>
          @hΔ2_pw ⟨a₁, q₁⟩ ⟨a₂, q₂⟩ (fun h => hne (congrArg Sigma.fst h)))
  refine ⟨G7_pos,
    fun k t₁ t₂ hne => hG7_pw_any ⟨k, t₁⟩ ⟨k, t₂⟩ (fun h => hne (eq_of_heq (Sigma.mk.inj h).2)),
    fun k l hne t₁ t₂ => hG7_pw_any ⟨k, t₁⟩ ⟨l, t₂⟩ (fun h => hne (congrArg Sigma.fst h)),
    fun k t => ?_,
    fun k t l hne => (hG7_carrier_sub ⟨k, t⟩ |> Disjoint.mono_left)
      (Disjoint.union_left (P2.hBody_foreign_base k t l hne)
        (disjoint_iUnion_left.mpr fun q => P2.hR_disj_base _ l)),
    fun k t l j₁ => (hG7_carrier_sub ⟨k, t⟩ |> Disjoint.mono_left)
      (Disjoint.union_left (P2.hBody_disj_Sclean k t l j₁)
        (disjoint_iUnion_left.mpr fun q => P2.hR_disj_Sclean _ l j₁)),
    fun k t x hx => by
      rcases hG7_carrier_sub ⟨k, t⟩ hx with hxB | hxR
      · exact P2.hBody_mixed k t x hxB
      · rcases mem_iUnion.mp hxR with ⟨q, hxq⟩
        exact P2.hRoom_mixed ⟨k, t⟩ q x hxq⟩
  refine Set.disjoint_left.mpr fun x ⟨hxC, hxnB⟩ hxBase => ?_
  rcases hG7_carrier_sub ⟨k, t⟩ hxC with hxBody | hxR
  · have hxnB' : x ∉ range (P2.b_pos k t).map := hG7_b k t ▸ hxnB
    exact Set.disjoint_left.mp (P2.hBody_open_own k t) ⟨hxBody, hxnB'⟩ hxBase
  · rcases mem_iUnion.mp hxR with ⟨q, hxq⟩
    exact Set.disjoint_left.mp (P2.hR_disj_base _ k) hxq hxBase

set_option maxHeartbeats 1600000 in
/-- **`k = 2` Proposition 18.1 Step 1 Assembly Theorem (`step3_prop181_step1_of_two_pieces`)**:
Discharges Piece 3 (`S_raw → S_clean`) **unconditionally** via `close3A_clear_Sraw_off_cap7Pos_uncond`,
reducing literal **`P1BStep3Prop181_Step1_Half1Height2AndR6Minus`** to just **`k = 2`** pieces
(`P₁_v2` and `P₂_v2`)! -/
theorem step3_prop181_step1_of_two_pieces
    (hP1 : P1BStep3Step1Piece1V2_MinusR6AndDuals)
    (hP2 : P1BStep3Step1Piece2V2_PlusCapsToHeight4AvoidSclean) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0
  obtain ⟨P1⟩ := hP1 ε P OG D H5 C1 hCol S0 P0
  -- Execute UNCONDITIONAL Piece 3 (`S_raw → S_clean` off ALL `cap7_pos`, bases, and `closure U_A1`)!
  obtain ⟨S_clean, hSclean_foreign, hSclean_cap7, hSclean_UA1, hSclean_mixed46⟩ :=
    close3A_clear_Sraw_off_cap7Pos_uncond hCol P1
  -- Execute Piece 2 (`G4_pos`, `R_room` avoiding `S_clean`)!
  obtain ⟨P2⟩ := hP2 ε P OG D H5 C1 hCol S0 P0 P1 S_clean
    hSclean_foreign hSclean_cap7 hSclean_UA1 hSclean_mixed46
  -- Execute UNCONDITIONAL room-by-room balanced `4 → 2` contraction (`G4_pos → G7_pos` avoiding `S_clean`)!
  obtain ⟨G7_pos, hG7_pw_same, hG7_pw_cross, hG7_open_own, hG7_foreign, hG7_Sclean, hG7_mixed⟩ :=
    close3A_contract_G4_to_G7_pos_avoid_Sclean P2
  -- Unconditional `collar_L_shrunk₁` and all 4 `T6₁_dual_*` clearances!
  have hCL_sub (k : OG.κ) :
      range (P1.T6₁ k).collar.collarMap ∪ (P1.T6₁ k).Φ '' (P1.T6₁ k).L ⊆
        range (C1.T6 k).collar.collarMap ∪ (C1.T6 k).Φ '' (C1.T6 k).L :=
    union_subset (P1.hCol_eq k ▸ subset_union_left) ((P1.hL_img_sub k).trans subset_union_right)
  have hUclean_disj_colL (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) :
      Disjoint (range (P1.T6₁ k).collar.collarMap ∪ (P1.T6₁ k).Φ '' (P1.T6₁ k).L) (P0.U_clean k i₁) := by
    refine Disjoint.mono_left (hCL_sub k) ?_
    refine (P0.U_clean_disj_r1_L_col k i₁).symm.mono ?_ subset_closure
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
    refine Set.disjoint_left.mpr fun x hxD hxT => ?_
    rcases P1.hbase_sub k (Or.inl hxT) with (hxOld | hxCol) | hxU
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
  -- Unconditional `F_cont` at `(1, 4)` directly from `P0.U_clean_iness`!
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
  exact ⟨{
    T6₁ := P1.T6₁, dec₁ := P1.dec₁, collar_L_shrunk₁ := hColShrunk₁
    T6₁_dual_foreign_clear := hDual_foreign, T6₁_dual_collar_clear := hDual_collar
    T6₁_dual_outside_patch_clear := hDual_outside, T6₁_dual_higher_clear := hDual_higher
    G7_pos := G7_pos, G7_pos_pw_same := hG7_pw_same, G7_pos_pw_cross := hG7_pw_cross
    G7_pos_open_own := hG7_open_own, G7_pos_foreign_base := hG7_foreign, G7_pos_mixed := hG7_mixed
    S_clean := S_clean
    S_clean_foreign_base := hSclean_foreign
    S_clean_disj_G7_pos := fun k i₁ l s => (hG7_Sclean l s k i₁).symm
    S_clean_mixed := fun k i₁ x hx =>
      p1bStep3_mixedChain_mono (by omega) (by omega) (hSclean_mixed46 k i₁ x hx)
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

end CloseP3AndAssemblyK2

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.close3A_clear_Sraw_off_cap7Pos_uncond
#print axioms Poincare4DModern.Core.step3_prop181_step1_of_two_pieces
