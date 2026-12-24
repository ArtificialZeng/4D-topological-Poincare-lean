import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirectV2_Audit_01_SeamCheck4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_InnerGlue4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_PushDownStage14D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4BodyPush_Stage3Gauge4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2B — 2nd-Level Top-Down Reduction (`OAI_SwarmP1BDirect_Step2_Sub2Reduction4D`)

Implements the Msg 10 §3 (04:25Z) 2nd-level top-down reduction for Step 2 Sublemma 2B,
explicitly addressing:
1. Finding W1 (`audit_p1bStep2_b6_dual_clear_admits_2disk_tangency`, `52,422`): receives Step 2's
   already-compiled `R6 : ∀ k, P1BDirectRerootedSixLevelRim D H5 k` witness (`SixLevelRim4D`).
2. Non-spin / `π₁(SO(4)) = ℤ/2` Stage-6 framing twist (Freedman–Quinn §1.3; cf.
   `l4LDC_singlePreOutletCap_winding_even`): defines `P1BDirectV2Step2Sub2_CapsFromRimWithGauge`,
   which allows localized Stage-6 `swarmNormalGauge` re-charting `T6 → T6_tw` preserving `tower`,
   `baseCarrier`, `L`, `collar`, `D_o`, `U_mod`, all 4 `D.Q.dual` clearances, and
   `P1BDirectV2RouteAExtra2`.

## Explicit Wiring of All 4 Already-Gated Step 2 Component Lemmas
| Already-gated Step 2 lemma | Gated row / visited | 2nd-level sublemma wiring it |
| :-- | :-- | :-- |
| `p1bStep2_cap_genPos_with_tower` | L95 (`52,229`) | `P1BDirectV2Step2B_Sub1_BodyClear` (`BodyClear4D`) |
| `p1bStep2_pushDown_tower_to_root` | L94 (`52,240`) | `P1BDirectV2Step2B_Sub1_BodyClear` & `P1BDirectV2Step2B_Sub3b_ClearTwistedStage6Hits` (via `p1bStep2_pushDown_tower_to_stage1` / `p1bStep2_pushDown_stage6_hits_to_stage1_pairs`) |
| `p1bStep2_restrict_smoothCap_inner` | L104 (`37,979`) | `P1BDirectV2Step2B_Sub1_BodyClear` (`l = k`) & `P1BDirectV2Step2B_Sub3b_ClearTwistedStage6Hits` |
| `p1bStep2_glue_inner_smoothCap` | L105 (`38,683`) | `P1BDirectV2Step2B_Sub3b_ClearTwistedStage6Hits` (`BoundaryTwist4D`) |

## The 5 Named 2nd-Level Sublemmas (`P1BDirectV2Step2BSublemmasHyp`)
1. `P1BDirectV2Step2B_Sub1_BodyClear`: builds balanced, generic, body-clear, `p1bEps1`-controlled
   Level-7 smooth caps `P1BStep2BalancedBodyClearCap` (using `InitialCaps4D`, `CollarPush4D`,
   `p1bStep2_cap_genPos_with_tower`, `p1bStep2_pushDown_tower_to_root`, `Stage1Clear4D`,
   `p1bStep2_restrict_smoothCap_inner`, and `l4Disk_balance_selfInter_by_kinks`).
2. `P1BDirectV2Step2B_Sub2_Stage6GaugeTwist`: applies `l4BodyPush_stage3_handleGauge` +
   `l4BodyPush_surfaceGauge_openDiffeo` across all Stage-6 surfaces of `R6 k` for any prescribed
   integer twist family `m`, preserving `tower`, `baseCarrier`, all 4 `D.Q.dual` clearances, and
   `P1BDirectV2RouteAExtra2`.
3. `P1BDirectV2Step2B_Sub3a_RodriguesBoundaryTwist`: explicit `ℝ³` Rodrigues upper-hemisphere
   boundary twist matching `T6_tw.Φ ∘ bc.chart` with exact null normal-framing winding (`θ`),
   preserving `discSelfInterSignSum = 0` and introducing only finite simple transverse
   regular-interior hits on Stage 6 strictly inside `{‖u‖ < r_in}`.
4. `P1BDirectV2Step2B_Sub3b_ClearTwistedStage6Hits`: restricts (`p1bStep2_restrict_smoothCap_inner`),
   pushes Stage-6 hits down to opposite-sign Stage-1 pairs (`p1bStep2_pushDown_stage6_hits_to_stage1_pairs`
   ← `p1bStep2_pushDown_tower_to_root`), clears paired Stage-1 hits with `Δ discSelfInterSignSum = 0`
   (`p1bStep2_stage1_clear_paired_hits_preserving_signSum`), and re-glues (`p1bStep2_glue_inner_smoothCap`),
   preserving the exact null-winding angle lift `θ` up to `c_norm > 0`.
5. `P1BDirectV2Step2B_Sub4_OutletDiskAndProperThin`: blends the collar via
   `l4Disk_outletDisk_of_balanced_angleLift` and properly thins via
   `SmoothCap4D.sep_thinProperIntoOpen` to emit `SwarmLevel4OutletDisk` with `cap7_open_disj_base`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

/-! ## Section 1 — Terminal Casting & Stage-6 Site Indexing Helpers -/

section TerminalHelpers

/-- Transport a `Tower.Terminal` across a `Tower` equality. -/
def p1bStep2_castTerminal {T₁ T₂ : Tower} (h : T₁ = T₂) (t : T₁.Terminal) : T₂.Terminal :=
  h ▸ t

lemma p1bStep2_castTerminal_boundary {T₁ T₂ : Tower} (h : T₁ = T₂) (t : T₁.Terminal) :
    T₂.terminalBoundary (p1bStep2_castTerminal h t) = T₁.terminalBoundary t := by
  subst h; rfl

lemma p1bStep2_castTerminal_symm {T₁ T₂ : Tower} (h : T₁ = T₂) (t : T₂.Terminal) :
    p1bStep2_castTerminal h (p1bStep2_castTerminal h.symm t) = t := by
  subst h; rfl

lemma p1bStep2_castTerminal_left {T₁ T₂ : Tower} (h : T₁ = T₂) (t : T₁.Terminal) :
    p1bStep2_castTerminal h.symm (p1bStep2_castTerminal h t) = t := by
  subst h; rfl

/-- For a `.partiallyCapped` tower stage `st`, every outlet has `TorusFactor.second`. -/
lemma p1bStep2_partiallyCapped_outlet_snd {st : TowerStage .partiallyCapped} (o : st.Outlet) :
    o.1.2 = .second :=
  o.2.resolve_left (by decide)

/-- Canonical Stage-6 `(s, p)` decomposition of a terminal outlet `t : E.T6.tower.Terminal`. -/
def p1bStep2_terminalStage6Site
    {ε : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} (E : P1BDirectRerootedSixLevelExtra D H5 k)
    (t : E.T6.tower.Terminal) :
    Σ s : E.B_tower.Terminal, (E.stage6 s).surface.sites.sites :=
  let pair := l4ro_extendTerminalEquiv E.B_tower E.stage6 (p1bStep2_castTerminal E.tower_eq t)
  ⟨pair.1, pair.2.1.1⟩

/-- Inverse: build a `E.T6.tower.Terminal` from a Stage-6 terminal `s` and handle site `p`. -/
def p1bStep2_stage6SiteTerminal
    {ε : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} (E : P1BDirectRerootedSixLevelExtra D H5 k)
    (s : E.B_tower.Terminal) (p : (E.stage6 s).surface.sites.sites) :
    E.T6.tower.Terminal :=
  p1bStep2_castTerminal E.tower_eq.symm
    ((l4ro_extendTerminalEquiv E.B_tower E.stage6).symm ⟨s, ⟨(p, .second), Or.inr rfl⟩⟩)

lemma p1bStep2_stage6SiteTerminal_left
    {ε : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} (E : P1BDirectRerootedSixLevelExtra D H5 k)
    (t : E.T6.tower.Terminal) :
    p1bStep2_stage6SiteTerminal E (p1bStep2_terminalStage6Site E t).1
      (p1bStep2_terminalStage6Site E t).2 = t := by
  dsimp only [p1bStep2_stage6SiteTerminal, p1bStep2_terminalStage6Site]
  set t' := p1bStep2_castTerminal E.tower_eq t
  set pair := l4ro_extendTerminalEquiv E.B_tower E.stage6 t'
  have ho : (⟨(pair.2.1.1, TorusFactor.second), Or.inr rfl⟩ : (E.stage6 pair.1).Outlet) = pair.2 :=
    Subtype.ext (Prod.ext rfl (p1bStep2_partiallyCapped_outlet_snd pair.2).symm)
  have hp : (⟨pair.1, ⟨(pair.2.1.1, TorusFactor.second), Or.inr rfl⟩⟩ :
      Σ s : E.B_tower.Terminal, (E.stage6 s).Outlet) = pair :=
    Sigma.ext rfl (heq_of_eq ho)
  rw [hp, Equiv.symm_apply_apply]
  exact p1bStep2_castTerminal_left E.tower_eq t

lemma p1bStep2_terminalBoundary_eq_stage6_outgoing
    {ε : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} (E : P1BDirectRerootedSixLevelExtra D H5 k)
    (t : E.T6.tower.Terminal) :
    E.T6.tower.terminalBoundary t =
      (E.stage6 (p1bStep2_terminalStage6Site E t).1).surface.outgoingBoundary
        ((p1bStep2_terminalStage6Site E t).2, .second) := by
  rw [← p1bStep2_castTerminal_boundary E.tower_eq t]
  rw [l4ro_extendTerminalEquiv_boundary E.B_tower E.stage6]
  unfold TowerStage.outletCircle
  exact congrArg (E.stage6 _).surface.outgoingBoundary
    (Prod.ext rfl (p1bStep2_partiallyCapped_outlet_snd _))

end TerminalHelpers

/-! ## Section 2 — Enriched Step 2B Intermediate Data Records -/

section Step2BRecords

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- **Sublemma 2B.1 output**: Generic, balanced (`discSelfInterSignSum = 0`), body-clear,
two-sided collar-matching smooth Level-7 cap inside an open `p1bEps1 ε`-controlled room `Ω_star`
containing `H5.U k ∪ range (D.Q.dual k).framing` and avoiding `OG.obstacleWExt` and all foreign
`(R6 l).extra.T6.baseCarrier` (`l ≠ k`). -/
structure P1BStep2BalancedBodyClearCap
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (R6 : ∀ l, P1BDirectRerootedSixLevelRim D H5 l)
    (k : OG.κ) (t : (R6 k).extra.T6.tower.Terminal) where
  b : FramedDiskBoundary M OG.obstacleWExt
  C : SmoothCap4D b
  Ω_star : Set M
  Ω_open : IsOpen Ω_star
  Ω_ctrl : HasControlDiameter r (p1bEps1 ε) Ω_star
  Ω_disj_obs : Disjoint Ω_star OG.obstacleWExt
  Ω_disj_foreign : ∀ l, l ≠ k → Disjoint Ω_star (R6 l).extra.T6.baseCarrier
  U_sub_Ω : H5.U k ⊆ Ω_star
  dual_sub_Ω : range (D.Q.dual k).framing ⊆ Ω_star
  framing_sub_Ω : range C.disc.framing ⊆ Ω_star
  d : ℝ
  R : ℝ
  hd_pos : 0 < d
  hd_lt1 : d < 1
  hR_gt1 : 1 < R
  collar_match : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
    C.disc.extMap (euc2ProdToEuc4 (u, 0)) =
      ((R6 k).extra.T6.Φ ∘ ((R6 k).extra.T6.tower.terminalBoundary t).chart ∘
        complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0))
  collar_reg : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C.disc.extMap)
        (euc2ProdToEuc4 (u, 0)))
  generic : P1BStep2GenericCap P.orient C
  balanced : discSelfInterSignSum P.orient C.disc = 0
  open_core_disj_own : ∀ u : Euc2, ‖u‖ < 1 →
    discCoreMap4D C.disc u ∉ (R6 k).extra.T6.baseCarrier

/-- **Sublemma 2B.2 output**: Localized Stage-6 `swarmNormalGauge` re-charting `T6_tw` of
`(R6 k).extra.T6` realizing prescribed integer degree vector `m s p` on every Stage-6 `.second`
generating circle, preserving `tower`, `baseCarrier`, `L`, `collar`, `D_o`, `U_mod`, all 4
`D.Q.dual` clearances, and `P1BDirectV2RouteAExtra2`. -/
structure P1BStep2TwistedSixLevel
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    {k : OG.κ} (ER : P1BDirectRerootedSixLevelRim D H5 k)
    (m : ER.extra.B_tower.Terminal → ScaledDisk → ℤ) where
  T6_tw : P1BDirectRerootedSixLevel D H5.U k
  h : ∀ s : ER.extra.B_tower.Terminal, (ER.extra.stage6 s).surface.sites.ambientSurface → unitCircle
  h_smooth : ∀ s v, SmoothAt (h s) v
  hh : ∀ s, Continuous (h s)
  tower_eq : T6_tw.tower = ER.extra.T6.tower
  L_eq : T6_tw.L = ER.extra.T6.L
  collar_eq : T6_tw.collar.collarMap = ER.extra.T6.collar.collarMap
  baseCarrier_eq : T6_tw.baseCarrier = ER.extra.T6.baseCarrier
  W_sub : T6_tw.W ⊆ ER.extra.T6.W
  image_sub_old : T6_tw.Φ '' T6_tw.W ⊆ ER.extra.T6.Φ '' ER.extra.T6.W
  phi_eq_on_base : EqOn T6_tw.Φ ER.extra.T6.Φ (ER.extra.T6.tower.support ∪ ER.extra.T6.L)
  dual_foreign_clear : ∀ l, l ≠ k → Disjoint (range (D.Q.dual l).framing) T6_tw.baseCarrier
  dual_collar_clear : Disjoint (range (D.Q.dual k).framing) (range T6_tw.collar.collarMap)
  dual_outside_patch_clear :
    Disjoint ((D.Q.dual k).framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range (D.Q.patch k)})
      (T6_tw.Φ '' (T6_tw.tower.support ∪ T6_tw.L))
  dual_higher_clear : ∀ (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
    T6_tw.tower = Tower.attach r₁ h₁ →
    ∀ i : r₁.Outlet, Disjoint (range (D.Q.dual k).framing) (T6_tw.Φ '' (h₁ i).support)
  dual_L_clear : Disjoint (range (D.Q.dual k).framing) (T6_tw.Φ '' T6_tw.L)
  stage1_patch_core_iff : ∀ (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
    T6_tw.tower = Tower.attach r₁ h₁ →
    ∀ (w v : Euc2), ‖w - D.Q.hitBase k‖ ≤ D.Q.patchRadius k → ‖v‖ ≤ 1 →
      ((D.G_W k).stage1.baseMap (euc2ProdToEuc4 (w, v)) ∈ T6_tw.Φ '' r₁.surface.image ↔ v = 0)
  h_gen : ∀ s, ∀ p ∈ (ER.extra.stage6 s).surface.sites.sites,
    h s ∘ (ER.extra.stage6 s).surface.sites.generatingCircle p .second =
      l4BodyPush_localizedCirclePow (m s p)
  outlet_germ : ∀ s (p : (ER.extra.stage6 s).surface.sites.sites),
    (T6_tw.Φ ∘ ((ER.extra.stage6 s).surface.outgoingBoundary (p, .second)).chart) =ᶠ[𝓝ˢ attachingCircle]
      (ER.extra.T6.Φ ∘ (ER.extra.stage6 s).surface.chart ∘ swarmNormalGauge (h s) (hh s) ∘
        (ER.extra.stage6 s).surface.sites.outletChart p.1 .second 1)

/-- **Sublemma 2B.3a output**: Smooth balanced cap after explicit Rodrigues upper-hemisphere
boundary twist matching `TW.T6_tw.Φ ∘ bc.chart` with null normal-framing angle lift `θ`,
Stage 1 and `collar ∪ L` completely clear, and good finite transverse higher-stage (Stage-6) hits
strictly inside `{‖u‖ < r_in}` ready for `p1bStep2_restrict_smoothCap_inner` +
`p1bStep2_pushDown_stage6_hits_to_stage1_pairs` + `p1bStep2_stage1_clear_paired_hits_preserving_signSum`
+ `p1bStep2_glue_inner_smoothCap`. -/
structure P1BStep2TwistedStage6HitCap
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (R6 : ∀ l, P1BDirectRerootedSixLevelRim D H5 l)
    {k : OG.κ} {m : (R6 k).extra.B_tower.Terminal → ScaledDisk → ℤ}
    (TW : P1BStep2TwistedSixLevel D H5 (R6 k) m)
    (t : TW.T6_tw.tower.Terminal) where
  b : FramedDiskBoundary M OG.obstacleWExt
  C : SmoothCap4D b
  Ω_star : Set M
  Ω_open : IsOpen Ω_star
  Ω_ctrl : HasControlDiameter r (p1bEps1 ε) Ω_star
  Ω_disj_obs : Disjoint Ω_star OG.obstacleWExt
  Ω_disj_foreign : ∀ l, l ≠ k → Disjoint Ω_star (R6 l).extra.T6.baseCarrier
  U_sub_Ω : H5.U k ⊆ Ω_star
  dual_sub_Ω : range (D.Q.dual k).framing ⊆ Ω_star
  framing_sub_Ω : range C.disc.framing ⊆ Ω_star
  U_col : Set Euc4
  V_col : Set M
  Φ_inv : M → Euc4
  hUcol_o : IsOpen U_col
  hVcol_o : IsOpen V_col
  d : ℝ
  r_in : ℝ
  R : ℝ
  ε_col : ℝ
  hd_pos : 0 < d
  hd_rin : d < r_in
  hrin_lt1 : r_in < 1
  hR_gt1 : 1 < R
  hεcol : 0 < ε_col
  hAnn_sub_U : {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R ∧
    ‖(euc4ToEuc2Prod q).2‖ < ε_col} ⊆ U_col
  hΦcol_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
    (TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col
  hΦcol_bij : ∀ q ∈ U_col, Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t).chart ∘
        complexTwoToEuc4CLE_A8.symm) q) ∘
      (TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm)) q)
  hΦcol_maps : MapsTo
    (TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col V_col
  hΦinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col
  hΦ_left : ∀ q ∈ U_col, Φ_inv
    ((TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) q) = q
  hΦ_right : ∀ y ∈ V_col,
    (TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm)
      (Φ_inv y) = y
  collar_match : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
    C.disc.extMap (euc2ProdToEuc4 (u, 0)) =
      (TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t).chart ∘
        complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0))
  collar_reg : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C.disc.extMap)
        (euc2ProdToEuc4 (u, 0)))
  generic : P1BStep2GenericCap P.orient C
  balanced : discSelfInterSignSum P.orient C.disc = 0
  θ : Euc2 → ℝ
  A_det_pos : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
    0 < LinearMap.det
      (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap
  θ_cd : ContDiffOn ℝ ∞ θ {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R}
  θ_cos : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
    let A := normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C.disc.extMap) (euc2ProdToEuc4 (u, 0)))
    Real.cos (θ u) = A (euc2BasisFun 0) 0 /
      Real.sqrt ((A (euc2BasisFun 0) 0) ^ 2 + (A (euc2BasisFun 0) 1) ^ 2)
  θ_sin : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
    let A := normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C.disc.extMap) (euc2ProdToEuc4 (u, 0)))
    Real.sin (θ u) = A (euc2BasisFun 0) 1 /
      Real.sqrt ((A (euc2BasisFun 0) 0) ^ 2 + (A (euc2BasisFun 0) 1) ^ 2)
  outer_ann_disj_base : ∀ u : Euc2, r_in ≤ ‖u‖ → ‖u‖ < 1 →
    discCoreMap4D C.disc u ∉ (R6 k).extra.T6.baseCarrier
  outer_ann_disj_dual :
    Disjoint (C.disc.core '' {w : ClosedD2 | r_in ≤ ‖w.1‖}) (range (D.Q.dual k).framing)
  core_disj_outer : ∀ u : Euc2, ‖u‖ ≤ d →
    discCoreMap4D C.disc u ∉ C.disc.core '' {w : ClosedD2 | r_in ≤ ‖w.1‖}
  collar_L_clear :
    Disjoint (range C.disc.core)
      (range (R6 k).extra.T6.collar.collarMap ∪ (R6 k).extra.T6.Φ '' (R6 k).extra.T6.L)
  stage1_clear : ∀ (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
    (R6 k).extra.T6.tower = Tower.attach r₁ h₁ →
    Disjoint (range C.disc.core) ((R6 k).extra.T6.Φ '' r₁.surface.image)
  inner_good_hits : ∀ {b_in : FramedDiskBoundary M OG.obstacleWExt} (C_in : SmoothCap4D b_in)
    {ρ_s : ℝ}, 0 < ρ_s →
    (∀ z : Euc4, C_in.disc.extMap z =
      C.disc.extMap (euc2ProdToEuc4 (r_in • (euc4ToEuc2Prod z).1, ρ_s • (euc4ToEuc2Prod z).2))) →
    P1BStep2GoodTowerHits P.orient C_in (R6 k).extra.T6.tower (R6 k).extra.T6.Φ

/-- **Sublemma 2B.3b output**: Balanced, generic, body-clear, null-winding (`θ` angle lift) smooth
Level-7 cap ready for `l4Disk_outletDisk_of_balanced_angleLift` + `SmoothCap4D.sep_thinProperIntoOpen`. -/
structure P1BStep2NullWindingBodyClearCap
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (R6 : ∀ l, P1BDirectRerootedSixLevelRim D H5 l)
    {k : OG.κ} {m : (R6 k).extra.B_tower.Terminal → ScaledDisk → ℤ}
    (TW : P1BStep2TwistedSixLevel D H5 (R6 k) m)
    (t : TW.T6_tw.tower.Terminal) where
  b : FramedDiskBoundary M OG.obstacleWExt
  C : SmoothCap4D b
  Ω_star : Set M
  Ω_open : IsOpen Ω_star
  Ω_ctrl : HasControlDiameter r (p1bEps1 ε) Ω_star
  Ω_disj_obs : Disjoint Ω_star OG.obstacleWExt
  Ω_disj_foreign : ∀ l, l ≠ k → Disjoint Ω_star (R6 l).extra.T6.baseCarrier
  core_sub_Ω : range C.disc.core ⊆ Ω_star
  U_col : Set Euc4
  V_col : Set M
  Φ_inv : M → Euc4
  hUcol_o : IsOpen U_col
  hVcol_o : IsOpen V_col
  d : ℝ
  R : ℝ
  ε_col : ℝ
  hd_pos : 0 < d
  hd_lt1 : d < 1
  hR_gt1 : 1 < R
  hεcol : 0 < ε_col
  hAnn_sub_U : {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R ∧
    ‖(euc4ToEuc2Prod q).2‖ < ε_col} ⊆ U_col
  hΦcol_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
    (TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col
  hΦcol_bij : ∀ q ∈ U_col, Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t).chart ∘
        complexTwoToEuc4CLE_A8.symm) q) ∘
      (TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm)) q)
  hΦcol_maps : MapsTo
    (TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col V_col
  hΦinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col
  hΦ_left : ∀ q ∈ U_col, Φ_inv
    ((TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) q) = q
  hΦ_right : ∀ y ∈ V_col,
    (TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm)
      (Φ_inv y) = y
  collar_match : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
    C.disc.extMap (euc2ProdToEuc4 (u, 0)) =
      (TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t).chart ∘
        complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0))
  generic : P1BStep2GenericCap P.orient C
  balanced : discSelfInterSignSum P.orient C.disc = 0
  open_core_disj_own : ∀ u : Euc2, ‖u‖ < 1 →
    discCoreMap4D C.disc u ∉ TW.T6_tw.baseCarrier
  θ : Euc2 → ℝ
  A_det_pos : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
    0 < LinearMap.det
      (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap
  θ_cd : ContDiffOn ℝ ∞ θ {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R}
  θ_cos : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
    let A := normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C.disc.extMap) (euc2ProdToEuc4 (u, 0)))
    Real.cos (θ u) = A (euc2BasisFun 0) 0 /
      Real.sqrt ((A (euc2BasisFun 0) 0) ^ 2 + (A (euc2BasisFun 0) 1) ^ 2)
  θ_sin : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
    let A := normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C.disc.extMap) (euc2ProdToEuc4 (u, 0)))
    Real.sin (θ u) = A (euc2BasisFun 0) 1 /
      Real.sqrt ((A (euc2BasisFun 0) 0) ^ 2 + (A (euc2BasisFun 0) 1) ^ 2)

end Step2BRecords

/-! ## Section 3 — Gauge-Aware Step 2B Target & 5 Named 2nd-Level Sublemmas -/

section Step2BSublemmas

/-- Gauge-aware Step 2B target: given `R6 : ∀ k, P1BDirectRerootedSixLevelRim D H5 k`, produces a
complete `C1 : P1BDirectOneStoreyCappedTowerV2 D H5` preserving `tower` and `baseCarrier` for every
`k` (allowing localized Stage-6 `swarmNormalGauge` twisting `T6 → T6_tw` for non-spin / odd-parity
boundary twists) and exporting `P1BDirectV2RouteAExtra2`. -/
def P1BDirectV2Step2Sub2_CapsFromRimWithGauge : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (R6 : ∀ k, P1BDirectRerootedSixLevelRim D H5 k),
    ∃ C1 : P1BDirectOneStoreyCappedTowerV2 D H5,
      (∀ k, (C1.T6 k).tower = (R6 k).extra.T6.tower ∧
        (C1.T6 k).baseCarrier = (R6 k).extra.T6.baseCarrier) ∧
      P1BDirectV2RouteAExtra2 ε P OG D H5 C1

/-- **2nd-level Sublemma 2B.1 (`BodyClear4D`)**: Wires `p1bStep2_cap_genPos_with_tower`,
`p1bStep2_pushDown_tower_to_root`, `p1bStep2_restrict_smoothCap_inner`, `CollarPush4D`,
`Stage1Clear4D`, and `l4Disk_balance_selfInter_by_kinks`. -/
def P1BDirectV2Step2B_Sub1_BodyClear : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (R6 : ∀ l, P1BDirectRerootedSixLevelRim D H5 l)
    (k : OG.κ) (t : (R6 k).extra.T6.tower.Terminal),
    Nonempty (P1BStep2BalancedBodyClearCap D H5 R6 k t)

/-- **2nd-level Sublemma 2B.2 (`Stage6Gauge4D`)**: Localized Stage-6 `swarmNormalGauge` twisting
preserving `tower`, `baseCarrier`, all 4 `D.Q.dual` clearances, and `P1BDirectV2RouteAExtra2`. -/
def P1BDirectV2Step2B_Sub2_Stage6GaugeTwist : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    {k : OG.κ} (ER : P1BDirectRerootedSixLevelRim D H5 k)
    (m : ER.extra.B_tower.Terminal → ScaledDisk → ℤ),
    Nonempty (P1BStep2TwistedSixLevel D H5 ER m)

/-- **2nd-level Sublemma 2B.3a (`BoundaryTwist4D` — Rodrigues model)**: For each balanced body-clear
cap `BC`, chooses its exact integer boundary-twist degree `m_t : ℤ` and, given ANY Stage-6 gauge
twist `TW` matching `m_t` at `t`'s Stage-6 site, produces a balanced, null-winding cap with good
finite transverse Stage-6 hits strictly inside `{‖u‖ < r_in}`. -/
def P1BDirectV2Step2B_Sub3a_RodriguesBoundaryTwist : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (R6 : ∀ l, P1BDirectRerootedSixLevelRim D H5 l)
    (k : OG.κ) (t : (R6 k).extra.T6.tower.Terminal)
    (_BC : P1BStep2BalancedBodyClearCap D H5 R6 k t),
    ∃ m_t : ℤ,
      ∀ (m : (R6 k).extra.B_tower.Terminal → ScaledDisk → ℤ),
        m (p1bStep2_terminalStage6Site (R6 k).extra t).1
          (p1bStep2_terminalStage6Site (R6 k).extra t).2.1 = m_t →
        ∀ (TW : P1BStep2TwistedSixLevel D H5 (R6 k) m),
          Nonempty (P1BStep2TwistedStage6HitCap D H5 R6 TW
            (p1bStep2_castTerminal TW.tower_eq.symm t))

/-- **2nd-level Sublemma 2B.3b (`BoundaryTwist4D` — sign-preserving push-down & inner glue)**:
Wires `p1bStep2_restrict_smoothCap_inner`, `p1bStep2_pushDown_tower_to_root` (via
`p1bStep2_pushDown_stage6_hits_to_stage1_pairs`), `p1bStep2_stage1_clear_paired_hits_preserving_signSum`,
and `p1bStep2_glue_inner_smoothCap` to clear Stage-6 hits preserving `balanced = 0` and the exact
null-winding angle lift `θ` (up to `c_norm > 0` via `p1bStep2_euc2BallDiffeo_fderiv_zero`). -/
def P1BDirectV2Step2B_Sub3b_ClearTwistedStage6Hits : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (R6 : ∀ l, P1BDirectRerootedSixLevelRim D H5 l)
    {k : OG.κ} {m : (R6 k).extra.B_tower.Terminal → ScaledDisk → ℤ}
    (TW : P1BStep2TwistedSixLevel D H5 (R6 k) m)
    (t : TW.T6_tw.tower.Terminal),
    P1BStep2TwistedStage6HitCap D H5 R6 TW t →
    Nonempty (P1BStep2NullWindingBodyClearCap D H5 R6 TW t)

/-- **2nd-level Sublemma 2B.4 (`Stage6Gauge4D` / `OutletThin4D`)**: Upgrades any
`P1BStep2NullWindingBodyClearCap` into a literal `SwarmLevel4OutletDisk` with
`cap7_open_disj_base`, `cap7_foreign_base`, `cap7_disj_obs`, and `cap7_small` via
`l4Disk_outletDisk_of_balanced_angleLift` and `SmoothCap4D.sep_thinProperIntoOpen`. -/
def P1BDirectV2Step2B_Sub4_OutletDiskAndProperThin : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (R6 : ∀ l, P1BDirectRerootedSixLevelRim D H5 l)
    {k : OG.κ} {m : (R6 k).extra.B_tower.Terminal → ScaledDisk → ℤ}
    (TW : P1BStep2TwistedSixLevel D H5 (R6 k) m)
    (t : TW.T6_tw.tower.Terminal),
    P1BStep2NullWindingBodyClearCap D H5 R6 TW t →
    ∃ F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        (TW.T6_tw.tower.terminalBoundary t) TW.T6_tw.Φ (TW.T6_tw.D_o t) (TW.T6_tw.U_mod t),
      (∀ l, Disjoint (F.disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (R6 l).extra.T6.baseCarrier) ∧
      (∀ l, k ≠ l → Disjoint (range F.disc.disc.framing) (R6 l).extra.T6.baseCarrier) ∧
      Disjoint (range F.disc.disc.framing) OG.obstacleWExt ∧
      HasControlDiameter r (p1bEps1 ε) (range F.disc.disc.framing)

/-- Bundled 5-sublemma hypothesis for Step 2B (`P1BDirectV2Step2Sub2_CapsFromRimWithGauge`). -/
def P1BDirectV2Step2BSublemmasHyp : Prop :=
  P1BDirectV2Step2B_Sub1_BodyClear ∧
  P1BDirectV2Step2B_Sub2_Stage6GaugeTwist ∧
  P1BDirectV2Step2B_Sub3a_RodriguesBoundaryTwist ∧
  P1BDirectV2Step2B_Sub3b_ClearTwistedStage6Hits ∧
  P1BDirectV2Step2B_Sub4_OutletDiskAndProperThin

/-! ### Section 3.1 — Verified References to All 4 Already-Gated Step 2 Components -/

/-- Explicit bundle confirming all 4 already-gated Step 2 component theorems (`L94`, `L95`, `L104`,
`L105`) are live, type-checked, standard-axiom dependencies in this reduction module:
- `p1bStep2_pushDown_tower_to_root` (`L94`, `52,240`)
- `p1bStep2_cap_genPos_with_tower` (`L95`, `52,229`)
- `p1bStep2_restrict_smoothCap_inner` (`L104`, `37,979`)
- `p1bStep2_glue_inner_smoothCap` (`L105`, `38,683`) -/
theorem p1bStep2_gated_four_components_ready :
    (∀ {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        (orient : SmoothOrientation4D M) {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
        {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M},
        IsOpen W_amb →
        ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb →
        InjOn Φ_emb W_amb →
        (∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y)) →
        (T : Tower) → ∀ {m : StageType} (r : TowerStage m) (h : r.Outlet → Tower),
        T = Tower.attach r h → T.Admissible → T.support ⊆ W_amb →
        ∀ (C : SmoothCap4D b) {Ω_room Z_ext O_bdy X_ext : Set M},
        IsOpen Ω_room → Φ_emb '' T.support ⊆ Ω_room →
        IsOpen O_bdy → range b.map ⊆ O_bdy →
        O_bdy ⊆ Z_ext → K_obs ⊆ Z_ext →
        Disjoint (closure Z_ext) (Φ_emb '' p1bStep2_towerActiveAboveRoot T) →
        X_ext.Finite → Disjoint X_ext (Φ_emb '' p1bStep2_towerAboveRoot T) →
        P1BStep2GenericCap orient C → P1BStep2GoodTowerHits orient C T Φ_emb →
        ∃ (C' : SmoothCap4D b),
          range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_room ∧
          P1BStep2GenericCap orient C' ∧
          discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
          Disjoint (range C'.disc.core) (Φ_emb '' p1bStep2_towerAboveRoot T)) ∧
    (∀ {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        (orient : SmoothOrientation4D M) {r : M → HalfLine}, Continuous r →
        ∀ {δ_pert : ControlRadius} {K_obs : Set M}, IsClosed K_obs →
        ∀ {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M},
        IsOpen W_amb →
        ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb →
        InjOn Φ_emb W_amb →
        (∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y)) →
        ∀ (T : Tower), T.support ⊆ W_amb →
        ∀ {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
        {raw : Euc2 → M} {d₀ R₀ R_out : ℝ},
        0 < d₀ → d₀ < 1 → 1 < R₀ → 1 ≤ R_out → R_out < R₀ →
        (∀ u, d₀ < ‖u‖ → ‖u‖ < R₀ → C.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw u) →
        (∀ u, d₀ < ‖u‖ → ‖u‖ < R₀ → IsManifoldImmersionAt 2 4 raw u) →
        InjOn raw {u | d₀ < ‖u‖ ∧ ‖u‖ < R₀} →
        (∀ u, d₀ < ‖u‖ → ‖u‖ ≤ 1 → raw u ∉ Φ_emb '' T.support) →
        (∀ u, ‖u‖ < 1 → discCoreMap4D C.disc u ∉ raw '' {w | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ R_out}) →
        ∀ {K_keep : Set M}, IsClosed K_keep → Disjoint (range C.disc.core) K_keep →
        ∀ {Ω_pert : Set M}, IsOpen Ω_pert → HasControlDiameter r δ_pert Ω_pert →
        range C.disc.core ⊆ Ω_pert → Disjoint Ω_pert (K_obs ∪ K_keep) →
        ∃ (b' : FramedDiskBoundary M K_obs) (C' : SmoothCap4D b'),
          range C'.disc.framing ⊆ Ω_pert ∧
          P1BStep2GenericCap orient C' ∧ P1BStep2GoodTowerHits orient C' T Φ_emb) ∧
    (∀ {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        (orient : SmoothOrientation4D M) {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
        (C : SmoothCap4D b) {raw : Euc2 → M} {d₀ R₀ r_in : ℝ},
        0 < d₀ → d₀ < r_in → r_in < 1 → 1 < R₀ →
        (∀ u, d₀ < ‖u‖ → ‖u‖ < R₀ → C.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw u) →
        (∀ u, d₀ < ‖u‖ → ‖u‖ < R₀ →
          Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘
            C.disc.extMap) (euc2ProdToEuc4 (u, 0)))) →
        InjOn raw {u | d₀ < ‖u‖ ∧ ‖u‖ < R₀} →
        (∀ u, ‖u‖ ≤ d₀ → discCoreMap4D C.disc u ∉ raw '' {w | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ 1}) →
        ∃ (b_in : FramedDiskBoundary M K_obs) (C_in : SmoothCap4D b_in) (ρ_s : ℝ),
          0 < ρ_s ∧ ρ_s ≤ 1 ∧
          (∀ z, C_in.disc.extMap z =
            C.disc.extMap (euc2ProdToEuc4 (r_in • (euc4ToEuc2Prod z).1, ρ_s • (euc4ToEuc2Prod z).2))) ∧
          (∀ C_in' : SmoothCap4D b_in,
            (C_in'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
              (C_in.disc.extMap ∘ complexTwoToEuc4CLE_A8) →
            (∀ u : ClosedD2, ‖u.1‖ < 1 →
              C_in'.disc.core u ∉ C.disc.core '' {w : ClosedD2 | r_in ≤ ‖w.1‖}) →
            P1BStep2GenericCap orient C_in' →
            ∃ (b' : FramedDiskBoundary M K_obs) (C' : SmoothCap4D b'),
              P1BStep2GenericCap orient C' ∧
              discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C_in'.disc)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M _ _ _ orient K_obs b W_amb Φ_emb hW hΦcd hΦinj hΦreg T m r h hT hAdm hTsub C
      Ω Z O X hΩ hTΩ hO hOb hOZ hKZ hZd hXf hXd hGen hGood
    obtain ⟨_, C', _, _, _, _, _, _, _, _, hFr, _, _, hGen', hsi', _, hAbv, _⟩ :=
      p1bStep2_pushDown_tower_to_root orient hW hΦcd hΦinj hΦreg T r h hT hAdm hTsub C
        hΩ hTΩ hO hOb hOZ hKZ hZd hXf hXd hGen hGood
    exact ⟨C', hFr, hGen', hsi', hAbv⟩
  · intro M _ _ _ orient r hr δ_pert K_obs hK W_amb Φ_emb hW hΦcd hΦinj hΦreg T hTsub b C
      raw d₀ R₀ R_out hd0 hd1 hR0 hRo1 hRo2 hCol hImm hInj hDisjT hDisjA K_keep hKk hKkd
      Ω hΩ hΩc hΩcore hΩd
    obtain ⟨b', C', _, _, _, _, _, _, hFr, _, _, _, _, hGen', hGood'⟩ :=
      p1bStep2_cap_genPos_with_tower orient hr hK hW hΦcd hΦinj hΦreg T hTsub C
        hd0 hd1 hR0 hRo1 hRo2 hCol hImm hInj hDisjT hDisjA hKk hKkd hΩ hΩc hΩcore hΩd
    exact ⟨b', C', hFr, hGen', hGood'⟩
  · intro M _ _ _ orient K_obs b C raw d₀ R₀ r_in hd0 hdr hr1 hR0 hCol hReg hInj hCore
    obtain ⟨b_in, C_in, ρ_s, hρ0, hρ1, hEq, _, _, _⟩ :=
      p1bStep2_restrict_smoothCap_inner C hd0 hdr hr1 hR0 hCol hInj hCore
    refine ⟨b_in, C_in, ρ_s, hρ0, hρ1, hEq, fun C_in' hGerm hDisj hGen => ?_⟩
    obtain ⟨b', C', _, _, _, _, _, _, _, _, _, hGen', hsi'⟩ :=
      p1bStep2_glue_inner_smoothCap orient C hd0 hdr hr1 hR0 hρ0 hρ1 hCol hReg hInj
        C_in C_in' hEq hGerm hDisj hGen
    exact ⟨b', C', hGen', hsi'⟩

/-! ## Section 4 — Main 2nd-Level Top-Down Reduction Theorems -/

/-- **2nd-Level Reduction (Step 2B target)**:
Reduces `P1BDirectV2Step2Sub2_CapsFromRimWithGauge` to the 5 named 2nd-level sublemmas
`P1BDirectV2Step2BSublemmasHyp`. -/
theorem swarm_p1bDirectV2_step2B_of_sublemmas
    (h : P1BDirectV2Step2BSublemmasHyp) :
    P1BDirectV2Step2Sub2_CapsFromRimWithGauge := by
  classical
  have _hGated := p1bStep2_gated_four_components_ready
  rcases h with ⟨hSub1, hSub2, hSub3a, hSub3b, hSub4⟩
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 R6
  -- 1. Build balanced, generic, body-clear caps `BC k t` for all `(k, t)` (Sublemma 2B.1).
  let BC : ∀ k (t : (R6 k).extra.T6.tower.Terminal), P1BStep2BalancedBodyClearCap D H5 R6 k t :=
    fun k t => Classical.choice (hSub1 ε P OG D H5 R6 k t)
  -- 2. Extract exact integer boundary-twist degree `m_t k t` and twist builder (Sublemma 2B.3a).
  have hTwEx : ∀ k (t : (R6 k).extra.T6.tower.Terminal),
      ∃ m_t : ℤ,
        ∀ (m : (R6 k).extra.B_tower.Terminal → ScaledDisk → ℤ),
          m (p1bStep2_terminalStage6Site (R6 k).extra t).1
            (p1bStep2_terminalStage6Site (R6 k).extra t).2.1 = m_t →
          ∀ (TW : P1BStep2TwistedSixLevel D H5 (R6 k) m),
            Nonempty (P1BStep2TwistedStage6HitCap D H5 R6 TW
              (p1bStep2_castTerminal TW.tower_eq.symm t)) :=
    fun k t => hSub3a ε P OG D H5 R6 k t (BC k t)
  let m_t : ∀ k, (R6 k).extra.T6.tower.Terminal → ℤ :=
    fun k t => Classical.choose (hTwEx k t)
  have hm_spec : ∀ k (t : (R6 k).extra.T6.tower.Terminal)
      (m : (R6 k).extra.B_tower.Terminal → ScaledDisk → ℤ),
      m (p1bStep2_terminalStage6Site (R6 k).extra t).1
        (p1bStep2_terminalStage6Site (R6 k).extra t).2.1 = m_t k t →
      ∀ (TW : P1BStep2TwistedSixLevel D H5 (R6 k) m),
        Nonempty (P1BStep2TwistedStage6HitCap D H5 R6 TW
          (p1bStep2_castTerminal TW.tower_eq.symm t)) :=
    fun k t => Classical.choose_spec (hTwEx k t)
  -- 3. Assemble the per-index Stage-6 twist vector `m k s p` matching `m_t k t` at every `t`.
  let m : ∀ k, (R6 k).extra.B_tower.Terminal → ScaledDisk → ℤ := fun k s p =>
    if hp : p ∈ ((R6 k).extra.stage6 s).surface.sites.sites then
      m_t k (p1bStep2_stage6SiteTerminal (R6 k).extra s ⟨p, hp⟩)
    else 0
  have hm_at (k : OG.κ) (t : (R6 k).extra.T6.tower.Terminal) :
      m k (p1bStep2_terminalStage6Site (R6 k).extra t).1
        (p1bStep2_terminalStage6Site (R6 k).extra t).2.1 = m_t k t := by
    dsimp only [m]
    simp only [(p1bStep2_terminalStage6Site (R6 k).extra t).2.2, ↓reduceDIte]
    congr 1
    exact p1bStep2_stage6SiteTerminal_left (R6 k).extra t
  -- 4. Apply localized Stage-6 `swarmNormalGauge` twist `TW k` for every `k` (Sublemma 2B.2).
  let TW : ∀ k, P1BStep2TwistedSixLevel D H5 (R6 k) (m k) :=
    fun k => Classical.choice (hSub2 ε P OG D H5 (R6 k) (m k))
  -- 5. Twist each cap, push Stage-6 hits down to Stage-1 pairs & glue (Sublemmas 2B.3a + 2B.3b),
  --    then blend the collar and properly thin (Sublemma 2B.4).
  have hCapEx : ∀ k (t : (TW k).T6_tw.tower.Terminal),
      ∃ F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          ((TW k).T6_tw.tower.terminalBoundary t) (TW k).T6_tw.Φ
          ((TW k).T6_tw.D_o t) ((TW k).T6_tw.U_mod t),
        (∀ l, Disjoint (F.disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (R6 l).extra.T6.baseCarrier) ∧
        (∀ l, k ≠ l → Disjoint (range F.disc.disc.framing) (R6 l).extra.T6.baseCarrier) ∧
        Disjoint (range F.disc.disc.framing) OG.obstacleWExt ∧
        HasControlDiameter r (p1bEps1 ε) (range F.disc.disc.framing) := by
    intro k t
    let t₀ : (R6 k).extra.T6.tower.Terminal := p1bStep2_castTerminal (TW k).tower_eq t
    have ht_eq : p1bStep2_castTerminal (TW k).tower_eq.symm t₀ = t :=
      p1bStep2_castTerminal_symm (TW k).tower_eq.symm t
    have hHit : Nonempty (P1BStep2TwistedStage6HitCap D H5 R6 (TW k) t) := by
      rw [← ht_eq]
      exact hm_spec k t₀ (m k) (hm_at k t₀) (TW k)
    let HC : P1BStep2TwistedStage6HitCap D H5 R6 (TW k) t := Classical.choice hHit
    let NWC : P1BStep2NullWindingBodyClearCap D H5 R6 (TW k) t :=
      Classical.choice (hSub3b ε P OG D H5 R6 (TW k) t HC)
    exact hSub4 ε P OG D H5 R6 (TW k) t NWC
  let cap7 : ∀ k (t : (TW k).T6_tw.tower.Terminal),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((TW k).T6_tw.tower.terminalBoundary t) (TW k).T6_tw.Φ
        ((TW k).T6_tw.D_o t) ((TW k).T6_tw.U_mod t) :=
    fun k t => Classical.choose (hCapEx k t)
  have hCapSpec := fun k t => Classical.choose_spec (hCapEx k t)
  exact ⟨{
    T6 := fun k => (TW k).T6_tw
    T6_dual_foreign_clear := fun k l hne => (TW l).dual_foreign_clear k hne
    T6_dual_collar_clear := fun k => (TW k).dual_collar_clear
    T6_dual_outside_patch_clear := fun k => (TW k).dual_outside_patch_clear
    T6_dual_higher_clear := fun k r₁ h₁ hEq i => (TW k).dual_higher_clear r₁ h₁ hEq i
    cap7 := cap7
    cap7_open_disj_base := fun k t l => by
      rw [(TW l).baseCarrier_eq]; exact (hCapSpec k t).1 l
    cap7_foreign_base := fun k t l hne => by
      rw [(TW l).baseCarrier_eq]; exact (hCapSpec k t).2.1 l hne
    cap7_disj_obs := fun k t => (hCapSpec k t).2.2.1
    cap7_small := fun k t => (hCapSpec k t).2.2.2 },
    fun k => ⟨(TW k).tower_eq, (TW k).baseCarrier_eq⟩,
    ⟨fun k => (TW k).dual_L_clear,
     fun k r₁ h₁ hEq w v hw hv => (TW k).stage1_patch_core_iff r₁ h₁ hEq w v hw hv⟩⟩

/-- **Top-Down Reduction (Witness-Chain Step 2 + `RouteAExtra2`)**:
Closes `P1BDirectV2Step2ExtraHyp True P1BDirectV2RouteAExtra2` directly from
`P1BDirectV2Step2BSublemmasHyp` and already-compiled `p1bStep2_exists_rerootedSixLevelRim`. -/
theorem swarm_p1bDirectV2_step2Extra_of_sub2B
    (h : P1BDirectV2Step2BSublemmasHyp) :
    P1BDirectV2Step2ExtraHyp (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) P1BDirectV2RouteAExtra2 := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 _
  let R6 : ∀ k, P1BDirectRerootedSixLevelRim D H5 k :=
    fun k => Classical.choice (p1bStep2_exists_rerootedSixLevelRim D H5 k)
  obtain ⟨C1, -, hRouteA⟩ := swarm_p1bDirectV2_step2B_of_sublemmas h ε P OG D H5 R6
  exact ⟨C1, hRouteA⟩

/-- **Top-Down Reduction (Literal `P1BDirectV2Step2`)**:
Closes untouched `P1BDirectV2Step2` directly from `P1BDirectV2Step2BSublemmasHyp`! -/
theorem swarm_p1bDirectV2_step2_of_sub2B
    (h : P1BDirectV2Step2BSublemmasHyp) :
    P1BDirectV2Step2 := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5
  obtain ⟨C1, -⟩ := swarm_p1bDirectV2_step2Extra_of_sub2B h ε P OG D H5 trivial
  exact ⟨C1⟩

/-- Compatibility reduction: `P1BDirectV2Step2Sub2_CapsFromRimWithGauge → P1BDirectV2Step2`. -/
theorem swarm_p1bDirectV2_step2_of_capsFromRimWithGauge
    (h : P1BDirectV2Step2Sub2_CapsFromRimWithGauge) :
    P1BDirectV2Step2 := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5
  let R6 : ∀ k, P1BDirectRerootedSixLevelRim D H5 k :=
    fun k => Classical.choice (p1bStep2_exists_rerootedSixLevelRim D H5 k)
  obtain ⟨C1, -, -⟩ := h ε P OG D H5 R6
  exact ⟨C1⟩

/-- Fixed-`R6` compatibility reduction (`P1BDirectV2Step2Sub2_CapsFromRim`) conditioned on
zero-gauge null-winding caps (`m = 0`). NOTE: For arbitrary `R6` on spin `M`, an odd Stage-6
`swarmNormalGauge` twist violates `π₁(SO(4)) = ℤ/2` parity (`l4LDC_singlePreOutletCap_winding_even`),
so the unconditional Step 2 route runs through `swarm_p1bDirectV2_step2_of_sub2B` above. -/
theorem swarm_p1bDirectV2_step2Sub2_capsFromRim_of_nullWinding
    (hSub4 : P1BDirectV2Step2B_Sub4_OutletDiskAndProperThin)
    (hZeroTw : ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
      (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
      (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
      (R6 : ∀ l, P1BDirectRerootedSixLevelRim D H5 l) (k : OG.κ),
      ∃ TW : P1BStep2TwistedSixLevel D H5 (R6 k) (fun _ _ => 0),
        TW.T6_tw = (R6 k).extra.T6 ∧
        ∀ t : TW.T6_tw.tower.Terminal, Nonempty (P1BStep2NullWindingBodyClearCap D H5 R6 TW t)) :
    P1BDirectV2Step2Sub2_CapsFromRim := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 R6
  have hEx : ∀ k (t : (R6 k).extra.T6.tower.Terminal),
      ∃ F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          ((R6 k).extra.T6.tower.terminalBoundary t) (R6 k).extra.T6.Φ
          ((R6 k).extra.T6.D_o t) ((R6 k).extra.T6.U_mod t),
        (∀ l, Disjoint (F.disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (R6 l).extra.T6.baseCarrier) ∧
        (∀ l, k ≠ l → Disjoint (range F.disc.disc.framing) (R6 l).extra.T6.baseCarrier) ∧
        Disjoint (range F.disc.disc.framing) OG.obstacleWExt ∧
        HasControlDiameter r (p1bEps1 ε) (range F.disc.disc.framing) := by
    intro k t
    obtain ⟨TW, hEqT6, hNWC⟩ := hZeroTw ε P OG D H5 R6 k
    have hRes : ∀ (T : P1BDirectRerootedSixLevel D H5.U k) (he : TW.T6_tw = T)
        (t' : T.tower.Terminal),
        ∃ F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
            (T.tower.terminalBoundary t') T.Φ (T.D_o t') (T.U_mod t'),
          (∀ l, Disjoint (F.disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            (R6 l).extra.T6.baseCarrier) ∧
          (∀ l, k ≠ l → Disjoint (range F.disc.disc.framing) (R6 l).extra.T6.baseCarrier) ∧
          Disjoint (range F.disc.disc.framing) OG.obstacleWExt ∧
          HasControlDiameter r (p1bEps1 ε) (range F.disc.disc.framing) := by
      rintro _ rfl t'
      exact hSub4 ε P OG D H5 R6 TW t' (Classical.choice (hNWC t'))
    exact hRes (R6 k).extra.T6 hEqT6 t
  exact ⟨fun k t => Classical.choose (hEx k t),
    fun k t l => (Classical.choose_spec (hEx k t)).1 l,
    fun k t l hne => (Classical.choose_spec (hEx k t)).2.1 l hne,
    fun k t => (Classical.choose_spec (hEx k t)).2.2.1,
    fun k t => (Classical.choose_spec (hEx k t)).2.2.2⟩

end Step2BSublemmas

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_gated_four_components_ready
#print axioms Poincare4DModern.Core.swarm_p1bDirectV2_step2B_of_sublemmas
#print axioms Poincare4DModern.Core.swarm_p1bDirectV2_step2Extra_of_sub2B
#print axioms Poincare4DModern.Core.swarm_p1bDirectV2_step2_of_sub2B
#print axioms Poincare4DModern.Core.swarm_p1bDirectV2_step2_of_capsFromRimWithGauge
#print axioms Poincare4DModern.Core.swarm_p1bDirectV2_step2Sub2_capsFromRim_of_nullWinding
