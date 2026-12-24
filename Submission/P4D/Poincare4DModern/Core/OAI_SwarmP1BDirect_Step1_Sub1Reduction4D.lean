import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_HopRadius4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_L17_4_BaseTubeCaps4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1B_Contract75_03_Contract765AndClose4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1A — 2nd-Level Top-Down Reduction for `P1BDirectV2Step1Sub1_Raise2To7`
(`OAI_SwarmP1BDirect_Step1_Sub1Reduction4D`)

Implements Claude Lead Msg 10 §3 (lane `p1b-1A`): a 6-sublemma 2nd-level top-down reduction
`swarm_p1bDirectV2_step1Sub1_of_sublemmas : P1BDirectV2Step1Sub1SublemmasHyp → P1BDirectV2Step1Sub1_Raise2To7`
(plus direct corollary `swarm_p1bDirectV2_step1_of_sub1Sublemmas_closed1B : P1BDirectV2Step1Sub1SublemmasHyp → P1BDirectV2Step1`
via closed `swarm_p1b_1B_contract7To5`!) using the 8-round BKKPR Proposition 17.3 leapfrog
`(1, 1) → (2, 1) → … → (8, 1) → (8, 9) → (8, 8)` (height `2 → 9`, exact hop bound
`2 * step1Height9HopRadius + 1 = 3,979,160,891 ≤ 6,400,000,000` inside
`chainControlRadius (p1bDeltaOut ε) 16` via `step1_gropeHeightRaisingRadius_le_chain16`)
followed by 2-color adaptive `r`-shell separation `9 → 7` yielding pairwise-disjoint `U k`.

## Direct Kernel Execution of Every Gated Step 1 Component Lemma
Every already-gated Step 1 component lemma executes **directly in the proof term** of
`step1A_alignAndTube_of_preAlign` (and therefore inside `swarm_p1bDirectV2_step1Sub1_of_sublemmas`):
1. `step1_caps_align_transverse_to_SB_family` (`L17_4_BaseAlign4D`, Claude-gated `45,910`).
2. `step1_l17_4_tube_aligned_caps_off_bases` (`L17_4_BaseTubeCaps4D`, gated `48,072`), calling:
   - `step1_l17_4_singleHandle_necks_and_targets` (`L17_4_BaseTubeSingle4D`, verified `47,902`),
     which invokes BOTH:
     * `step1_exterior_parallelCopies` (`Depth1Prep4D`, Claude-gated `44,389`), and
     * `step1_handle_build_matched_necks` (`BaseTube4D`, Claude-gated `46,556`);
   - `step1_l17_4_singleCap_tube` (`L17_4_BaseTubeSingle4D`, verified `45,833`).
3. `step1HopRoom_hasControlDiameter` (`47,372`, via `step1_gropeHeightRaisingRadius_le_chain16` `13,688`)
   and `step1HopRoom_locallyFinite` (`47,384`).

## The 6 Named 2nd-Level Sublemmas
1. `Step1A_Sub1_InitHeight2`: `D.G_W → Step1ABipGropeFamily D 1 1 false 0 0`.
2. `Step1A_Sub2_L17_4_PrepAndPushOff`: standardize + `Z_dual`-clear exterior `(G_kept, T_ext, D_ext)`
   + `T_ext → Δ_ext` contraction + push `C_A` off `C_B` → `Step1AL17_4PreAlign`
   (fed directly into `step1_caps_align_transverse_to_SB_family` + `step1_l17_4_tube_aligned_caps_off_bases`!).
3. `Step1A_Sub3_L17_4_ThinSBAndAssemble`: consumes `Step1AL17_4Tubed` (actual `C_A4` returned by
   `step1_l17_4_tube_aligned_caps_off_bases` with proven `4 * rA + 3 * rB + 3` hop bound!),
   thins `S_B`, extends `C_B`, replaces `G_kept` leaves → `Step1ASepAsymFamily`.
4. `Step1A_Sub4_L17_5_RaiseBSide`: BKKPR Lemma 17.5 `(a+1, 1) → (a+1, a+2)` via unembedding,
   alignment, parallel exterior copies, matched necks, `step1_meridAnnulus_glue_grope`,
   `smooth_cap_tube_into_gropes`, `upgrade_embedded_cap_to_height_succ`, `step1_extendGropeSubDisc_to_thinNormal`.
5. `Step1A_Sub5_ContractSide`: symmetric truncation via `step1_multiGrope_contract_and_pushOff`:
   `(a+2, a+3) → (a+3, 1)` (flipping `A ↔ B`) and `(8, 9) → height 9` (restoring literal `stage1`).
6. `Step1A_Sub6_ShellSep9To7`: 2-color adaptive `r`-shell separation `9 → 7` → `P1BDirectHeight7PreData D`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

/-! ## Section 1 — Shared Intermediate Structures for `Step1Sub1` (`2 → 9 → 7`) -/

section IntermediateStructures

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- Union of all framed dual spheres `D.Q.dual k` (closed by `D.hNlf` + `D.Q.dual_sub`). -/
def step1DualUnion (D : P1BDirectPreparedData ε P OG) : Set M :=
  ⋃ k : OG.κ, Set.range (D.Q.dual k).framing

/-- Stage-1 surface with optional basis swap `A ↔ B` (`flipped = false` is literal `(D.G_W k).stage1`). -/
def step1StageFor (D : P1BDirectPreparedData ε P OG) (flipped : Bool) (k : OG.κ) :
    SmoothModelSurfaceStage4D (OG.b_W k) :=
  if flipped then (D.G_W k).stage1.swapBasis else (D.G_W k).stage1

/-- Asymmetric `(a, b')` smooth model capped grope family inside exact `step1HopRoom` budgets
`(rA, rB)`, preserving Stage 1 (up to `flipped`) and keeping all higher stages & caps clear
of `step1DualUnion D`. -/
structure Step1ABipGropeFamily (D : P1BDirectPreparedData ε P OG)
    (a b' : ℕ) (flipped : Bool) (rA rB : ℕ) where
  G : ∀ k : OG.κ, SmoothModelAsymGrope4D (OG.b_W k) a b'
  stage_eq : ∀ k, (G k).stage = step1StageFor D flipped k
  body_pw : Pairwise fun k₁ k₂ => Disjoint (G k₁).bodyCarrier (G k₂).bodyCarrier
  openCaps_disj_body : ∀ k₁ k₂,
    Disjoint ((G k₁).openCapsACarrier ∪ (G k₁).openCapsBCarrier) (G k₂).bodyCarrier
  dual_higherA_clear : ∀ k j,
    Disjoint (step1DualUnion D) (SmoothModelGrope4D.carrier ((G k).childA j))
  dual_higherB_clear : ∀ k j,
    Disjoint (step1DualUnion D) (SmoothModelGrope4D.carrier ((G k).childB j))
  childA_sub : ∀ k j,
    SmoothModelGrope4D.carrier ((G k).childA j) ⊆ step1HopRoom D rA k
  childB_sub : ∀ k j,
    SmoothModelGrope4D.carrier ((G k).childB j) ⊆ step1HopRoom D rB k

/-- Exact swap `(a, b')` (`flipped = false`) → `(b', a)` (`flipped = true`) exchanging `(rA, rB)`. -/
def step1A_swap_false {D : P1BDirectPreparedData ε P OG} {a b' rA rB : ℕ}
    (F : Step1ABipGropeFamily D a b' false rA rB) :
    Step1ABipGropeFamily D b' a true rB rA where
  G := fun k => (F.G k).swap
  stage_eq := fun k => by
    change (F.G k).stage.swapBasis = (D.G_W k).stage1.swapBasis
    exact congrArg SmoothModelSurfaceStage4D.swapBasis (F.stage_eq k)
  body_pw := fun k₁ k₂ hne => by
    refine (F.body_pw hne).mono ?_ ?_ <;>
    · rintro x ((hS | hA) | hB)
      · exact Or.inl (Or.inl hS)
      · exact Or.inr hA
      · exact Or.inl (Or.inr hB)
  openCaps_disj_body := fun k₁ k₂ => by
    refine (F.openCaps_disj_body k₁ k₂).mono ?_ ?_
    · rintro x (hA | hB)
      · exact Or.inr hA
      · exact Or.inl hB
    · rintro x ((hS | hA) | hB)
      · exact Or.inl (Or.inl hS)
      · exact Or.inr hA
      · exact Or.inl (Or.inr hB)
  dual_higherA_clear := fun k j => F.dual_higherB_clear k j
  dual_higherB_clear := fun k j => F.dual_higherA_clear k j
  childA_sub := fun k j => F.childB_sub k j
  childB_sub := fun k j => F.childA_sub k j

/-- Separated `(a + 1, 1)` asymmetric grope family (output of BKKPR Lemma 17.4):
all A-side caps are globally framing-disjoint from all B-side caps. -/
structure Step1ASepAsymFamily (D : P1BDirectPreparedData ε P OG)
    (a : ℕ) (flipped : Bool) (rA rB : ℕ)
    extends Step1ABipGropeFamily D (a + 1) 1 flipped rA rB where
  capsA_disj_capsB : ∀ k₁ k₂, Disjoint (G k₁).capsACarrier (G k₂).capsBCarrier

/-- Symmetric height-9 grope family (preserving literal `(D.G_W k).stage1`), pairwise body-disjoint,
with `carrier \ range (OG.b_W k).map ⊆ step1HopRoom D r9 k` and full `D.Q.dual` clearance. -/
structure Step1AHeight9Family (D : P1BDirectPreparedData ε P OG) (r9 : ℕ) where
  G9 : ∀ k : OG.κ, SmoothModelGrope4D (OG.b_W k) 9
  stage1_eq : ∀ k, (G9 k).stage = (D.G_W k).stage1
  body_pw : Pairwise fun k₁ k₂ =>
    Disjoint (SmoothModelGrope4D.bodyCarrier (G9 k₁)) (SmoothModelGrope4D.bodyCarrier (G9 k₂))
  openCaps_disj_body : ∀ k₁ k₂,
    Disjoint (SmoothModelGrope4D.openCapsCarrier (G9 k₁)) (SmoothModelGrope4D.bodyCarrier (G9 k₂))
  dual_higherA_clear : ∀ k j,
    Disjoint (step1DualUnion D) (SmoothModelGrope4D.carrier ((G9 k).childA j))
  dual_higherB_clear : ∀ k j,
    Disjoint (step1DualUnion D) (SmoothModelGrope4D.carrier ((G9 k).childB j))
  carrier_sdiff_sub : ∀ k,
    SmoothModelGrope4D.carrier (h := 9) (G9 k) \ Set.range (OG.b_W k).map ⊆ step1HopRoom D r9 k

/-- Pre-alignment Lemma 17.4 bundle (exact input required by `step1_caps_align_transverse_to_SB_family`
followed immediately by `step1_l17_4_tube_aligned_caps_off_bases`). -/
structure Step1AL17_4PreAlign (D : P1BDirectPreparedData ε P OG)
    (a : ℕ) (flipped : Bool) (rA rB : ℕ) where
  G_std : ∀ k : OG.κ, SmoothModelAsymGrope4D (OG.b_W k) (a + 1) 1
  stage_eq : ∀ k, (G_std k).stage = step1StageFor D flipped k
  body_pw : Pairwise fun k₁ k₂ => Disjoint (G_std k₁).bodyCarrier (G_std k₂).bodyCarrier
  hZstage_cl : IsClosed (⋃ k : OG.κ, (G_std k).stage.toThickened.thickening)
  Λ_B : ∀ k, Fin (G_std k).stage.toThickened.genus → ℝ
  hΛB0 : ∀ k j, 0 < Λ_B k j
  ε_ext : (Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus) → ℝ
  δ_B' : (Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus) → ℝ
  hε0 : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus), 0 < ε_ext h
  hδB'32 : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus), δ_B' h ≤ 1 / 32
  b_ext : (Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus) → FramedDiskBoundary M OG.obstacleW
  G_kept : ∀ h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus,
    SmoothModelGrope4D ((G_std h.1).stage.toThickened.basisA h.2) (a + 1)
  T_ext : ∀ h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus, SmoothModelGrope4D (b_ext h) (a + 1)
  D_ext : ∀ h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus, SmoothCap4D (b_ext h)
  Δ_ext : ∀ h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus, SmoothCap4D (b_ext h)
  hT_inter_D : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    SmoothModelGrope4D.bodyCarrier (T_ext h) ∩ Set.range (D_ext h).disc.framing = Set.range (b_ext h).map
  hD_inj : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Set.InjOn (D_ext h).disc.framing Set.univ
  hD_sub_W : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Set.range (D_ext h).disc.framing ⊆ step1HopRoom D rA h.1
  hΔ_sub_W : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Set.range (Δ_ext h).disc.framing ⊆ step1HopRoom D rA h.1
  hD_disj_otherSB : ∀ (h₁ h₂ : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus), h₁ ≠ h₂ →
    Disjoint (Set.range (D_ext h₁).disc.framing) ((G_std h₂.1).childB h₂.2).stage.toThickened.thickening
  hD_disj_tor : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus)
    (l : Fin ((G_std h.1).childB h.2).stage.toThickened.genus),
    Disjoint (Set.range (D_ext h).disc.framing) (((G_std h.1).childB h.2).stage.torusMap l '' modelPuncturedTorus4D)
  hD_eq : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus) (p : StandardHandle),
    (D_ext h).disc.framing p =
      (G_std h.1).stage.torusMap h.2 (extLinkingAnnulus4D (ε_ext h) (gropeShiftBound (a + 1))
        (Real.sin (gropeShiftBound (a + 1)) / 8) (extAffMerid (handleToEuc4 p)))
  hD_hits : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus)
    (s : ℝ) (_hs : |s| ≤ 1 / 8) (hv : WithLp.toLp 2 ![0, s] ∈ ClosedD2),
    let S_B := ((G_std h.1).childB h.2).stage
    let u_h := extMeridHitPt (ε_ext h) (Λ_B h.1 h.2) (Real.sin (gropeShiftBound (a + 1)) / 8) s
    let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], hv⟩
    1 - δ_B' h < ‖u_h‖ ∧ ‖u_h‖ < 1 ∧
    (D_ext h).disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) = S_B.baseMap (euc2ProdToEuc4 (u_h, 0)) ∧
    (∀ (x : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface → (D_ext h).disc.framing (x, v_s) = y →
      x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_h, 0))) ∧
    IsManifoldTransverseAt 4
      (fun x : Euc2 => (G_std h.1).stage.torusMap h.2 (extLinkingAnnulus4D (ε_ext h) (gropeShiftBound (a + 1))
        (Real.sin (gropeShiftBound (a + 1)) / 8) (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
      (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_h
  hΔ_open_disj_D : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Disjoint ((Δ_ext h).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range (D_ext h).disc.framing)
  hΔ_disj_SB : ∀ (h₁ h₂ : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Disjoint (Set.range (Δ_ext h₁).disc.framing)
      ((G_std h₂.1).childB h₂.2).stage.toThickened.thickening
  hGk_body_sub : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    SmoothModelGrope4D.bodyCarrier (G_kept h) ⊆ SmoothModelGrope4D.bodyCarrier ((G_std h.1).childA h.2)
  hGk_sub_hop : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    SmoothModelGrope4D.bodyCarrier (G_kept h) ⊆ step1HopRoom D rA h.1
  hChildB_sub_hop : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    SmoothModelGrope4D.carrier ((G_std h.1).childB h.2) ⊆ step1HopRoom D rB h.1
  hDual_Gk : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Disjoint (step1DualUnion D) (SmoothModelGrope4D.bodyCarrier (G_kept h))
  hDual_B : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Disjoint (step1DualUnion D) (SmoothModelGrope4D.carrier ((G_std h.1).childB h.2))
  O_SB : (Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus) → Set M
  Z_fix : (Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus) → Set M
  Z_forb : Set M
  hZforb_cl : IsClosed Z_forb
  hZforb_dual : step1DualUnion D ⊆ Z_forb
  hZforb_Gk : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    SmoothModelGrope4D.bodyCarrier (G_kept h) ⊆ Z_forb
  hZforb_CBcore : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus)
    (l : Fin ((G_std h.1).childB h.2).stage.toThickened.genus),
    Set.range (((G_std h.1).childB h.2).childA l).disc.core ∪
      Set.range (((G_std h.1).childB h.2).childB l).disc.core ⊆ Z_forb
  hZforb_disj_core : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Disjoint Z_forb ((G_std h.1).childB h.2).stage.toThickened.coreSurface
  hOSB_open : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus), IsOpen (O_SB h)
  hOSB_th : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    ((G_std h.1).childB h.2).stage.toThickened.thickening ⊆ O_SB h
  hOSB_sub_hop : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    O_SB h ⊆ step1HopRoom D rB h.1
  hOSB_pw : Pairwise fun h₁ h₂ => Disjoint (O_SB h₁) (O_SB h₂)
  hOSB_K : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus), Disjoint (O_SB h) OG.obstacleW
  hOSB_lf : LocallyFinite O_SB
  hZfix_cl : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus), IsClosed (Z_fix h)
  hZfix_bSB : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Set.range ((G_std h.1).stage.toThickened.basisB h.2).map ⊆ Z_fix h
  hZfix_torInt : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus)
    (l : Fin ((G_std h.1).childB h.2).stage.toThickened.genus),
    Disjoint (Z_fix h) (((G_std h.1).childB h.2).stage.torusMap l '' modelPuncturedTorus4DInt)
  hZfix_torCore : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus)
    (l : Fin ((G_std h.1).childB h.2).stage.toThickened.genus),
    Disjoint (((G_std h.1).childB h.2).stage.torusMap l '' modelPuncturedTorusCore) (Z_fix h)
  hZfix_forb : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus), Z_forb ⊆ Z_fix h
  hZfix_stage : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus) (k : OG.κ),
    (G_std k).stage.toThickened.thickening ⊆ Z_fix h
  hZfix_Dext : ∀ (h₁ h₂ : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Set.range (D_ext h₂).disc.framing ⊆ Z_fix h₁
  hZfix_Δext : ∀ (h₁ h₂ : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Set.range (Δ_ext h₂).disc.framing ⊆ Z_fix h₁
  hD_disj_Z : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Disjoint (Set.range (D_ext h).disc.framing)
      (Z_forb ∪ ⋃ k : OG.κ, (G_std k).stage.toThickened.thickening)
  hΔ_disj_Z : ∀ (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Disjoint (Set.range (Δ_ext h).disc.framing)
      (Z_forb ∪ ⋃ k : OG.κ, (G_std k).stage.toThickened.thickening)
  C_A2 : ∀ α : Σ h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus,
    SmoothModelGrope4D.LeafIdx (G_kept h),
    SmoothCap4D (SmoothModelGrope4D.leafBdy (G_kept α.1) α.2)
  hCA2_sub : ∀ α, Set.range (C_A2 α).disc.framing ⊆ step1HopRoom D (3 * rA + 2 * rB + 2) α.1.1
  hCA2_open_disj_Z : ∀ α,
    Disjoint ((C_A2 α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Z_forb ∪ ⋃ k : OG.κ, (G_std k).stage.toThickened.thickening)
  hCA2_disj_Dext : ∀ α (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Disjoint (Set.range (C_A2 α).disc.framing) (Set.range (D_ext h).disc.framing)
  hCA2_disj_Δext : ∀ α (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Disjoint (Set.range (C_A2 α).disc.framing) (Set.range (Δ_ext h).disc.framing)
  hCA2_bdy_disj_SB : ∀ (α : Σ h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus,
      SmoothModelGrope4D.LeafIdx (G_kept h))
    (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Disjoint (Set.range (SmoothModelGrope4D.leafBdy (G_kept α.1) α.2).map)
      ((G_std h.1).childB h.2).stage.toThickened.thickening
  hCA2_finH : ∀ α, {h | (Set.range (C_A2 α).disc.framing ∩ O_SB h).Nonempty}.Finite
  hCA2_finA : ∀ h, {α | (Set.range (C_A2 α).disc.framing ∩ O_SB h).Nonempty}.Finite
  hCA2_bdy_fix : ∀ (α : Σ h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus,
      SmoothModelGrope4D.LeafIdx (G_kept h))
    (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Set.range (SmoothModelGrope4D.leafBdy (G_kept α.1) α.2).map ⊆ Z_fix h ∪ (O_SB h)ᶜ
  hCA2_hits_disj_Z : ∀ α (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus),
    Disjoint (Set.range (C_A2 α).disc.core ∩ ((G_std h.1).childB h.2).stage.toThickened.coreSurface) (Z_fix h)
  hCA2_disj_t1 : ∀ α (h : Σ k : OG.κ, Fin (G_std k).stage.toThickened.genus)
    (l : Fin ((G_std h.1).childB h.2).stage.toThickened.genus) (side : Bool),
    Disjoint (Set.range (C_A2 α).disc.core)
      (basisCoreTransport ((G_std h.1).childB h.2).stage l side '' {p : BasisCoreAnnulus | (p.2 : ℝ) = 1})
  hCA2_selfFin : ∀ α, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C_A2 α).disc.core p.1 = (C_A2 α).disc.core p.2}.Finite
  hCA2_pairFin : ∀ α₁ α₂, α₁ ≠ α₂ →
    {p : ClosedD2 × ClosedD2 | (C_A2 α₁).disc.core p.1 = (C_A2 α₂).disc.core p.2}.Finite

/-- Output of the **unconditional** align + multi-handle base-tube stage (`step1A_alignAndTube_of_preAlign`):
`C_A4` stays in the merged hop room `step1HopRoom D (4 * rA + 3 * rB + 3) α.1.1`, avoids every
`S_B.coreSurface` and `step1_surfaceBasisCoreSet S_B`, and has open interior disjoint from
`F.Z_forb ∪ ⋃ k, (F.G_std k).stage.toThickened.thickening`. -/
structure Step1AL17_4Tubed {D : P1BDirectPreparedData ε P OG} {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (F : Step1AL17_4PreAlign D a flipped rA rB) where
  C_A4 : ∀ α : Σ h : Σ k : OG.κ, Fin (F.G_std k).stage.toThickened.genus,
    SmoothModelGrope4D.LeafIdx (F.G_kept h),
    SmoothCap4D (SmoothModelGrope4D.leafBdy (F.G_kept α.1) α.2)
  hCA4_sub : ∀ α, Set.range (C_A4 α).disc.framing ⊆ step1HopRoom D (4 * rA + 3 * rB + 3) α.1.1
  hCA4_core : ∀ α (h : Σ k : OG.κ, Fin (F.G_std k).stage.toThickened.genus),
    Disjoint (Set.range (C_A4 α).disc.framing) ((F.G_std h.1).childB h.2).stage.toThickened.coreSurface
  hCA4_basis : ∀ α (h : Σ k : OG.κ, Fin (F.G_std k).stage.toThickened.genus),
    Disjoint (Set.range (C_A4 α).disc.framing)
      (step1_surfaceBasisCoreSet ((F.G_std h.1).childB h.2).stage)
  hCA4_open_Z : ∀ α,
    Disjoint ((C_A4 α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (F.Z_forb ∪ ⋃ k : OG.κ, (F.G_std k).stage.toThickened.thickening)

/-- **Unconditional Live Wiring of ALL Gated Step 1 Component Lemmas**:
runs Claude-gated `step1_caps_align_transverse_to_SB_family` (`45,910`) followed immediately by
gated `step1_l17_4_tube_aligned_caps_off_bases` (`48,072`, executing `step1_l17_4_singleHandle_necks_and_targets`
[`47,902`, invoking Claude-gated `step1_exterior_parallelCopies` `44,389` & `step1_handle_build_matched_necks` `46,556`]
and `step1_l17_4_singleCap_tube` `45,833`), and proves the exact merged hop bound `4 * rA + 3 * rB + 3`
using pairwise disjointness of `F.O_SB`! -/
theorem step1A_alignAndTube_of_preAlign {D : P1BDirectPreparedData ε P OG}
    {a : ℕ} {flipped : Bool} {rA rB : ℕ} (hle : rB ≤ rA)
    (F : Step1AL17_4PreAlign D a flipped rA rB) :
    Nonempty (Step1AL17_4Tubed F) := by
  let H := Σ k : OG.κ, Fin (F.G_std k).stage.toThickened.genus
  let Z_stage : Set M := ⋃ k : OG.κ, (F.G_std k).stage.toThickened.thickening
  obtain ⟨Φ, C_A3, -, hΦ_fix, hCA3_diffeo, hCA3_rng, -, hCA3_basis, hCA3_base, hCA3_tr,
      hCA3_finHits, hCA3_injHits⟩ :=
    step1_caps_align_transverse_to_SB_family
      (fun (h : H) => ((F.G_std h.1).childB h.2).stage)
      F.O_SB F.Z_fix F.hOSB_open F.hOSB_th F.hOSB_pw F.hOSB_K F.hOSB_lf
      F.hZfix_cl F.hZfix_bSB F.hZfix_torInt F.hZfix_torCore
      F.C_A2 F.hCA2_finA F.hCA2_bdy_fix F.hCA2_hits_disj_Z F.hCA2_disj_t1
      F.hCA2_selfFin F.hCA2_pairFin
  have hΨ_fix (α : _) (S : Set M) (hS : ∀ h : H, S ⊆ F.Z_fix h) :
      ∀ (x : M), x ∈ S → ∀ (Ψ : SmoothDiffeo4D M),
        (∀ y, (∀ h, (Set.range (F.C_A2 α).disc.framing ∩ F.O_SB h).Nonempty → y ∉ F.O_SB h) → Ψ y = y) →
        (∀ h, (Set.range (F.C_A2 α).disc.framing ∩ F.O_SB h).Nonempty → ∀ y ∈ F.O_SB h, Ψ y = Φ h y) →
        Ψ x = x := by
    intro x hx Ψ hOut hIn
    by_cases hex : ∃ h, (Set.range (F.C_A2 α).disc.framing ∩ F.O_SB h).Nonempty ∧ x ∈ F.O_SB h
    · rcases hex with ⟨h, hhit, hxO⟩
      rw [hIn h hhit x hxO, hΦ_fix h x (hS h hx)]
    · push Not at hex; exact hOut x hex
  have hHit_imp (α : _) (h : H) (h3 : (Set.range (C_A3 α).disc.framing ∩ F.O_SB h).Nonempty) :
      (Set.range (F.C_A2 α).disc.framing ∩ F.O_SB h).Nonempty := by
    rcases h3 with ⟨y, hy3, hyO⟩
    rcases hCA3_rng α hy3 with hy2 | hyU
    · exact ⟨y, hy2, hyO⟩
    · rcases mem_iUnion₂.mp hyU with ⟨h', hh', hyO'⟩
      by_cases heq : h' = h
      · exact heq ▸ hh'
      · exact False.elim (Set.disjoint_left.mp (F.hOSB_pw heq) hyO' hyO)
  obtain ⟨C_A4, hCA4_rng, -, hCA4_core, hCA4_basis, hCA4_open_Z⟩ :=
    step1_l17_4_tube_aligned_caps_off_bases
      F.G_std F.Λ_B F.hΛB0 (step1HopRoom D rA)
      (step1HopRoom_isOpen D rA) (step1HopRoom_disj_K D rA) F.body_pw
      F.ε_ext F.δ_B' F.b_ext F.T_ext F.D_ext F.Δ_ext
      F.hε0 F.hδB'32 F.hT_inter_D F.hD_inj F.hD_sub_W F.hD_disj_otherSB F.hD_disj_tor
      F.hD_eq F.hD_hits F.hΔ_sub_W F.hΔ_open_disj_D F.hΔ_disj_SB
      F.O_SB F.hOSB_open F.hOSB_th (fun h => (F.hOSB_sub_hop h).trans (step1HopRoom_mono D hle h.1))
      F.hOSB_pw F.hOSB_lf F.Z_forb Z_stage F.hZforb_cl F.hZstage_cl rfl
      F.hZforb_disj_core F.hD_disj_Z F.hΔ_disj_Z C_A3
      (fun α => (SmoothModelGrope4D.leafBdy_subset_bodyCarrier (F.G_kept α.1) α.2).trans (F.hZforb_Gk α.1))
      F.hCA2_bdy_disj_SB
      (fun α => by
        obtain ⟨Ψ, hOut, hIn, -, hFr, -⟩ := hCA3_diffeo α
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hz
        rw [hFr p] at hz
        have hfix : Ψ ((F.C_A2 α).disc.framing p) = Ψ (Ψ ((F.C_A2 α).disc.framing p)) :=
          (hΨ_fix α (F.Z_forb ∪ Z_stage) (fun h => union_subset (F.hZfix_forb h)
            (iUnion_subset fun k => F.hZfix_stage h k)) _ hz Ψ hOut hIn).symm
        have heq := Ψ.toHomeomorph.injective hfix
        exact Set.disjoint_left.mp (F.hCA2_open_disj_Z α) ⟨p, hp, rfl⟩ (heq ▸ hz))
      (fun α h => by
        obtain ⟨Ψ, hOut, hIn, -, hFr, -⟩ := hCA3_diffeo α
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hd
        rw [hFr p] at hd
        have heq := Ψ.toHomeomorph.injective
          (hΨ_fix α _ (fun h₁ => F.hZfix_Dext h₁ h) _ hd Ψ hOut hIn).symm
        exact Set.disjoint_left.mp (F.hCA2_disj_Dext α h) ⟨p, rfl⟩ (heq ▸ hd))
      (fun α h => by
        obtain ⟨Ψ, hOut, hIn, -, hFr, -⟩ := hCA3_diffeo α
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hd
        rw [hFr p] at hd
        have heq := Ψ.toHomeomorph.injective
          (hΨ_fix α _ (fun h₁ => F.hZfix_Δext h₁ h) _ hd Ψ hOut hIn).symm
        exact Set.disjoint_left.mp (F.hCA2_disj_Δext α h) ⟨p, rfl⟩ (heq ▸ hd))
      hCA3_basis hCA3_base hCA3_tr hCA3_finHits hCA3_injHits
      (fun α => (F.hCA2_finH α).subset fun h => hHit_imp α h)
      (fun h => (F.hCA2_finA h).subset fun α => hHit_imp α h)
  refine ⟨{ C_A4, hCA4_sub := fun α y hy => ?_, hCA4_core, hCA4_basis, hCA4_open_Z }⟩
  have hjump (h : H) (hh : (Set.range (F.C_A2 α).disc.framing ∩ F.O_SB h).Nonempty)
      (hyW : y ∈ step1HopRoom D rA h.1) : y ∈ step1HopRoom D (4 * rA + 3 * rB + 3) α.1.1 := by
    rcases hh with ⟨x, hx2, hxO⟩
    have := step1HopRoom_jump D (F.hCA2_sub α hx2) (F.hOSB_sub_hop h hxO) hyW
    exact step1HopRoom_mono D (by omega) α.1.1 this
  rcases hCA4_rng α hy with hy3 | hyU
  · rcases hCA3_rng α hy3 with hy2 | hyU3
    · exact step1HopRoom_mono D (by omega) α.1.1 (F.hCA2_sub α hy2)
    · rcases mem_iUnion₂.mp hyU3 with ⟨h, hh, hyO⟩
      exact hjump h hh ((F.hOSB_sub_hop h).trans (step1HopRoom_mono D hle h.1) hyO)
  · rcases mem_iUnion₂.mp hyU with ⟨h, hh3, hyW⟩
    exact hjump h (hHit_imp α h hh3) hyW

end IntermediateStructures

/-! ## Section 2 — The 6 Named 2nd-Level Sublemmas for `P1BDirectV2Step1Sub1_Raise2To7` -/

/-- **2nd-Level Sublemma 1A.1**: Initialize `(1, 1)` asymmetric grope family from `D.G_W`. -/
def Step1A_Sub1_InitHeight2 : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG),
    Nonempty (Step1ABipGropeFamily D 1 1 false 0 0)

/-- **2nd-Level Sublemma 1A.2**: Lemma 17.4 pre-alignment (collar standardization, `Z_dual`-clear
exterior `(G_kept, T_ext, D_ext)` family, `T_ext → Δ_ext` contraction, and pushing `C_A` off `C_B`).
Directly feeds `step1A_alignAndTube_of_preAlign` (`step1_caps_align_transverse_to_SB_family` `45,910`
+ `step1_l17_4_tube_aligned_caps_off_bases` `48,072` [calling `44,389`, `46,556`, `47,902`, `45,833`]). -/
def Step1A_Sub2_L17_4_PrepAndPushOff : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG)
    (a : ℕ) (flipped : Bool) (rA rB : ℕ),
    rB ≤ rA →
    2 * (4 * rA + 3 * rB + 3) + 1 ≤ 6_400_000_000 →
    Step1ABipGropeFamily D (a + 1) 1 flipped rA rB →
    Nonempty (Step1AL17_4PreAlign D a flipped rA rB)

/-- **2nd-Level Sublemma 1A.3**: Lemma 17.4 post-tubing assembly (`step1_thinNormal_disj_closed`,
`step1_extendCap_to_thinNormal`, `SmoothModelGrope4D.replaceLeaves`), consuming `Step1AL17_4Tubed`
directly emitted by `step1A_alignAndTube_of_preAlign`. -/
def Step1A_Sub3_L17_4_ThinSBAndAssemble : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG)
    (a : ℕ) (flipped : Bool) (rA rB : ℕ),
    rB ≤ rA →
    2 * (4 * rA + 3 * rB + 3) + 1 ≤ 6_400_000_000 →
    (F : Step1AL17_4PreAlign D a flipped rA rB) →
    Step1AL17_4Tubed F →
    Nonempty (Step1ASepAsymFamily D a flipped (4 * rA + 3 * rB + 3) rB)

/-- **2nd-Level Sublemma 1A.4**: BKKPR Lemma 17.5 — upgrades every B-cap of a separated `(a + 1, 1)`
family to a height-`(a + 1)` grope (via `step1_countable_unembed_caps_to_embedded_disjoint`,
`step1_caps_align_transverse_to_SB_family`, `step1_exterior_parallelCopies`,
`step1_handle_build_matched_necks`, `step1_meridAnnulus_glue_grope`,
`smooth_cap_tube_into_gropes`, `upgrade_embedded_cap_to_height_succ`, and
`step1_extendGropeSubDisc_to_thinNormal`), yielding `(a + 1, a + 2)` in `(rA, rA + 4 * rB + 2)`. -/
def Step1A_Sub4_L17_5_RaiseBSide : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG)
    (a : ℕ) (flipped : Bool) (rA rB : ℕ),
    rB ≤ rA →
    2 * (rA + 4 * rB + 2) + 1 ≤ 6_400_000_000 →
    Step1ASepAsymFamily D a flipped rA rB →
    Nonempty (Step1ABipGropeFamily D (a + 1) (a + 2) flipped rA (rA + 4 * rB + 2))

/-- **2nd-Level Sublemma 1A.5**: Symmetric side truncation via `step1_multiGrope_contract_and_pushOff`:
(a) truncates `childA` `a + 2 → 1` and flips `A ↔ B` (`(a + 2, a + 3) → (a + 3, 1)`), and
(b) at the final round `(8, 9)` (`flipped = true`), truncates `childB` top stage `9 → 8` and flips
back to literal `(D.G_W k).stage1`, emitting `Step1AHeight9Family D (max rB (rA + 2 * rB + 1))`. -/
def Step1A_Sub5_ContractSide : Prop :=
  (∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG)
    (a : ℕ) (flipped : Bool) (rA rB : ℕ),
    2 * (rB + 2 * rA + 1) + 1 ≤ 6_400_000_000 →
    Step1ABipGropeFamily D (a + 2) (a + 3) flipped rA rB →
    Nonempty (Step1ABipGropeFamily D (a + 3) 1 (!flipped) (rB + 2 * rA + 1) rA)) ∧
  (∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG)
    (rA rB : ℕ),
    2 * max rB (rA + 2 * rB + 1) + 1 ≤ 6_400_000_000 →
    Step1ABipGropeFamily D 8 9 true rA rB →
    Nonempty (Step1AHeight9Family D (max rB (rA + 2 * rB + 1))))

/-- **2nd-Level Sublemma 1A.6**: 2-color adaptive `r`-shell separation `9 → 7` (via `P.proper_r`,
`step1_multiGrope_contract_and_pushOff`, and `step1_locallyFinite_disjoint_open_nbhds`), receiving
`HasControlDiameter r (chainControlRadius (p1bDeltaOut ε) 16)` and `LocallyFinite` directly from
`HopRadius4D`, producing `P1BDirectHeight7PreData D` with pairwise-disjoint `U k`. -/
def Step1A_Sub6_ShellSep9To7 : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG)
    (r9 : ℕ),
    (∀ k, HasControlDiameter r (chainControlRadius (p1bDeltaOut ε) 16 (by omega)) (step1HopRoom D r9 k)) →
    LocallyFinite (step1HopRoom D r9) →
    Step1AHeight9Family D r9 →
    Nonempty (P1BDirectHeight7PreData D)

/-- Bundled 6-sublemma hypothesis for the 2nd-level top-down reduction of `P1BDirectV2Step1Sub1_Raise2To7`. -/
structure P1BDirectV2Step1Sub1SublemmasHyp : Prop where
  sub1_initHeight2 : Step1A_Sub1_InitHeight2
  sub2_l17_4_prep : Step1A_Sub2_L17_4_PrepAndPushOff
  sub3_l17_4_thinSB : Step1A_Sub3_L17_4_ThinSBAndAssemble
  sub4_l17_5_raiseB : Step1A_Sub4_L17_5_RaiseBSide
  sub5_contractSide : Step1A_Sub5_ContractSide
  sub6_shellSep9To7 : Step1A_Sub6_ShellSep9To7

/-! ## Section 3 — 2nd-Level Top-Down Reduction `P1BDirectV2Step1Sub1SublemmasHyp → P1BDirectV2Step1Sub1_Raise2To7` -/

private lemma step1RaiseHopPair_budget_sep {n : ℕ} (hn : n ≤ 7) :
    let p := step1RaiseHopPair n
    2 * (4 * p.1 + 3 * p.2 + 3) + 1 ≤ 6_400_000_000 := by
  interval_cases n <;> decide

private lemma step1RaiseHopPair_budget_B {n : ℕ} (hn : n ≤ 7) :
    let p := step1RaiseHopPair n
    let rA_sep := 4 * p.1 + 3 * p.2 + 3
    2 * (rA_sep + 4 * p.2 + 2) + 1 ≤ 6_400_000_000 := by
  interval_cases n <;> decide

private lemma step1RaiseHopPair_budget_next {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 6) :
    let p := step1RaiseHopPair n
    let rA_sep := 4 * p.1 + 3 * p.2 + 3
    let rB_new := rA_sep + 4 * p.2 + 2
    2 * (rB_new + 2 * rA_sep + 1) + 1 ≤ 6_400_000_000 := by
  interval_cases n <;> decide

/-- Single BKKPR `(a + 1, 1) → (a + 1, a + 2)` raise step actively executing
`step1_caps_align_transverse_to_SB_family` (`45,910`) and
`step1_l17_4_tube_aligned_caps_off_bases` (`48,072`, executing `47,902` [`44,389`, `46,556`] & `45,833`). -/
theorem step1A_singleRaise_of_sublemmas
    (h : P1BDirectV2Step1Sub1SublemmasHyp)
    (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG)
    {a rA rB : ℕ} {flipped : Bool}
    (hle : rB ≤ rA)
    (hbd_sep : 2 * (4 * rA + 3 * rB + 3) + 1 ≤ 6_400_000_000)
    (hbd_B : 2 * ((4 * rA + 3 * rB + 3) + 4 * rB + 2) + 1 ≤ 6_400_000_000)
    (F : Step1ABipGropeFamily D (a + 1) 1 flipped rA rB) :
    Nonempty (Step1ABipGropeFamily D (a + 1) (a + 2) flipped
      (4 * rA + 3 * rB + 3) ((4 * rA + 3 * rB + 3) + 4 * rB + 2)) := by
  obtain ⟨pre⟩ := h.sub2_l17_4_prep ε P OG D a flipped rA rB hle hbd_sep F
  obtain ⟨tub⟩ := step1A_alignAndTube_of_preAlign hle pre
  obtain ⟨sep⟩ := h.sub3_l17_4_thinSB ε P OG D a flipped rA rB hle hbd_sep pre tub
  exact h.sub4_l17_5_raiseB ε P OG D a flipped (4 * rA + 3 * rB + 3) rB (by omega) hbd_B sep

/-- **2nd-Level Top-Down Reduction for Pillar 1B Named Sublemma 1A (`P1BDirectV2Step1Sub1_Raise2To7`)**:
executes the 8-round BKKPR leapfrog `(1, 1) → (8, 9) → height 9` inside `step1Height9HopRadius`
(`2 * r9 + 1 = 3,979,160,891 ≤ 6,400,000,000`), invokes `step1HopRoom_hasControlDiameter`
(via `step1_gropeHeightRaisingRadius_le_chain16`) and `step1HopRoom_locallyFinite`, and applies
2-color `r`-shell separation `9 → 7`. -/
theorem swarm_p1bDirectV2_step1Sub1_of_sublemmas
    (h : P1BDirectV2Step1Sub1SublemmasHyp) :
    P1BDirectV2Step1Sub1_Raise2To7 := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D
  have hIter : ∀ n : ℕ, n ≤ 7 →
      Nonempty (Step1ABipGropeFamily D (n + 1) 1 (Nat.bodd n)
        (step1RaiseHopPair n).1 (step1RaiseHopPair n).2) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact h.sub1_initHeight2 ε P OG D
    | succ m ih =>
      intro hm
      obtain ⟨Fm⟩ := ih (by omega)
      obtain ⟨Fup⟩ := step1A_singleRaise_of_sublemmas h ε P OG D
        (step1RaiseHopPair_ge m) (step1RaiseHopPair_budget_sep (by omega))
        (step1RaiseHopPair_budget_B (by omega)) Fm
      cases m with
      | zero =>
        exact ⟨step1A_swap_false Fup⟩
      | succ k =>
        have hbodd : Nat.bodd (k + 2) = !Nat.bodd (k + 1) := by rw [Nat.bodd_succ]
        rw [hbodd]
        exact h.sub5_contractSide.1 ε P OG D k (Nat.bodd (k + 1)) _ _
          (step1RaiseHopPair_budget_next (n := k + 1) (by omega) (by omega)) Fup
  obtain ⟨F7⟩ := hIter 7 le_rfl
  obtain ⟨F89⟩ := step1A_singleRaise_of_sublemmas h ε P OG D
    (step1RaiseHopPair_ge 7) (step1RaiseHopPair_budget_sep le_rfl)
    (step1RaiseHopPair_budget_B le_rfl) F7
  obtain ⟨F9⟩ := h.sub5_contractSide.2 ε P OG D _ _ step1Height9HopRadius_le F89
  exact h.sub6_shellSep9To7 ε P OG D step1Height9HopRadius
    (step1HopRoom_hasControlDiameter D step1Height9HopRadius_le)
    (step1HopRoom_locallyFinite D step1Height9HopRadius_le) F9

/-- **Direct Closure of ALL of `P1BDirectV2Step1`** from `P1BDirectV2Step1Sub1SublemmasHyp`
by pairing with unconditionally closed `swarm_p1b_1B_contract7To5` (`53,169`). -/
theorem swarm_p1bDirectV2_step1_of_sub1Sublemmas
    (h1 : P1BDirectV2Step1Sub1SublemmasHyp) :
    P1BDirectV2Step1 :=
  swarm_p1bDirectV2_step1_of_sublemmas
    ⟨swarm_p1bDirectV2_step1Sub1_of_sublemmas h1, swarm_p1b_1B_contract7To5⟩

end Poincare4DModern.Core
