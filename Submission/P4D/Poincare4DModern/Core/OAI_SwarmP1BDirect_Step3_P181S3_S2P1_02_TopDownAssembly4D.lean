import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S2P1_01_HelpersAndStage1Clear4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_05_Step2Assembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_05A1_P2CapHelpers4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_01_TwoSidedFillAndRegClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Top-Down Assembly for Prop. 18.1 Step 2 Piece 1 (`k = 1`)
(`OAI_SwarmP1BDirect_Step3_P181S3_S2P1_02_TopDownAssembly4D`)

Assembly-Theorem-First reduction for BKKPR Prop. 18.1 Step 2 Phase A
(**`P1BStep3P181S3_Step2_P1_EmbeddedCollarGuardClearCap`**, the embedded-leaf-collar version of
`P1BStep3Step2_P1_BalancedGuardClearCap` matched to `p1bStep3_gropeLeafCollarRadius` in
`Step3_Sub1BCClose_05_Step2Assembly4D`):

Reduces Step 2 Phase A unconditionally to **ONE single explicit named piece (`k = 1`)**:
- **`P1BStep3P181S3_S2P1_ClearOneGuardSet`**: clears a generic cap `C` off ONE height-2 grope
  guard set `p1bStep3_height2Grope_guardSet G r_L` (with `(r_L, δ_L)` from
  `p1bStep3_gropeLeafCollarRadius`) via a compactly supported ambient diffeomorphism inside
  `Ω_G \ K_prot`.

Unconditionally proved inside this module:
- Stage 1: Initial two-sided smooth generic cap `C₀` from `P1.F_cont` at `(1, 4)` (`UniDrv_01`).
- Stage 2: Raw collar clearance near `‖u‖ = 1` + inner restriction `C_in` (`Sub1BCClose_05A1`).
- Stage 3 (Phase 1): Uniform finite induction clearing all `G7_pos l s` guard sets meeting `C_in`
  inside `Ω_11_38` (`(1, 4) + (3, 10) + (7, 24) = (11, 38)`).
- Stage 4 (Phase 2): Uniform finite induction clearing all Stage-1 branches `(l, i₁) ∈ B_hit`
  via compiled `p1bStep3_p181s3_s2p1_clear_one_stage1_branch` (`S2P1_01`).
- Stage 5: Final `P1BStep2GenericCap` restoration, inner-to-full gluing, and collar-preserving
  kink balancing (`discSelfInterSignSum = 0`) (`S2P1_01`).

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Embedded-Collar Step 2 Piece 1 Statement & Single Named Piece (`k = 1`) -/

section S2P1Defs

/-- **Embedded-Leaf-Collar Step 2 Piece 1 (`P1BStep3P181S3_Step2_P1_EmbeddedCollarGuardClearCap`)**:
Exact Step 2 Phase A target matched to the `(r_L, δ_L)` radii produced by
`p1bStep3_gropeLeafCollarRadius` inside `Step3_Sub1BCClose_05_Step2Assembly4D`. -/
def P1BStep3P181S3_Step2_P1_EmbeddedCollarGuardClearCap : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (P1 : P1BStep3Prop181Step1Data D H5)
    (r_L δ_L : ∀ k s, GropeLeafCapIndex (P1.G7_pos k s).grope → ℝ)
    (_hrL_lo : ∀ k s i, 1 / 2 < r_L k s i) (_hrL_lt1 : ∀ k s i, r_L k s i < 1)
    (_hδL_pos : ∀ k s i, 0 < δ_L k s i)
    (_hδL_small : ∀ k s i, 2 * δ_L k s i < r_L k s i - 1 / 2)
    (_hCol_bij : ∀ k s i (z : Euc4),
      r_L k s i - 2 * δ_L k s i ≤ ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L k s i →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L k s i →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((gropeLeafCap (P1.G7_pos k s).grope i).disc.extMap z) ∘
          (gropeLeafCap (P1.G7_pos k s).grope i).disc.extMap) z))
    (_hCol_inj : ∀ k s i, InjOn (gropeLeafCap (P1.G7_pos k s).grope i).disc.extMap
      {z : Euc4 | r_L k s i - 2 * δ_L k s i ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L k s i ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L k s i})
    (_hCol_disj_in : ∀ k s i, Disjoint
      ((gropeLeafCap (P1.G7_pos k s).grope i).disc.extMap ''
        {z : Euc4 | r_L k s i - δ_L k s i ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
          ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ_L k s i ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + δ_L k s i})
      ((gropeLeafCap (P1.G7_pos k s).grope i).disc.core ''
        {u : ClosedD2 | ‖(u : Euc2)‖ < r_L k s i - δ_L k s i}))
    (k : OG.κ) (j : {j : (P1.dec₁ k).Stage5Idx // (P1.dec₁ k).isPlus5 j = false})
    (p : ((P1.dec₁ k).stage6 j.1).surface.sites.sites),
    ∃ (b : FramedDiskBoundary M OG.obstacleWExt) (C : SmoothCap4D b) (d R : ℝ),
      0 < d ∧ d < 1 ∧ 1 < R ∧
      P1BStep2GenericCap P.orient C ∧
      discSelfInterSignSum P.orient C.disc = 0 ∧
      (∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
        C.disc.extMap (euc2ProdToEuc4 (u, 0)) =
          (P1.T6₁ k).Φ (((P1.dec₁ k).stage6 j.1).surface.chart
            (((P1.dec₁ k).stage6 j.1).surface.sites.outletChart p.1 .second 1
              (complexToEuc2CLE_A8.symm u, 0)))) ∧
      (∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C.disc.extMap)
            (euc2ProdToEuc4 (u, 0)))) ∧
      (∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D C.disc u ∉ (P1.T6₁ k).baseCarrier) ∧
      (∀ l, l ≠ k → Disjoint (range C.disc.core) (P1.T6₁ l).baseCarrier) ∧
      Disjoint (range C.disc.core) OG.obstacleWExt ∧
      (∀ l s, Disjoint (range C.disc.core) (p1bStep3_height2Grope_guardSet (P1.G7_pos l s) (r_L l s))) ∧
      (∀ x ∈ range C.disc.core,
        P1BStep3MixedChain r ε 11 38 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt))

/-- **Sole Open Piece (`k = 1`) for Step 2 Phase A (`P1BStep3P181S3_S2P1_ClearOneGuardSet`)**:
Clears a generic cap `C : SmoothCap4D b_C` off ONE `p1bStep3_height2Grope_guardSet G r_L`
(using `(r_L, δ_L)` from `p1bStep3_gropeLeafCollarRadius`) via a compactly supported ambient
diffeomorphism inside `Ω_G \ K_prot`! -/
def P1BStep3P181S3_S2P1_ClearOneGuardSet : Prop :=
  ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {g : FramedCircle} {Φ : complexTwoSpace → M}
    (G : P1BStep3OutletHeight2Grope orient K_obs g Φ)
    (r_L δ_L : GropeLeafCapIndex G.grope → ℝ)
    (_hrL_lo : ∀ i, 1 / 2 < r_L i) (_hrL_lt1 : ∀ i, r_L i < 1)
    (_hδL_pos : ∀ i, 0 < δ_L i) (_hδL_small : ∀ i, 2 * δ_L i < r_L i - 1 / 2)
    (_hCol_bij : ∀ i (z : Euc4), r_L i - 2 * δ_L i ≤ ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L i → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L i →
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((gropeLeafCap G.grope i).disc.extMap z) ∘
        (gropeLeafCap G.grope i).disc.extMap) z))
    (_hCol_inj : ∀ i, InjOn (gropeLeafCap G.grope i).disc.extMap
      {z : Euc4 | r_L i - 2 * δ_L i ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L i ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L i})
    (_hCol_disj_in : ∀ i, Disjoint
      ((gropeLeafCap G.grope i).disc.extMap '' {z : Euc4 | r_L i - δ_L i ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ_L i ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + δ_L i})
      ((gropeLeafCap G.grope i).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < r_L i - δ_L i}))
    {b_C : FramedDiskBoundary M K_obs} (C : SmoothCap4D b_C)
    (_hGen : P1BStep2GenericCap orient C)
    {Ω_G K_prot : Set M}
    (_hΩ_open : IsOpen Ω_G) (_hΩ_obs : Disjoint Ω_G K_obs)
    (_hΩ_bdy : Disjoint Ω_G (range b_C.map))
    (_hGuard_sub_Ω : p1bStep3_height2Grope_guardSet G r_L ⊆ Ω_G)
    (_hKp_cl : IsClosed K_prot)
    (_hKp_disj_guard : Disjoint K_prot (p1bStep3_height2Grope_guardSet G r_L))
    (_hC_disj_Kp : Disjoint (range C.disc.core) K_prot),
    ∃ (K_supp : Set M) (Φ_d : SmoothDiffeo4D M) (C' : SmoothCap4D b_C),
      IsCompact K_supp ∧ K_supp ⊆ Ω_G \ K_prot ∧
      (∀ x ∉ K_supp, Φ_d x = x) ∧
      range C'.disc.framing = Φ_d '' range C.disc.framing ∧
      range C'.disc.core = Φ_d '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ_d (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) K_prot ∧
      Disjoint (range C'.disc.core) (p1bStep3_height2Grope_guardSet G r_L)

end S2P1Defs

/-! ## Section 2 — Tower Disjointness & Terminal Geometry Helpers -/

section S2P1TowerHelpers

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

private lemma s2p1_r1_sub_tower {T : Tower} (dec : SixLevelTowerDecomp T) :
    dec.r₁.support ⊆ T.support := by
  have heq : T.support = (Tower.attach dec.r₁ dec.h₁).support := congrArg Tower.support dec.eq₁
  rw [heq]; exact Tower.stage _

private lemma s2p1_h1_sub_tower {T : Tower} (dec : SixLevelTowerDecomp T) (i₁ : dec.r₁.Outlet) :
    (dec.h₁ i₁).support ⊆ T.support := by
  have heq : T.support = (Tower.attach dec.r₁ dec.h₁).support := congrArg Tower.support dec.eq₁
  rw [heq]; exact Tower.child_subset dec.h₁ i₁

private lemma s2p1_term_sub_h2_int {T : Tower} (dec : SixLevelTowerDecomp T)
    (hAdm : T.Admissible) (t : T.Terminal) :
    let sig := dec.terminalToSigma t
    (T.terminalBoundary t).support ⊆ (dec.h₂ sig.1.1 sig.1.2.1).interiorSupport := by
  intro sig
  have ht_eq : t = dec.terminalToSigma.symm sig := (dec.terminalToSigma.symm_apply_apply t).symm
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hAdm
  have ha₂ : (Tower.attach (dec.r₂ sig.1.1) (dec.h₂ sig.1.1)).Admissible := dec.eq₂ sig.1.1 ▸ ha₁.sub sig.1.1
  have ha₃ : (Tower.attach (dec.r₃ sig.1.1 sig.1.2.1) (dec.h₃ sig.1.1 sig.1.2.1)).Admissible :=
    dec.eq₃ _ _ ▸ ha₂.sub sig.1.2.1
  have ha₄ : (Tower.attach (dec.r₄ sig.1.1 sig.1.2.1 sig.1.2.2.1) (dec.h₄ sig.1.1 sig.1.2.1 sig.1.2.2.1)).Admissible :=
    dec.eq₄ _ _ _ ▸ ha₃.sub sig.1.2.2.1
  have ha₅ : (Tower.attach (dec.r₅ sig.1.1 sig.1.2.1 sig.1.2.2.1 sig.1.2.2.2.1)
      (dec.h₅ sig.1.1 sig.1.2.1 sig.1.2.2.1 sig.1.2.2.2.1)).Admissible :=
    dec.eq₅ _ _ _ _ ▸ ha₄.sub sig.1.2.2.2.1
  have ha₆ : (Tower.attach (dec.stage6 sig.1)
      (dec.h₆ sig.1.1 sig.1.2.1 sig.1.2.2.1 sig.1.2.2.2.1 sig.1.2.2.2.2)).Admissible :=
    dec.eq₆ _ _ _ _ _ ▸ ha₅.sub sig.1.2.2.2.2
  rw [ht_eq, dec.terminalBoundary_symm sig.1 sig.2, ((ha₆).entry sig.2).framedCircle_image_eq]
  have h1 : ((dec.stage6 sig.1).outletCircle sig.2).support ⊆ (dec.stage6 sig.1).support :=
    ((dec.stage6 sig.1).tips sig.2).trans (dec.stage6 sig.1).nostrict
  have h2 : (dec.stage6 sig.1).support ⊆ (dec.h₅ sig.1.1 sig.1.2.1 sig.1.2.2.1 sig.1.2.2.2.1 sig.1.2.2.2.2).support := by
    have heq := congrArg Tower.support (dec.eq₆ sig.1.1 sig.1.2.1 sig.1.2.2.1 sig.1.2.2.2.1 sig.1.2.2.2.2)
    rw [heq]; exact Tower.stage _
  have h3 : (dec.h₅ sig.1.1 sig.1.2.1 sig.1.2.2.1 sig.1.2.2.2.1 sig.1.2.2.2.2).support ⊆
      (dec.h₄ sig.1.1 sig.1.2.1 sig.1.2.2.1 sig.1.2.2.2.1).support := by
    have heq := congrArg Tower.support (dec.eq₅ sig.1.1 sig.1.2.1 sig.1.2.2.1 sig.1.2.2.2.1)
    rw [heq]; exact Tower.child_subset (dec.h₅ _ _ _ _) _
  have h4 : (dec.h₄ sig.1.1 sig.1.2.1 sig.1.2.2.1 sig.1.2.2.2.1).support ⊆
      (dec.h₃ sig.1.1 sig.1.2.1 sig.1.2.2.1).support := by
    have heq := congrArg Tower.support (dec.eq₄ sig.1.1 sig.1.2.1 sig.1.2.2.1)
    rw [heq]; exact Tower.child_subset (dec.h₄ _ _ _) _
  have h5 : (dec.h₃ sig.1.1 sig.1.2.1 sig.1.2.2.1).support ⊆
      (dec.h₂ sig.1.1 sig.1.2.1).support := by
    have heq := congrArg Tower.support (dec.eq₃ sig.1.1 sig.1.2.1)
    rw [heq]; exact Tower.child_subset (dec.h₃ _ _) _
  have hsub_h2 : ((dec.stage6 sig.1).outletCircle sig.2).support ⊆ (dec.h₂ sig.1.1 sig.1.2.1).support :=
    h1.trans (h2.trans (h3.trans (h4.trans h5)))
  -- Also prove disjointness from `(dec.h₂ sig.1.1 sig.1.2.1).attachingBoundary`:
  intro z hz
  refine ⟨hsub_h2 hz, fun hzb => ?_⟩
  rw [dec.eq₃ _ _, Tower.attachingBoundary] at hzb
  have hz_in_h3 : z ∈ (dec.h₃ sig.1.1 sig.1.2.1 sig.1.2.2.1).support :=
    h4 (h3 (h2 (h1 hz)))
  by_cases hzb3 : z ∈ (dec.h₃ sig.1.1 sig.1.2.1 sig.1.2.2.1).attachingBoundary.support
  · rw [(ha₃.entry sig.1.2.2.1).framedCircle_image_eq] at hzb3
    exact ((dec.r₃ sig.1.1 sig.1.2.1).surface.outgoingBoundary_subset_interior _ hzb3).2 hzb
  · exact disjoint_left.mp (ha₃.interior_disjoint sig.1.2.2.1) ⟨hz_in_h3, hzb3⟩
      ((dec.r₃ _ _).body ((dec.r₃ _ _).surface.attachingBoundary_subset_image hzb))

private lemma s2p1_term_sub_h2 {T : Tower} (dec : SixLevelTowerDecomp T)
    (hAdm : T.Admissible) (t : T.Terminal) :
    (T.terminalBoundary t).support ⊆ (dec.h₂ (dec.terminalToSigma t).1.1 (dec.terminalToSigma t).1.2.1).support :=
  (s2p1_term_sub_h2_int dec hAdm t).trans sdiff_subset

private lemma s2p1_h2_sub_h1_int {T : Tower} (dec : SixLevelTowerDecomp T)
    (hAdm : T.Admissible) (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).interiorSupport := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hAdm
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  intro z hz
  refine ⟨(p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset (Or.inr (mem_iUnion.mpr ⟨i₂, hz⟩)), fun hzb => ?_⟩
  rw [dec.eq₂ i₁, Tower.attachingBoundary] at hzb
  by_cases hzb2 : z ∈ (dec.h₂ i₁ i₂).attachingBoundary.support
  · rw [(ha₂.entry i₂).framedCircle_image_eq] at hzb2
    exact ((dec.r₂ i₁).surface.outgoingBoundary_subset_interior i₂.1 hzb2).2 hzb
  · exact disjoint_left.mp (ha₂.interior_disjoint i₂) ⟨hz, hzb2⟩
      ((dec.r₂ i₁).body ((dec.r₂ i₁).surface.attachingBoundary_subset_image hzb))

private lemma s2p1_term_sub_h1_int {T : Tower} (dec : SixLevelTowerDecomp T)
    (hAdm : T.Admissible) (t : T.Terminal) :
    (T.terminalBoundary t).support ⊆ (dec.h₁ (dec.terminalToSigma t).1.1).interiorSupport :=
  (s2p1_term_sub_h2 dec hAdm t).trans (s2p1_h2_sub_h1_int dec hAdm _ _)

private lemma s2p1_opposite_side_terms_disj {T : Tower} (dec : SixLevelTowerDecomp T)
    (hAdm : T.Admissible) {t₁ t₂ : T.Terminal}
    (hOpp : dec.isPlusTerminal t₁ ≠ dec.isPlusTerminal t₂) :
    Disjoint (T.terminalBoundary t₁).support (T.terminalBoundary t₂).support := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hAdm
  let s₁ := dec.terminalToSigma t₁
  let s₂ := dec.terminalToSigma t₂
  by_cases h1 : s₁.1.1 = s₂.1.1
  · have h2ne : s₁.1.2.1 ≠ h1 ▸ s₂.1.2.1 := by
      intro h2eq
      apply hOpp
      dsimp only [SixLevelTowerDecomp.isPlusTerminal, SixLevelTowerDecomp.isPlus5]
      change dec.isPlus2 s₁.1.2.1 = dec.isPlus2 s₂.1.2.1
      rcases s₁ with ⟨⟨a₁, a₂, _⟩, _⟩; rcases s₂ with ⟨⟨b₁, b₂, _⟩, _⟩
      dsimp only at h1 h2eq; subst h1; subst h2eq; rfl
    have ha₂ : (Tower.attach (dec.r₂ s₁.1.1) (dec.h₂ s₁.1.1)).Admissible := dec.eq₂ s₁.1.1 ▸ ha₁.sub s₁.1.1
    refine (ha₂.sibling_interior_disjoint h2ne).mono (s2p1_term_sub_h2_int dec hAdm t₁) ?_
    have hsub : (dec.h₂ s₂.1.1 s₂.1.2.1).support = (dec.h₂ s₁.1.1 (h1 ▸ s₂.1.2.1)).support := by
      rcases s₁ with ⟨⟨a₁, _⟩, _⟩; rcases s₂ with ⟨⟨b₁, b₂, _⟩, _⟩; dsimp only at h1; subst h1; rfl
    rw [← hsub]; exact s2p1_term_sub_h2 dec hAdm t₂
  · exact (ha₁.sibling_interior_disjoint h1).mono (s2p1_term_sub_h1_int dec hAdm t₁)
      ((s2p1_term_sub_h1_int dec hAdm t₂).trans sdiff_subset)

private lemma s2p1_term_disj_any_r2 {T : Tower} (dec : SixLevelTowerDecomp T)
    (hAdm : T.Admissible) (t : T.Terminal) (i₁ : dec.r₁.Outlet) :
    Disjoint (T.terminalBoundary t).support (dec.r₂ i₁).surface.image := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hAdm
  by_cases h1 : (dec.terminalToSigma t).1.1 = i₁
  · have ha₂ : (Tower.attach (dec.r₂ (dec.terminalToSigma t).1.1)
        (dec.h₂ (dec.terminalToSigma t).1.1)).Admissible := dec.eq₂ _ ▸ ha₁.sub _
    rw [← h1]
    exact (ha₂.interior_disjoint (dec.terminalToSigma t).1.2.1).mono
      (s2p1_term_sub_h2_int dec hAdm t) (dec.r₂ _).body
  · exact (ha₁.sibling_interior_disjoint h1).mono (s2p1_term_sub_h1_int dec hAdm t)
      (subset_union_left.trans (p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset)

private lemma s2p1_towerActive_h1_sub_tower {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) :
    p1bStep2_towerActiveAboveRoot (dec.h₁ i₁) ⊆ p1bStep2_towerActiveAboveRoot T := by
  have heq : p1bStep2_towerActiveAboveRoot T = p1bStep2_towerActiveAboveRoot (Tower.attach dec.r₁ dec.h₁) :=
    congrArg p1bStep2_towerActiveAboveRoot dec.eq₁
  rw [heq]; dsimp only [p1bStep2_towerActiveAboveRoot]
  intro z hz
  exact Or.inl (mem_iUnion.mpr ⟨i₁, Or.inr hz⟩)

private lemma s2p1_r2_reg_sub_h1_int {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) :
    (dec.r₂ i₁).surface.parametrization '' (dec.r₂ i₁).surface.sites.regularInterior ⊆
      (dec.h₁ i₁).interiorSupport := by
  rintro _ ⟨a, ha, rfl⟩
  have h1 : (dec.r₂ i₁).surface.parametrization a ∈ (dec.r₂ i₁).surface.interiorImage := by
    rw [(dec.r₂ i₁).surface.interiorImage_eq_image]; exact ⟨a, ha.1, rfl⟩
  refine ⟨(p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset (Or.inl h1.1), fun hzb => ?_⟩
  rw [dec.eq₂ i₁, Tower.attachingBoundary] at hzb; exact h1.2 hzb

private lemma s2p1_baseRest_disj_h1_int {l : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D H5.U l) (dec : SixLevelTowerDecomp T6.tower)
    (hColL : ∀ (dec' : SixLevelTowerDecomp T6.tower) (i₁ : dec'.r₁.Outlet),
      Disjoint (range T6.collar.collarMap ∪ T6.Φ '' T6.L) (T6.Φ '' (dec'.h₁ i₁).support))
    (i₁ : dec.r₁.Outlet) :
    Disjoint (T6.Φ '' (dec.r₁.support ∪ T6.L) ∪ range T6.collar.collarMap ∪
        ⋃ i₁' : {i₁' : dec.r₁.Outlet // i₁' ≠ i₁}, T6.Φ '' (dec.h₁ i₁'.1).support)
      (T6.Φ '' (dec.h₁ i₁).interiorSupport) := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have hh1_W : (dec.h₁ i₁).support ⊆ T6.W :=
    (s2p1_h1_sub_tower dec i₁).trans (subset_union_left.trans T6.base_sub)
  have hr1_W : dec.r₁.support ⊆ T6.W :=
    (s2p1_r1_sub_tower dec).trans (subset_union_left.trans T6.base_sub)
  have hCol_int : Disjoint (range T6.collar.collarMap ∪ T6.Φ '' T6.L) (T6.Φ '' (dec.h₁ i₁).interiorSupport) :=
    (hColL dec i₁).mono_right (image_mono sdiff_subset)
  refine Disjoint.union_left (Disjoint.union_left ?_ (hCol_int.mono_left subset_union_left)) ?_
  · rw [image_union]; refine Disjoint.union_left ?_ (hCol_int.mono_left subset_union_right)
    rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
    have hxy := T6.injective (hh1_W hy.1) (hr1_W hx) hEq
    exact disjoint_left.mp (ha₁.interior_disjoint i₁) hy (hxy ▸ hx)
  · refine disjoint_iUnion_left.mpr fun ⟨i₁', hne⟩ => ?_
    have hh1'_W : (dec.h₁ i₁').support ⊆ T6.W :=
      (s2p1_h1_sub_tower dec i₁').trans (subset_union_left.trans T6.base_sub)
    rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
    have hxy := T6.injective (hh1_W hy.1) (hh1'_W hx) hEq
    exact disjoint_left.mp (ha₁.sibling_interior_disjoint hne.symm) hy (hxy ▸ hx)

private lemma s2p1_raw_clean_near_circle {k : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D H5.U k) (dec : SixLevelTowerDecomp T6.tower)
    (hColL : ∀ (dec' : SixLevelTowerDecomp T6.tower) (i₁ : dec'.r₁.Outlet),
      Disjoint (range T6.collar.collarMap ∪ T6.Φ '' T6.L) (T6.Φ '' (dec'.h₁ i₁).support))
    (t : T6.tower.Terminal) (g : FramedCircle)
    (hg_germ : SameBoundaryGerm g.chart (T6.tower.terminalBoundary t).chart)
    {O : Set M} (hO_open : IsOpen O) (hO_sub : T6.Φ '' g.support ⊆ O)
    {d₀ R₀ : ℝ} (hd₀_lt1 : d₀ < 1) (hR₀_gt1 : 1 < R₀)
    (hRaw_cont : ContinuousOn (fun u : Euc2 => T6.Φ (g.chart (complexToEuc2CLE_A8.symm u, 0)))
      {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀}) :
    ∃ d₁ R₁ : ℝ, d₀ < d₁ ∧ d₁ < 1 ∧ 1 < R₁ ∧ R₁ < R₀ ∧
      (∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < R₁ → T6.Φ (g.chart (complexToEuc2CLE_A8.symm u, 0)) ∈ O) ∧
      (∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < 1 → T6.Φ (g.chart (complexToEuc2CLE_A8.symm u, 0)) ∉ T6.baseCarrier) := by
  let raw : Euc2 → M := fun u => T6.Φ (g.chart (complexToEuc2CLE_A8.symm u, 0))
  have hCol_cpt : IsCompact (range T6.collar.collarMap) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
        IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
    exact isCompact_range T6.collar.isEmbedding.continuous
  have hg_sub_h1 : g.support ⊆ (dec.h₁ (dec.terminalToSigma t).1.1).support := by
    rw [hg_germ.framedCircle_image_eq]
    exact (s2p1_term_sub_h1_int dec T6.admissible t).trans sdiff_subset
  have hg_disj_col : Disjoint (T6.Φ '' g.support) (range T6.collar.collarMap) :=
    ((hColL dec (dec.terminalToSigma t).1.1).mono subset_union_left (image_mono hg_sub_h1)).symm
  let O' : Set M := O ∩ (range T6.collar.collarMap)ᶜ
  have hO'_open : IsOpen O' := hO_open.inter hCol_cpt.isClosed.isOpen_compl
  let Ann0 : Set Euc2 := {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀}
  have hAnn0_o : IsOpen Ann0 :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hS1_sub : Metric.sphere (0 : Euc2) 1 ⊆ Ann0 ∩ raw ⁻¹' O' := by
    intro u hu
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hmem_g : g.chart (complexToEuc2CLE_A8.symm u, 0) ∈ g.support :=
      ⟨_, attachingCircle_iff.mpr ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact hu1, rfl⟩, rfl⟩
    exact ⟨⟨by linarith, by linarith⟩, hO_sub ⟨_, hmem_g, rfl⟩,
      fun hc => disjoint_left.mp hg_disj_col ⟨_, hmem_g, rfl⟩ hc⟩
  obtain ⟨δ₁, hδ₁0, hδ₁_sub⟩ := (isCompact_sphere (0 : Euc2) 1).exists_thickening_subset_open
    (hRaw_cont.isOpen_inter_preimage hAnn0_o hO'_open) hS1_sub
  obtain ⟨H, hHo, hHcont, hHd⟩ := g.diffeoOn.extends_to_open isCompact_attachingCircle
  have hNearW : (fun z : complexTwoSpace => z ∈ H ∩ g.chart ⁻¹' T6.W) =ᶠ[𝓝ˢ attachingCircle]
      (fun _ => True) := by
    filter_upwards [(hHd.cont.isOpen_inter_preimage hHo T6.openW).mem_nhdsSet.mpr (fun z hz =>
      ⟨hHcont hz, T6.base_sub (Or.inl (T6.tower.outlet_subset t
        (hg_germ.framedCircle_image_eq ▸ ⟨z, hz, rfl⟩)))⟩)] with z hz
    exact propext ⟨fun _ => trivial, fun _ => hz⟩
  obtain ⟨q₁, _, hq₁0, _, hs₁0, _, hboxW⟩ := exists_annular_box_of_eventuallyEq_attachingCircle_ST hNearW
  obtain ⟨q₂, _, hq₂0, _, hs₂0, _, hboxG⟩ :=
    exists_annular_box_of_eventuallyEq_attachingCircle_ST ((T6.D_germ t).trans hg_germ.symm)
  let δ : ℝ := min (δ₁ / 2) (min (q₁ / 2) (min (q₂ / 2) (min ((1 - d₀) / 2) (min ((R₀ - 1) / 2) (1 / 2)))))
  have hδ0 : 0 < δ := lt_min (half_pos hδ₁0) (lt_min (half_pos hq₁0)
    (lt_min (half_pos hq₂0) (lt_min (by linarith) (lt_min (by linarith) (by norm_num)))))
  have hδ_lt1 : δ < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁0)
  have hδ_q1 : δ < q₁ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hq₁0)
  have hδ_q2 : δ < q₂ := lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self hq₂0)
  have hδ_d : δ < 1 - d₀ := lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) (by linarith)
  have hδ_R : δ < R₀ - 1 := lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))) (by linarith)
  have hδ_half : δ ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hu_O' : ∀ u : Euc2, 1 - δ < ‖u‖ → ‖u‖ < 1 + δ → raw u ∈ O' := fun u hu1 hu2 => by
    have hu_pos : 0 < ‖u‖ := by linarith
    let u0 : Euc2 := ‖u‖⁻¹ • u
    have hu0_mem : u0 ∈ Metric.sphere (0 : Euc2) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hu_pos.le,
        inv_mul_cancel₀ hu_pos.ne']
    have hdist : dist u u0 < δ₁ := by
      rw [dist_eq_norm]
      have hsub : u - u0 = (1 - ‖u‖⁻¹) • u := by rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, show |1 - ‖u‖⁻¹| * ‖u‖ = |‖u‖ - 1| by
        rw [← abs_of_pos hu_pos, ← abs_mul, abs_of_pos hu_pos]
        congr 1; field_simp [hu_pos.ne']]
      exact (abs_lt.mpr ⟨by linarith, by linarith⟩).trans hδ_lt1
    exact (hδ₁_sub (Metric.mem_thickening_iff.mpr ⟨u0, hu0_mem, hdist⟩)).2
  refine ⟨1 - δ, 1 + δ, by linarith, by linarith, by linarith, by linarith,
    fun u hu1 hu2 => (hu_O' u hu1 hu2).1, fun u hu1 hu2 hbase => ?_⟩
  rcases hbase with ⟨y, hy, hEqy⟩ | hcol
  · let z : complexTwoSpace := (complexToEuc2CLE_A8.symm u, 0)
    have hz1 : ‖z.1‖ = ‖u‖ := complexToEuc2CLE_A8_symm_norm u
    have hzW : g.chart z ∈ T6.W :=
      ((hboxW z (by rw [hz1]; linarith) (by rw [hz1]; linarith) (by simpa [z] using hs₁0)).mpr trivial).2
    have hD_eq : T6.D_o t z = g.chart z :=
      hboxG z (by rw [hz1]; linarith) (by rw [hz1]; linarith) (by simpa [z] using hs₂0)
    have hyz : g.chart z = y := T6.injective hzW (T6.base_sub hy) hEqy.symm
    have hinU : T6.D_o t z ∈ T6.U_mod t :=
      T6.model_disk t ⟨z, ⟨mem_ball_zero_iff.mpr (hz1.trans_lt hu2), rfl⟩, rfl⟩
    exact disjoint_left.mp (T6.model_avoid t) hinU (hD_eq.trans hyz ▸ hy)
  · exact (hu_O' u hu1 (by linarith)).2 hcol

end S2P1TowerHelpers

/-! ## Section 3 — Modular Phase Lemmas & Main Top-Down Assembly (`k = 1`) -/

section S2P1Assembly

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 1600000 in
private lemma s2p1_phase1_clear_guards
    (hClearGuard : P1BStep3P181S3_S2P1_ClearOneGuardSet)
    (P1 : P1BStep3Prop181Step1Data D H5)
    (r_L δ_L : ∀ k (s : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}),
      GropeLeafCapIndex (P1.G7_pos k s).grope → ℝ)
    (hrL_lo : ∀ k s i, 1 / 2 < r_L k s i) (hrL_lt1 : ∀ k s i, r_L k s i < 1)
    (hδL_pos : ∀ k s i, 0 < δ_L k s i) (hδL_small : ∀ k s i, 2 * δ_L k s i < r_L k s i - 1 / 2)
    (hCol_bij : ∀ k s i (z : Euc4), r_L k s i - 2 * δ_L k s i ≤ ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L k s i → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L k s i →
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((gropeLeafCap (P1.G7_pos k s).grope i).disc.extMap z) ∘
        (gropeLeafCap (P1.G7_pos k s).grope i).disc.extMap) z))
    (hCol_inj : ∀ k s i, InjOn (gropeLeafCap (P1.G7_pos k s).grope i).disc.extMap
      {z : Euc4 | r_L k s i - 2 * δ_L k s i ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L k s i ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L k s i})
    (hCol_disj_in : ∀ k s i, Disjoint
      ((gropeLeafCap (P1.G7_pos k s).grope i).disc.extMap ''
        {z : Euc4 | r_L k s i - δ_L k s i ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
          ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ_L k s i ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + δ_L k s i})
      ((gropeLeafCap (P1.G7_pos k s).grope i).disc.core ''
        {u : ClosedD2 | ‖(u : Euc2)‖ < r_L k s i - δ_L k s i}))
    {Ω_11_38 A_out K_R1 K_out_B K_out_G : Set M}
    (hΩ11_o : IsOpen Ω_11_38) (hΩ11_obs : Disjoint Ω_11_38 OG.obstacleWExt)
    (hAout_cpt : IsCompact A_out)
    (hKR1_cl : IsClosed K_R1) (hKoutB_cl : IsClosed K_out_B) (hKoutG_cl : IsClosed K_out_G)
    (G_hit : Finset (Σ l : OG.κ, {t : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal t = true}))
    (hGuard_in_Ω11 : ∀ a ∈ G_hit, p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2) ⊆ Ω_11_38)
    (hAout_disj_guard : ∀ a ∈ G_hit, Disjoint A_out (p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)))
    (hGuard_disj_KR1 : ∀ a ∈ G_hit, Disjoint (p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)) K_R1)
    (hGuard_disj_outB : ∀ a ∈ G_hit, Disjoint (p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)) K_out_B)
    (hGuard_disj_outG : ∀ a ∈ G_hit, Disjoint (p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)) K_out_G)
    (hGuard_pw : Pairwise fun a₁ a₂ : Σ l : OG.κ, {t : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal t = true} =>
      Disjoint (p1bStep3_height2Grope_guardSet (P1.G7_pos a₁.1 a₁.2) (r_L a₁.1 a₁.2))
        (p1bStep3_height2Grope_guardSet (P1.G7_pos a₂.1 a₂.2) (r_L a₂.1 a₂.2)))
    {b_in : FramedDiskBoundary M OG.obstacleWExt}
    (hbin_disj_guard : ∀ a ∈ G_hit, Disjoint (range b_in.map) (p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)))
    (C_in : SmoothCap4D b_in)
    (hCin_Ω : range C_in.disc.core ⊆ Ω_11_38)
    (hCin_gen : P1BStep2GenericCap P.orient C_in)
    (hCin_Aout : ∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D C_in.disc u ∉ A_out)
    (hCin_R1 : Disjoint (range C_in.disc.core) K_R1)
    (hCin_outB : Disjoint (range C_in.disc.core) K_out_B)
    (hCin_outG : Disjoint (range C_in.disc.core) K_out_G) :
    ∃ C_1 : SmoothCap4D b_in,
      range C_1.disc.core ⊆ Ω_11_38 ∧
      P1BStep2GenericCap P.orient C_1 ∧
      ((C_1.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C_in.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      (∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D C_1.disc u ∉ A_out) ∧
      Disjoint (range C_1.disc.core) K_R1 ∧
      Disjoint (range C_1.disc.core) K_out_B ∧
      Disjoint (range C_1.disc.core) K_out_G ∧
      ∀ a ∈ G_hit, Disjoint (range C_1.disc.core) (p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  let PosIdx := Σ l : OG.κ, {t : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal t = true}
  let guard (a : PosIdx) : Set M := p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)
  have hInd : ∀ s_done : Finset PosIdx, s_done ⊆ G_hit →
      ∃ C_s : SmoothCap4D b_in,
        range C_s.disc.core ⊆ Ω_11_38 ∧
        P1BStep2GenericCap P.orient C_s ∧
        ((C_s.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C_in.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        (∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D C_s.disc u ∉ A_out) ∧
        Disjoint (range C_s.disc.core) K_R1 ∧
        Disjoint (range C_s.disc.core) K_out_B ∧
        Disjoint (range C_s.disc.core) K_out_G ∧
        ∀ a ∈ s_done, Disjoint (range C_s.disc.core) (guard a) := by
    intro s_done
    induction s_done using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨C_in, hCin_Ω, hCin_gen, EventuallyEq.rfl, hCin_Aout, hCin_R1, hCin_outB, hCin_outG,
        fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert a₀ s_rest ha₀ ih =>
      intro hsub
      obtain ⟨C_r, hCr_Ω, hCr_gen, hCr_germ, hCr_Aout, hCr_R1, hCr_outB, hCr_outG, hCr_done⟩ :=
        ih ((Finset.subset_insert a₀ s_rest).trans hsub)
      have ha₀_hit : a₀ ∈ G_hit := hsub (Finset.mem_insert_self a₀ s_rest)
      let K_done : Set M := ⋃ a ∈ s_rest, guard a
      have hKdone_cl : IsClosed K_done := isClosed_biUnion_finset fun a _ =>
        (p1bStep3_height2Grope_guardSet_isCompact _ _).isClosed
      let K_prot_base : Set M := OG.obstacleWExt ∪ K_R1 ∪ K_out_B ∪ K_out_G ∪ K_done
      have hKpb_cl : IsClosed K_prot_base :=
        (((OG.isClosed_obstacleWExt.union hKR1_cl).union hKoutB_cl).union hKoutG_cl).union hKdone_cl
      have hCr_disj_Kpb : Disjoint (range C_r.disc.core) K_prot_base :=
        Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
          (hΩ11_obs.mono_left hCr_Ω) hCr_R1) hCr_outB) hCr_outG)
          (disjoint_iUnion₂_right.mpr hCr_done)
      have hKpb_disj_g0 : Disjoint K_prot_base (guard a₀) := by
        refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_) ?_) ?_
        · exact ((P1.G7_pos a₀.1 a₀.2).obs_clear.mono_left (p1bStep3_height2Grope_guardSet_subset_carrier _ _)).symm
        · exact (hGuard_disj_KR1 a₀ ha₀_hit).symm
        · exact (hGuard_disj_outB a₀ ha₀_hit).symm
        · exact (hGuard_disj_outG a₀ ha₀_hit).symm
        · exact disjoint_iUnion₂_left.mpr fun a ha => hGuard_pw (fun h => ha₀ (h ▸ ha))
      let Ω_G : Set M := Ω_11_38 \ (A_out ∪ range b_in.map)
      have hΩG_o : IsOpen Ω_G := hΩ11_o.sdiff (hAout_cpt.union (isCompact_range b_in.isEmbedding.continuous)).isClosed
      have hΩG_obs : Disjoint Ω_G OG.obstacleWExt := hΩ11_obs.mono_left sdiff_subset
      have hΩG_bdy : Disjoint Ω_G (range b_in.map) := disjoint_left.mpr fun _ hx hb => hx.2 (Or.inr hb)
      have hg0_sub_ΩG : guard a₀ ⊆ Ω_G := fun x hx => ⟨hGuard_in_Ω11 a₀ ha₀_hit hx, by
        rintro (hA | hb)
        · exact disjoint_left.mp (hAout_disj_guard a₀ ha₀_hit) hA hx
        · exact disjoint_left.mp (hbin_disj_guard a₀ ha₀_hit) hb hx⟩
      obtain ⟨K_supp, Φ_d, C_n, _, hKsupp_sub, hΦd_out, _, hCn_core, hCn_pt, hCn_gen, hCn_germ,
          hCn_Kpb, hCn_g0⟩ :=
        hClearGuard P.orient (P1.G7_pos a₀.1 a₀.2) (r_L a₀.1 a₀.2) (δ_L a₀.1 a₀.2)
          (hrL_lo a₀.1 a₀.2) (hrL_lt1 a₀.1 a₀.2) (hδL_pos a₀.1 a₀.2) (hδL_small a₀.1 a₀.2)
          (hCol_bij a₀.1 a₀.2) (hCol_inj a₀.1 a₀.2) (hCol_disj_in a₀.1 a₀.2)
          C_r hCr_gen hΩG_o hΩG_obs hΩG_bdy hg0_sub_ΩG hKpb_cl hKpb_disj_g0 hCr_disj_Kpb
      have hΦd_fix_Aout : ∀ y ∈ A_out, Φ_d y = y := fun y hy =>
        hΦd_out y fun hK => (hKsupp_sub hK).1.2 (Or.inl hy)
      refine ⟨C_n, ?_, hCn_gen, hCn_germ.trans hCr_germ, ?_,
        hCn_Kpb.mono_right (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))),
        hCn_Kpb.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left)),
        hCn_Kpb.mono_right (subset_union_right.trans subset_union_left), fun a ha => ?_⟩
      · rw [hCn_core]; rintro _ ⟨x, hx, rfl⟩
        by_cases hxK : x ∈ K_supp
        · by_contra hnot
          exact hnot ((Φ_d.injective (hΦd_out _ fun hk => hnot (hKsupp_sub hk).1.1)).symm ▸ (hKsupp_sub hxK).1.1)
        · rw [hΦd_out x hxK]; exact hCr_Ω hx
      · intro u hu hA
        rw [hCn_pt u] at hA
        have hEq : discCoreMap4D C_r.disc u = Φ_d (discCoreMap4D C_r.disc u) :=
          Φ_d.injective (hΦd_fix_Aout _ hA).symm
        exact hCr_Aout u hu (hEq.symm ▸ hA)
      · rcases Finset.mem_insert.mp ha with rfl | hrest
        · exact hCn_g0
        · exact hCn_Kpb.mono_right ((subset_biUnion_of_mem hrest).trans subset_union_right)
  exact hInd G_hit Subset.rfl

set_option maxHeartbeats 1600000 in
private lemma s2p1_phase2_clear_branches
    (P1 : P1BStep3Prop181Step1Data D H5)
    (r_L : ∀ k (s : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}),
      GropeLeafCapIndex (P1.G7_pos k s).grope → ℝ)
    {Ω_11_38 : Set M} (hΩ11_o : IsOpen Ω_11_38)
    (hΩ11_ctrl : HasControlDiameter r (p1bEpsInt ε) Ω_11_38)
    (hΩ11_obs : Disjoint Ω_11_38 OG.obstacleWExt)
    (hBase_eq_decomp : ∀ m : OG.κ, (P1.T6₁ m).baseCarrier =
      ((P1.T6₁ m).Φ '' ((P1.dec₁ m).r₁.support ∪ (P1.T6₁ m).L) ∪ range (P1.T6₁ m).collar.collarMap) ∪
      ⋃ i₁ : (P1.dec₁ m).r₁.Outlet, (P1.T6₁ m).Φ '' ((P1.dec₁ m).h₁ i₁).support)
    (hGuard_inter_ownBase : ∀ a : Σ l : OG.κ, {t : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal t = true},
      p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2) ∩ (P1.T6₁ a.1).baseCarrier ⊆
        (P1.T6₁ a.1).Φ '' ((P1.T6₁ a.1).tower.terminalBoundary a.2.1).support)
    (hAllGuard_cl : IsClosed (⋃ a : Σ l : OG.κ, {t : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal t = true},
      p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)))
    (hAllR1_cl : IsClosed (⋃ m : OG.κ,
      (P1.T6₁ m).Φ '' ((P1.dec₁ m).r₁.support ∪ (P1.T6₁ m).L) ∪ range (P1.T6₁ m).collar.collarMap))
    (hBranch_cpt : ∀ b : Σ l : OG.κ, (P1.dec₁ l).r₁.Outlet,
      IsCompact ((P1.T6₁ b.1).Φ '' ((P1.dec₁ b.1).h₁ b.2).support))
    {raw : Euc2 → M} {d₁ r_in R₁ : ℝ}
    (hd₁_pos : 0 < d₁) (hrin_gt : d₁ < r_in) (hrin_lt1 : r_in < 1) (hR₁_gt1 : 1 < R₁)
    (hRaw_cd₁ : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ raw {u : Euc2 | d₁ < ‖u‖ ∧ ‖u‖ < R₁})
    (hRaw_imm₁ : ∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < R₁ → IsManifoldImmersionAt 2 4 raw u)
    (hRaw_inj₁ : InjOn raw {u : Euc2 | d₁ < ‖u‖ ∧ ‖u‖ < R₁})
    (B_hit : Finset (Σ l : OG.κ, (P1.dec₁ l).r₁.Outlet))
    (hBranch_in_Ω11 : ∀ b ∈ B_hit, (P1.T6₁ b.1).Φ '' ((P1.dec₁ b.1).h₁ b.2).support ⊆ Ω_11_38)
    (hSclean_in_Ω11 : ∀ b ∈ B_hit, (P1.S_clean b.1 b.2).closedCarrier ⊆ Ω_11_38)
    (hRaw_disj_branch : ∀ b : Σ l : OG.κ, (P1.dec₁ l).r₁.Outlet,
      ∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < 1 → raw u ∉ (P1.T6₁ b.1).Φ '' ((P1.dec₁ b.1).h₁ b.2).support)
    (hAout_disj_act : ∀ b : Σ l : OG.κ, (P1.dec₁ l).r₁.Outlet,
      Disjoint (raw '' {w : Euc2 | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ 1})
        ((P1.T6₁ b.1).Φ '' p1bStep2_towerActiveAboveRoot ((P1.dec₁ b.1).h₁ b.2)))
    (hAout_disj_r2 : ∀ b : Σ l : OG.κ, (P1.dec₁ l).r₁.Outlet,
      Disjoint (raw '' {w : Euc2 | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ 1})
        ((P1.T6₁ b.1).Φ '' ((P1.dec₁ b.1).r₂ b.2).surface.image))
    (hAout_disj_Sclean : ∀ b : Σ l : OG.κ, (P1.dec₁ l).r₁.Outlet,
      Disjoint (raw '' {w : Euc2 | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ 1}) (P1.S_clean b.1 b.2).closedCarrier)
    (hKoutB_cl : IsClosed (⋃ b : {b : Σ l : OG.κ, (P1.dec₁ l).r₁.Outlet // b ∉ B_hit},
      (P1.T6₁ b.1.1).Φ '' ((P1.dec₁ b.1.1).h₁ b.1.2).support))
    {b_in : FramedDiskBoundary M OG.obstacleWExt} (C_1 : SmoothCap4D b_in) {d₁_in R₁_in : ℝ}
    (hd1in_gt : d₁ / r_in < d₁_in) (hd1in_lt1 : d₁_in < 1)
    (hR1in_gt1 : 1 < R₁_in) (hR1in_lt : R₁_in < R₁ / r_in)
    (hC1_Ω : range C_1.disc.core ⊆ Ω_11_38)
    (hC1_match : ∀ u : Euc2, d₁_in < ‖u‖ → ‖u‖ < R₁_in → C_1.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw (r_in • u))
    (hC1_Aout : ∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D C_1.disc u ∉ raw '' {w : Euc2 | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ 1})
    (hC1_allGuard : Disjoint (range C_1.disc.core)
      (⋃ a : Σ l : OG.κ, {t : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal t = true},
        p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)))
    (hC1_R1 : Disjoint (range C_1.disc.core)
      (⋃ m : OG.κ, (P1.T6₁ m).Φ '' ((P1.dec₁ m).r₁.support ∪ (P1.T6₁ m).L) ∪ range (P1.T6₁ m).collar.collarMap))
    (hC1_outB : Disjoint (range C_1.disc.core)
      (⋃ b : {b : Σ l : OG.κ, (P1.dec₁ l).r₁.Outlet // b ∉ B_hit},
        (P1.T6₁ b.1.1).Φ '' ((P1.dec₁ b.1.1).h₁ b.1.2).support)) :
    ∃ (b_2 : FramedDiskBoundary M OG.obstacleWExt) (C_2 : SmoothCap4D b_2) (d_2 R_2 : ℝ),
      d₁ / r_in < d_2 ∧ d_2 < 1 ∧ 1 < R_2 ∧ R_2 < R₁ / r_in ∧
      range C_2.disc.core ⊆ Ω_11_38 ∧
      (∀ u : Euc2, d_2 < ‖u‖ → ‖u‖ < R_2 → C_2.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw (r_in • u)) ∧
      (∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D C_2.disc u ∉ raw '' {w : Euc2 | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ 1}) ∧
      Disjoint (range C_2.disc.core)
        (⋃ a : Σ l : OG.κ, {t : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal t = true},
          p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)) ∧
      Disjoint (range C_2.disc.core) (⋃ m : OG.κ, (P1.T6₁ m).baseCarrier) := by
  classical
  have hrin_pos : 0 < r_in := hd₁_pos.trans hrin_gt
  let PosIdx := Σ l : OG.κ, {t : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal t = true}
  let BranchIdx := Σ l : OG.κ, (P1.dec₁ l).r₁.Outlet
  let guard (a : PosIdx) : Set M := p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)
  let r1LCol (m : OG.κ) : Set M :=
    (P1.T6₁ m).Φ '' ((P1.dec₁ m).r₁.support ∪ (P1.T6₁ m).L) ∪ range (P1.T6₁ m).collar.collarMap
  let branchSet (b : BranchIdx) : Set M := (P1.T6₁ b.1).Φ '' ((P1.dec₁ b.1).h₁ b.2).support
  let A_out : Set M := raw '' {w : Euc2 | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ 1}
  let K_out_B : Set M := ⋃ b : {b : BranchIdx // b ∉ B_hit}, branchSet b.1
  have hInd : ∀ B_done : Finset BranchIdx, B_done ⊆ B_hit →
      ∃ (b_c : FramedDiskBoundary M OG.obstacleWExt) (C_c : SmoothCap4D b_c) (d_c R_c : ℝ),
        d₁ / r_in < d_c ∧ d_c < 1 ∧ 1 < R_c ∧ R_c < R₁ / r_in ∧
        range C_c.disc.core ⊆ Ω_11_38 ∧
        (∀ u : Euc2, d_c < ‖u‖ → ‖u‖ < R_c → C_c.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw (r_in • u)) ∧
        (∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D C_c.disc u ∉ A_out) ∧
        Disjoint (range C_c.disc.core) (⋃ a : PosIdx, guard a) ∧
        Disjoint (range C_c.disc.core) (⋃ m : OG.κ, r1LCol m) ∧
        Disjoint (range C_c.disc.core) K_out_B ∧
        ∀ b ∈ B_done, Disjoint (range C_c.disc.core) (branchSet b) := by
    intro B_done
    induction B_done using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨b_in, C_1, d₁_in, R₁_in, hd1in_gt, hd1in_lt1, hR1in_gt1, hR1in_lt,
        hC1_Ω, hC1_match, hC1_Aout, hC1_allGuard, hC1_R1, hC1_outB, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert b₀ B_rest hb₀ ih =>
      intro hsub
      obtain ⟨b_r, C_r, d_r, R_r, hdr_gt, hdr_lt1, hRr_gt1, hRr_lt, hCr_Ω, hCr_match,
          hCr_Aout, hCr_guard, hCr_R1, hCr_outB, hCr_done⟩ :=
        ih ((Finset.subset_insert b₀ B_rest).trans hsub)
      have hb₀_hit : b₀ ∈ B_hit := hsub (Finset.mem_insert_self b₀ B_rest)
      rcases b₀ with ⟨k₀, i₀⟩
      let K_doneB : Set M := ⋃ b ∈ B_rest, branchSet b
      have hKdoneB_cl : IsClosed K_doneB := isClosed_biUnion_finset fun b _ => (hBranch_cpt b).isClosed
      let K_keep_all : Set M := (⋃ a : PosIdx, guard a) ∪ (⋃ m : OG.κ, r1LCol m) ∪ K_out_B ∪ K_doneB
      have hKall_cl : IsClosed K_keep_all :=
        ((hAllGuard_cl.union hAllR1_cl).union hKoutB_cl).union hKdoneB_cl
      have hCr_disj_Kall : Disjoint (range C_r.disc.core) K_keep_all :=
        Disjoint.union_right (Disjoint.union_right (Disjoint.union_right hCr_guard hCr_R1) hCr_outB)
          (disjoint_iUnion₂_right.mpr hCr_done)
      have hAct_sub_h1int : p1bStep2_towerActiveAboveRoot ((P1.dec₁ k₀).h₁ i₀) ⊆ ((P1.dec₁ k₀).h₁ i₀).interiorSupport :=
        (p1bStep2_towerActiveAboveRoot_sub_aboveRoot (((P1.dec₁ k₀).eq₁ ▸ (P1.T6₁ k₀).admissible).sub i₀)).trans
          (p1bStep2_towerAboveRoot_sub_interior (((P1.dec₁ k₀).eq₁ ▸ (P1.T6₁ k₀).admissible).sub i₀))
      have hBaseParts_disj_h1int : Disjoint ((⋃ m : OG.κ, r1LCol m) ∪ K_out_B ∪ K_doneB)
          ((P1.T6₁ k₀).Φ '' ((P1.dec₁ k₀).h₁ i₀).interiorSupport) := by
        have hh1int_sub_base : (P1.T6₁ k₀).Φ '' ((P1.dec₁ k₀).h₁ i₀).interiorSupport ⊆ (P1.T6₁ k₀).baseCarrier := by
          rintro _ ⟨z, hz, rfl⟩; rw [hBase_eq_decomp]; exact Or.inr (mem_iUnion.mpr ⟨i₀, z, hz.1, rfl⟩)
        refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
        · refine disjoint_iUnion_left.mpr fun m => ?_
          by_cases hm : m = k₀
          · subst m
            exact (s2p1_baseRest_disj_h1_int (P1.T6₁ k₀) (P1.dec₁ k₀) (P1.collar_L_shrunk₁ k₀) i₀).mono_left subset_union_left
          · exact (p1bStep3_t6_baseCarrier_pairwise_disjoint P1.T6₁ hm).mono
              (fun _ hx => by rw [hBase_eq_decomp]; exact Or.inl hx) hh1int_sub_base
        · refine disjoint_iUnion_left.mpr fun ⟨b, hnb⟩ => ?_
          by_cases hm : b.1 = k₀
          · rcases b with ⟨m, i₁⟩; dsimp only at hm; subst m
            have hne_i : i₁ ≠ i₀ := fun h => hnb (h ▸ hb₀_hit)
            exact (s2p1_baseRest_disj_h1_int (P1.T6₁ k₀) (P1.dec₁ k₀) (P1.collar_L_shrunk₁ k₀) i₀).mono_left
              ((subset_iUnion (fun x : {i₁' : (P1.dec₁ k₀).r₁.Outlet // i₁' ≠ i₀} =>
                (P1.T6₁ k₀).Φ '' ((P1.dec₁ k₀).h₁ x.1).support) ⟨i₁, hne_i⟩).trans subset_union_right)
          · exact (p1bStep3_t6_baseCarrier_pairwise_disjoint P1.T6₁ hm).mono
              (fun _ hx => by rw [hBase_eq_decomp]; exact Or.inr (mem_iUnion.mpr ⟨b.2, hx⟩)) hh1int_sub_base
        · refine disjoint_iUnion₂_left.mpr fun b hb => ?_
          by_cases hm : b.1 = k₀
          · rcases b with ⟨m, i₁⟩; dsimp only at hm; subst m
            have hne_i : i₁ ≠ i₀ := fun h => hb₀ (h ▸ hb)
            exact (s2p1_baseRest_disj_h1_int (P1.T6₁ k₀) (P1.dec₁ k₀) (P1.collar_L_shrunk₁ k₀) i₀).mono_left
              ((subset_iUnion (fun x : {i₁' : (P1.dec₁ k₀).r₁.Outlet // i₁' ≠ i₀} =>
                (P1.T6₁ k₀).Φ '' ((P1.dec₁ k₀).h₁ x.1).support) ⟨i₁, hne_i⟩).trans subset_union_right)
          · exact (p1bStep3_t6_baseCarrier_pairwise_disjoint P1.T6₁ hm).mono
              (fun _ hx => by rw [hBase_eq_decomp]; exact Or.inr (mem_iUnion.mpr ⟨b.2, hx⟩)) hh1int_sub_base
      have hKall_disj_act : Disjoint K_keep_all ((P1.T6₁ k₀).Φ '' p1bStep2_towerActiveAboveRoot ((P1.dec₁ k₀).h₁ i₀)) := by
        have hGuard_act : Disjoint (⋃ a : PosIdx, guard a) ((P1.T6₁ k₀).Φ '' p1bStep2_towerActiveAboveRoot ((P1.dec₁ k₀).h₁ i₀)) := by
          refine disjoint_iUnion_left.mpr fun a => ?_
          by_cases hm : a.1 = k₀
          · rcases a with ⟨m, s⟩; dsimp only at hm; subst m
            rw [disjoint_left]; rintro y hyG ⟨z, hzAct, rfl⟩
            have hz_base : (P1.T6₁ k₀).Φ z ∈ (P1.T6₁ k₀).baseCarrier := by
              rw [hBase_eq_decomp]; exact Or.inr (mem_iUnion.mpr ⟨i₀, z, (hAct_sub_h1int hzAct).1, rfl⟩)
            rcases hGuard_inter_ownBase ⟨k₀, s⟩ ⟨hyG, hz_base⟩ with ⟨w, hw, hEq⟩
            have hzw : z = w := (P1.T6₁ k₀).injective
              ((P1.T6₁ k₀).base_sub (Or.inl (s2p1_h1_sub_tower (P1.dec₁ k₀) i₀ (hAct_sub_h1int hzAct).1)))
              ((P1.T6₁ k₀).base_sub (Or.inl ((P1.T6₁ k₀).tower.outlet_subset s.1 hw))) hEq.symm
            exact disjoint_left.mp (p1bStep2_terminalBoundary_disj_activeAboveRoot (P1.T6₁ k₀).admissible s.1)
              (hzw ▸ hw) (s2p1_towerActive_h1_sub_tower (P1.dec₁ k₀) i₀ hzAct)
          · exact (P1.G7_pos_foreign_base a.1 a.2 k₀ hm).mono (p1bStep3_height2Grope_guardSet_subset_carrier _ _)
              (by rintro _ ⟨z, hz, rfl⟩; rw [hBase_eq_decomp]; exact Or.inr (mem_iUnion.mpr ⟨i₀, z, (hAct_sub_h1int hz).1, rfl⟩))
        have hKeq : K_keep_all = (⋃ a : PosIdx, guard a) ∪ ((⋃ m : OG.κ, r1LCol m) ∪ K_out_B ∪ K_doneB) := by
          ext x; simp only [K_keep_all, mem_union]; tauto
        rw [hKeq]
        exact Disjoint.union_left hGuard_act (hBaseParts_disj_h1int.mono_right (image_mono hAct_sub_h1int))
      have hKall_disj_reg : Disjoint K_keep_all
          ((P1.T6₁ k₀).Φ '' (((P1.dec₁ k₀).r₂ i₀).surface.parametrization '' ((P1.dec₁ k₀).r₂ i₀).surface.sites.regularInterior)) := by
        have hreg_sub : ((P1.dec₁ k₀).r₂ i₀).surface.parametrization '' ((P1.dec₁ k₀).r₂ i₀).surface.sites.regularInterior ⊆
            ((P1.dec₁ k₀).h₁ i₀).interiorSupport := s2p1_r2_reg_sub_h1_int (P1.dec₁ k₀) i₀
        have hGuard_reg : Disjoint (⋃ a : PosIdx, guard a)
            ((P1.T6₁ k₀).Φ '' (((P1.dec₁ k₀).r₂ i₀).surface.parametrization '' ((P1.dec₁ k₀).r₂ i₀).surface.sites.regularInterior)) := by
          refine disjoint_iUnion_left.mpr fun a => ?_
          by_cases hm : a.1 = k₀
          · rcases a with ⟨m, s⟩; dsimp only at hm; subst m
            rw [disjoint_left]; rintro y hyG ⟨_, ⟨q, hq, rfl⟩, rfl⟩
            have hq_r2 : ((P1.dec₁ k₀).r₂ i₀).surface.parametrization q ∈ ((P1.dec₁ k₀).r₂ i₀).surface.image :=
              ⟨q, hq.1.1, rfl⟩
            have hq_base : (P1.T6₁ k₀).Φ (((P1.dec₁ k₀).r₂ i₀).surface.parametrization q) ∈ (P1.T6₁ k₀).baseCarrier := by
              rw [hBase_eq_decomp]; exact Or.inr (mem_iUnion.mpr ⟨i₀, _, (hreg_sub ⟨q, hq, rfl⟩).1, rfl⟩)
            rcases hGuard_inter_ownBase ⟨k₀, s⟩ ⟨hyG, hq_base⟩ with ⟨w, hw, hEq⟩
            have hqw := (P1.T6₁ k₀).injective
              ((P1.T6₁ k₀).base_sub (Or.inl (s2p1_h1_sub_tower (P1.dec₁ k₀) i₀ (hreg_sub ⟨q, hq, rfl⟩).1)))
              ((P1.T6₁ k₀).base_sub (Or.inl ((P1.T6₁ k₀).tower.outlet_subset s.1 hw))) hEq.symm
            exact disjoint_left.mp (s2p1_term_disj_any_r2 (P1.dec₁ k₀) (P1.T6₁ k₀).admissible s.1 i₀) (hqw ▸ hw) hq_r2
          · exact (P1.G7_pos_foreign_base a.1 a.2 k₀ hm).mono (p1bStep3_height2Grope_guardSet_subset_carrier _ _)
              (by rintro _ ⟨z, hz, rfl⟩; rw [hBase_eq_decomp]; exact Or.inr (mem_iUnion.mpr ⟨i₀, z, (hreg_sub hz).1, rfl⟩))
        have hKeq : K_keep_all = (⋃ a : PosIdx, guard a) ∪ ((⋃ m : OG.κ, r1LCol m) ∪ K_out_B ∪ K_doneB) := by
          ext x; simp only [K_keep_all, mem_union]; tauto
        rw [hKeq]
        exact Disjoint.union_left hGuard_reg (hBaseParts_disj_h1int.mono_right (image_mono hreg_sub))
      have hS_disj_Kall_offBase : Disjoint (P1.S_clean k₀ i₀).closedCarrier (K_keep_all \ (P1.T6₁ k₀).baseCarrier) := by
        rw [disjoint_left]; rintro y hyS ⟨hyK, hyNB⟩
        rcases hyK with ((hG | hR) | hO) | hD
        · rcases mem_iUnion.mp hG with ⟨a, ha⟩
          exact disjoint_left.mp (P1.S_clean_disj_G7_pos k₀ i₀ a.1 a.2) hyS
            (p1bStep3_height2Grope_guardSet_subset_carrier _ _ ha)
        · rcases mem_iUnion.mp hR with ⟨m, hm⟩
          have hne : k₀ ≠ m := fun h => hyNB (by subst h; rw [hBase_eq_decomp]; exact Or.inl hm)
          exact disjoint_left.mp (P1.S_clean_foreign_base k₀ i₀ m hne) hyS (by rw [hBase_eq_decomp]; exact Or.inl hm)
        · rcases mem_iUnion.mp hO with ⟨⟨b, _⟩, hb⟩
          have hne : k₀ ≠ b.1 := fun h => hyNB (by rw [h, hBase_eq_decomp]; exact Or.inr (mem_iUnion.mpr ⟨b.2, hb⟩))
          exact disjoint_left.mp (P1.S_clean_foreign_base k₀ i₀ b.1 hne) hyS
            (by rw [hBase_eq_decomp]; exact Or.inr (mem_iUnion.mpr ⟨b.2, hb⟩))
        · rcases mem_iUnion₂.mp hD with ⟨b, _, hb⟩
          have hne : k₀ ≠ b.1 := fun h => hyNB (by rw [h, hBase_eq_decomp]; exact Or.inr (mem_iUnion.mpr ⟨b.2, hb⟩))
          exact disjoint_left.mp (P1.S_clean_foreign_base k₀ i₀ b.1 hne) hyS
            (by rw [hBase_eq_decomp]; exact Or.inr (mem_iUnion.mpr ⟨b.2, hb⟩))
      obtain ⟨b_n, C_n, d_n, R_n, hdn_gt, hdn_lt1, hRn_gt1, hRn_lt, hCn_Ω, hCn_match,
          hCn_Aout, hCn_b0, hCn_Kall⟩ :=
        p1bStep3_p181s3_s2p1_clear_one_stage1_branch (P1.T6₁ k₀) (P1.dec₁ k₀) i₀ (P1.S_clean k₀ i₀)
          hΩ11_o hΩ11_ctrl hΩ11_obs (hBranch_in_Ω11 ⟨k₀, i₀⟩ hb₀_hit) (hSclean_in_Ω11 ⟨k₀, i₀⟩ hb₀_hit)
          hd₁_pos hrin_gt hrin_lt1 hR₁_gt1 (lt_trans (div_pos hd₁_pos hrin_pos) hdr_gt) hdr_lt1 hRr_gt1
          (by have h := (lt_div_iff₀' hrin_pos).mp hRr_lt; linarith only [h])
          (by have h := (div_lt_iff₀' hrin_pos).mp hdr_gt; linarith only [h])
          hRaw_cd₁ hRaw_imm₁ hRaw_inj₁
          (hRaw_disj_branch ⟨k₀, i₀⟩) (hAout_disj_act ⟨k₀, i₀⟩) (hAout_disj_r2 ⟨k₀, i₀⟩) (hAout_disj_Sclean ⟨k₀, i₀⟩)
          C_r hCr_Ω hCr_match hCr_Aout hKall_cl hCr_disj_Kall hKall_disj_act hKall_disj_reg hS_disj_Kall_offBase
      refine ⟨b_n, C_n, d_n, R_n, hdr_gt.trans hdn_gt, hdn_lt1, hRn_gt1, hRn_lt.trans hRr_lt,
        hCn_Ω, hCn_match, hCn_Aout,
        hCn_Kall.mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left)),
        hCn_Kall.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left)),
        hCn_Kall.mono_right (subset_union_right.trans subset_union_left), fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hrest
      · exact hCn_b0
      · exact hCn_Kall.mono_right ((subset_biUnion_of_mem hrest).trans subset_union_right)
  obtain ⟨b_2, C_2, d_2, R_2, hd2_gt, hd2_lt1, hR2_gt1, hR2_lt, hC2_Ω, hC2_match,
      hC2_Aout, hC2_guard, hC2_R1, hC2_outB, hC2_hitB⟩ := hInd B_hit Subset.rfl
  refine ⟨b_2, C_2, d_2, R_2, hd2_gt, hd2_lt1, hR2_gt1, hR2_lt, hC2_Ω, hC2_match, hC2_Aout, hC2_guard, ?_⟩
  rw [disjoint_iUnion_right]; intro m
  rw [hBase_eq_decomp m]
  refine Disjoint.union_right (hC2_R1.mono_right (subset_iUnion r1LCol m)) (disjoint_iUnion_right.mpr fun i₁ => ?_)
  by_cases hb : (⟨m, i₁⟩ : BranchIdx) ∈ B_hit
  · exact hC2_hitB ⟨m, i₁⟩ hb
  · exact hC2_outB.mono_right (subset_iUnion (fun x : {x : BranchIdx // x ∉ B_hit} => branchSet x.1) ⟨⟨m, i₁⟩, hb⟩)

set_option maxHeartbeats 1600000 in
private lemma s2p1_finalize_gen_glue_balance
    (P1 : P1BStep3Prop181Step1Data D H5)
    (r_L : ∀ k (s : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}),
      GropeLeafCapIndex (P1.G7_pos k s).grope → ℝ)
    (k : OG.κ) (j : {j : (P1.dec₁ k).Stage5Idx // (P1.dec₁ k).isPlus5 j = false})
    (p : ((P1.dec₁ k).stage6 j.1).surface.sites.sites)
    {Ω_11_38 : Set M}
    (hΩ11_o : IsOpen Ω_11_38)
    (hΩ11_ctrl : HasControlDiameter r (p1bEpsInt ε) Ω_11_38)
    (hΩ11_obs : Disjoint Ω_11_38 OG.obstacleWExt)
    (hΩ11_mix : ∀ x ∈ Ω_11_38, P1BStep3MixedChain r ε 11 38 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt))
    {d₁ r_in R₁ : ℝ}
    (hd₁_pos : 0 < d₁) (hrin_gt : d₁ < r_in) (hrin_lt1 : r_in < 1) (hR₁_gt1 : 1 < R₁)
    (hRaw_cd₁ : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
      (fun u : Euc2 => (P1.T6₁ k).Φ ((((P1.dec₁ k).stage6 j.1).surface.outgoingBoundary (p, .second)).chart (complexToEuc2CLE_A8.symm u, 0)))
      {u : Euc2 | d₁ < ‖u‖ ∧ ‖u‖ < R₁})
    (hRaw_imm₁ : ∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < R₁ → IsManifoldImmersionAt 2 4
      (fun u : Euc2 => (P1.T6₁ k).Φ ((((P1.dec₁ k).stage6 j.1).surface.outgoingBoundary (p, .second)).chart (complexToEuc2CLE_A8.symm u, 0))) u)
    (hRaw_inj₁ : InjOn
      (fun u : Euc2 => (P1.T6₁ k).Φ ((((P1.dec₁ k).stage6 j.1).surface.outgoingBoundary (p, .second)).chart (complexToEuc2CLE_A8.symm u, 0)))
      {u : Euc2 | d₁ < ‖u‖ ∧ ‖u‖ < R₁})
    (hRaw_Ω11 : ∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < R₁ →
      (P1.T6₁ k).Φ ((((P1.dec₁ k).stage6 j.1).surface.outgoingBoundary (p, .second)).chart (complexToEuc2CLE_A8.symm u, 0)) ∈ Ω_11_38)
    (hRaw_offFor : ∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < R₁ → ∀ l, l ≠ k →
      (P1.T6₁ k).Φ ((((P1.dec₁ k).stage6 j.1).surface.outgoingBoundary (p, .second)).chart (complexToEuc2CLE_A8.symm u, 0)) ∉ (P1.T6₁ l).baseCarrier)
    (hRaw_offGuard : ∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < R₁ →
      (P1.T6₁ k).Φ ((((P1.dec₁ k).stage6 j.1).surface.outgoingBoundary (p, .second)).chart (complexToEuc2CLE_A8.symm u, 0)) ∉
        ⋃ a : Σ l : OG.κ, {t : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal t = true},
          p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2))
    (hRaw_offBase : ∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < 1 →
      (P1.T6₁ k).Φ ((((P1.dec₁ k).stage6 j.1).surface.outgoingBoundary (p, .second)).chart (complexToEuc2CLE_A8.symm u, 0)) ∉ (P1.T6₁ k).baseCarrier)
    (hRaw_disj_ownBranch : ∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < 1 →
      (P1.T6₁ k).Φ ((((P1.dec₁ k).stage6 j.1).surface.outgoingBoundary (p, .second)).chart (complexToEuc2CLE_A8.symm u, 0)) ∉
        (P1.T6₁ k).Φ '' ((P1.dec₁ k).h₁ j.1.1).support)
    (hAllBase_cl : IsClosed (⋃ m : OG.κ, (P1.T6₁ m).baseCarrier))
    (hAllGuard_cl : IsClosed (⋃ a : Σ l : OG.κ, {t : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal t = true},
      p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)))
    {b_2 : FramedDiskBoundary M OG.obstacleWExt} (C_2 : SmoothCap4D b_2) {d_2 R_2 : ℝ}
    (hd2_gt : d₁ / r_in < d_2) (hd2_lt1 : d_2 < 1) (hR2_gt1 : 1 < R_2) (hR2_lt : R_2 < R₁ / r_in)
    (hC2_Ω : range C_2.disc.core ⊆ Ω_11_38)
    (hC2_match : ∀ u : Euc2, d_2 < ‖u‖ → ‖u‖ < R_2 →
      C_2.disc.extMap (euc2ProdToEuc4 (u, 0)) =
        (P1.T6₁ k).Φ ((((P1.dec₁ k).stage6 j.1).surface.outgoingBoundary (p, .second)).chart (complexToEuc2CLE_A8.symm (r_in • u), 0)))
    (hC2_Aout : ∀ u : Euc2, ‖u‖ < 1 →
      discCoreMap4D C_2.disc u ∉
        (fun u : Euc2 => (P1.T6₁ k).Φ ((((P1.dec₁ k).stage6 j.1).surface.outgoingBoundary (p, .second)).chart (complexToEuc2CLE_A8.symm u, 0))) ''
          {w : Euc2 | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ 1})
    (hC2_guard : Disjoint (range C_2.disc.core)
      (⋃ a : Σ l : OG.κ, {t : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal t = true},
        p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)))
    (hC2_allBase : Disjoint (range C_2.disc.core) (⋃ m : OG.κ, (P1.T6₁ m).baseCarrier)) :
    ∃ (b : FramedDiskBoundary M OG.obstacleWExt) (C : SmoothCap4D b) (d R : ℝ),
      0 < d ∧ d < 1 ∧ 1 < R ∧
      P1BStep2GenericCap P.orient C ∧
      discSelfInterSignSum P.orient C.disc = 0 ∧
      (∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
        C.disc.extMap (euc2ProdToEuc4 (u, 0)) =
          (P1.T6₁ k).Φ (((P1.dec₁ k).stage6 j.1).surface.chart
            (((P1.dec₁ k).stage6 j.1).surface.sites.outletChart p.1 .second 1
              (complexToEuc2CLE_A8.symm u, 0)))) ∧
      (∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C.disc.extMap)
            (euc2ProdToEuc4 (u, 0)))) ∧
      (∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D C.disc u ∉ (P1.T6₁ k).baseCarrier) ∧
      (∀ l, l ≠ k → Disjoint (range C.disc.core) (P1.T6₁ l).baseCarrier) ∧
      Disjoint (range C.disc.core) OG.obstacleWExt ∧
      (∀ l s, Disjoint (range C.disc.core)
        (p1bStep3_height2Grope_guardSet (P1.G7_pos l s) (r_L l s))) ∧
      (∀ x ∈ range C.disc.core,
        P1BStep3MixedChain r ε 11 38 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
  classical
  have hrin_pos : 0 < r_in := hd₁_pos.trans hrin_gt
  let PosIdx := Σ l : OG.κ, {t : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal t = true}
  let guard (a : PosIdx) : Set M := p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)
  let raw : Euc2 → M := fun u =>
    (P1.T6₁ k).Φ ((((P1.dec₁ k).stage6 j.1).surface.outgoingBoundary (p, .second)).chart (complexToEuc2CLE_A8.symm u, 0))
  let A_out : Set M := raw '' {w : Euc2 | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ 1}
  let r_far : ℝ := min ((r_in + 1) / 2) (r_in * (1 + R_2) / 2)
  have hrfar_gt : r_in < r_far := lt_min (by linarith only [hrin_lt1]) (by nlinarith only [hrin_pos, hR2_gt1])
  have hrfar_lt1 : r_far < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hrin_lt1])
  let R_out : ℝ := r_far / r_in
  have hRout_gt1 : 1 < R_out := (one_lt_div hrin_pos).mpr hrfar_gt
  have hRout_lt : R_out < R_2 := (div_lt_iff₀ hrin_pos).mpr (lt_of_le_of_lt (min_le_right _ _) (by nlinarith only [hrin_pos, hR2_gt1]))
  let A_out_far : Set M := raw '' {w : Euc2 | r_far ≤ ‖w‖ ∧ ‖w‖ ≤ 1}
  have hAfar_cpt : IsCompact A_out_far :=
    ((isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hw => mem_closedBall_zero_iff.mpr hw.2)).image_of_continuousOn
      (hRaw_cd₁.continuousOn.mono fun _ hw => ⟨(hrin_gt.trans hrfar_gt).trans_le hw.1, hw.2.trans_lt hR₁_gt1⟩)
  have hC2_disj_Afar : Disjoint (range C_2.disc.core) A_out_far := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨w, ⟨hw1, hw2⟩, hwEq⟩
    by_cases hu_lt : ‖u.1‖ < 1
    · rw [← discCoreMap4D_eq_core] at hwEq
      exact hC2_Aout u.1 hu_lt ⟨w, ⟨hrfar_gt.le.trans hw1, hw2⟩, hwEq⟩
    · have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu_lt)
      have hCu : C_2.disc.core u = raw (r_in • u.1) := by
        rw [← discCoreMap4D_eq_core]; exact hC2_match u.1 (by rw [hu1]; exact hd2_lt1) (by rw [hu1]; exact hR2_gt1)
      have hru_n : ‖r_in • u.1‖ = r_in := by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le, hu1, mul_one]
      have hEq_pt := hRaw_inj₁
        ⟨by rw [hru_n]; exact hrin_gt, by rw [hru_n]; exact hrin_lt1.trans hR₁_gt1⟩
        ⟨(hrin_gt.trans hrfar_gt).trans_le hw1, hw2.trans_lt hR₁_gt1⟩ (hCu.symm.trans hwEq.symm)
      have hneq := congrArg norm hEq_pt; rw [hru_n] at hneq; linarith only [hneq, hrfar_gt, hw1]
  let K_final : Set M := (⋃ a : PosIdx, guard a) ∪ (⋃ m : OG.κ, (P1.T6₁ m).baseCarrier) ∪ A_out_far
  have hKfin_cl : IsClosed K_final := (hAllGuard_cl.union hAllBase_cl).union hAfar_cpt.isClosed
  have hC2_disj_Kfin : Disjoint (range C_2.disc.core) K_final :=
    Disjoint.union_right (Disjoint.union_right hC2_guard hC2_allBase) hC2_disj_Afar
  have hd2_mul : d₁ < r_in * d_2 := (div_lt_iff₀' hrin_pos).mp hd2_gt
  have hR2_mul : r_in * R_2 < R₁ := (lt_div_iff₀' hrin_pos).mp hR2_lt
  have hRawIn_imm2 : ∀ u : Euc2, d_2 < ‖u‖ → ‖u‖ < R_2 → IsManifoldImmersionAt 2 4 (fun v => raw (r_in • v)) u := by
    intro u hu1 hu2
    have hru1 : d₁ < ‖r_in • u‖ := by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith only [hd2_mul, hrin_pos, hu1]
    have hru2 : ‖r_in • u‖ < R₁ := by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith only [hR2_mul, hrin_pos, hu2]
    have hL : HasFDerivAt (fun w : Euc2 => r_in • w) (r_in • ContinuousLinearMap.id ℝ Euc2) u :=
      (r_in • ContinuousLinearMap.id ℝ Euc2).hasFDerivAt
    have hraw_d : DifferentiableAt ℝ (chartAt Euc4 (raw (r_in • u)) ∘ raw) (r_in • u) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
          (mem_chart_source Euc4 _))).comp _
          (hRaw_cd₁.contMDiffAt (((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hru1, hru2⟩)))).differentiableAt (by simp)
    unfold IsManifoldImmersionAt
    change Injective (fderiv ℝ ((chartAt Euc4 (raw (r_in • u)) ∘ raw) ∘ fun w : Euc2 => r_in • w) u)
    rw [(hraw_d.hasFDerivAt.comp u hL).fderiv]
    exact (hRaw_imm₁ (r_in • u) hru1 hru2).comp fun a b hab =>
      smul_right_injective Euc2 hrin_pos.ne' hab
  have hRawIn_inj2 : InjOn (fun v => raw (r_in • v)) {u : Euc2 | d_2 < ‖u‖ ∧ ‖u‖ < R_2} := fun u hu v hv hEq => by
    have h1 := hRaw_inj₁
      ⟨by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith only [hd2_mul, hrin_pos, hu.1],
       by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith only [hR2_mul, hrin_pos, hu.2]⟩
      ⟨by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith only [hd2_mul, hrin_pos, hv.1],
       by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith only [hR2_mul, hrin_pos, hv.2]⟩ hEq
    exact smul_right_injective Euc2 hrin_pos.ne' h1
  have hAnear2_eq : (fun v => raw (r_in • v)) '' {w : Euc2 | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ R_out} =
      raw '' {w : Euc2 | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ r_far} := by
    ext y; constructor
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      refine ⟨r_in • w, ⟨by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith only [hrin_pos, hw1],
        by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; exact (le_div_iff₀' hrin_pos).mp hw2⟩, rfl⟩
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      refine ⟨r_in⁻¹ • w, ⟨by rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]; exact (le_inv_mul_iff₀ hrin_pos).mpr (by linarith only [hw1]),
        by rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le, ← div_eq_inv_mul]; exact (div_le_div_iff_of_pos_right hrin_pos).mpr hw2⟩,
        by simp [smul_smul, mul_inv_cancel₀ hrin_pos.ne']⟩
  obtain ⟨b_gen, C_gen, d_gen, R_gen, hdgen_gt, hdgen_lt1, hRgen_gt1, _, hCgen_Ω, hCgen_Kfin,
      hCgen_match, _, hCgen_Anear, hGen_fin, _⟩ :=
    p1bStep2_cap_genPos_with_tower P.orient P.continuous_r OG.isClosed_obstacleWExt
      (P1.T6₁ k).openW (P1.T6₁ k).smooth (P1.T6₁ k).injective (P1.T6₁ k).regular
      ((P1.dec₁ k).h₁ j.1.1) ((s2p1_h1_sub_tower (P1.dec₁ k) j.1.1).trans (subset_union_left.trans (P1.T6₁ k).base_sub))
      C_2 (lt_trans (div_pos hd₁_pos hrin_pos) hd2_gt) hd2_lt1 hR2_gt1 hRout_gt1.le hRout_lt
      hC2_match hRawIn_imm2 hRawIn_inj2
      (fun u hu1 hu2 => hRaw_disj_ownBranch (r_in • u)
        (by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith only [hd2_mul, hrin_pos, hu1])
        (by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith only [hrin_pos, hrin_lt1, hu2]))
      (fun u hu hm => by
        rw [hAnear2_eq] at hm; rcases hm with ⟨w, ⟨hw1, hw2⟩, hwEq⟩
        exact hC2_Aout u hu ⟨w, ⟨hw1, hw2.trans hrfar_lt1.le⟩, hwEq⟩)
      hKfin_cl hC2_disj_Kfin (hΩ11_o.sdiff hKfin_cl) (hΩ11_ctrl.mono sdiff_subset)
      (fun y hy => ⟨hC2_Ω hy, fun hk => disjoint_left.mp hC2_disj_Kfin hy hk⟩)
      (disjoint_union_right.mpr ⟨hΩ11_obs.mono_left sdiff_subset, disjoint_sdiff_self_left⟩)
  have hCgen_Aout : ∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D C_gen.disc u ∉ A_out := by
    intro u hu ⟨w, ⟨hw1, hw2⟩, hwEq⟩
    have hm_fr : C_gen.disc.framing (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩) = raw w := by
      rw [← C_gen.disc.extMap_eq]; exact hwEq.symm
    by_cases hwf : r_far ≤ ‖w‖
    · exact disjoint_left.mp hCgen_Kfin ⟨_, hm_fr⟩ (Or.inr ⟨w, ⟨hwf, hw2⟩, rfl⟩)
    · push Not at hwf
      have hm_near : raw w ∈ (fun v => raw (r_in • v)) '' {w : Euc2 | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ R_out} := by
        rw [hAnear2_eq]; exact ⟨w, ⟨hw1, hwf.le⟩, rfl⟩
      have hm_b : raw w ∈ range b_gen.map := hCgen_Anear ⟨⟨_, hm_fr⟩, hm_near⟩
      exact disjoint_left.mp C_gen.open_disj_bdy
        ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
          mem_ball_zero_iff.mpr hu, hm_fr⟩ hm_b
  obtain ⟨b_gl, C_gl, R_gl, hRgl_gt1, _, hCgl_Ω, hCgl_in, hCgl_out, hCgl_bij, hCgl_gen⟩ :=
    p1bStep3_p181s3_s2p1_glue_inner_to_full P.orient P.continuous_r OG.isClosed_obstacleWExt
      hΩ11_o hΩ11_ctrl hΩ11_obs hd₁_pos hrin_gt hrin_lt1 hR₁_gt1
      (lt_trans (lt_trans (div_pos hd₁_pos hrin_pos) hd2_gt) hdgen_gt) hdgen_lt1 hRgen_gt1
      hRaw_cd₁ hRaw_imm₁ hRaw_inj₁
      (fun u hu1 hu2 => hRaw_Ω11 u (hrin_gt.trans_le hu1) (hu2.trans_lt hR₁_gt1))
      C_gen ((p1bStep2_core_sub_framing C_gen).trans (hCgen_Ω.trans sdiff_subset))
      hCgen_match hCgen_Aout hGen_fin
  let Z_avoid : Set M := OG.obstacleWExt ∪ (⋃ m : OG.κ, (P1.T6₁ m).baseCarrier) ∪ (⋃ a : PosIdx, guard a)
  have hZav_cl : IsClosed Z_avoid := (OG.isClosed_obstacleWExt.union hAllBase_cl).union hAllGuard_cl
  have hCgl_offZ : ∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D C_gl.disc u ∉ Z_avoid := by
    intro u hu
    by_cases hle : ‖u‖ ≤ r_in
    · change C_gl.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ Z_avoid
      rw [hCgl_in u hle]
      have hru : r_in⁻¹ • u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hrin_pos.le]; exact (inv_mul_le_iff₀ hrin_pos).mpr (by linarith only [hle]))
      rw [discCoreMap4D_eq_core C_gen.disc ⟨r_in⁻¹ • u, hru⟩]
      rintro ((hO | hB) | hG)
      · exact disjoint_left.mp hΩ11_obs (hCgen_Ω (p1bStep2_core_sub_framing C_gen ⟨_, rfl⟩)).1 hO
      · exact disjoint_left.mp hCgen_Kfin (p1bStep2_core_sub_framing C_gen ⟨_, rfl⟩) (Or.inl (Or.inr hB))
      · exact disjoint_left.mp hCgen_Kfin (p1bStep2_core_sub_framing C_gen ⟨_, rfl⟩) (Or.inl (Or.inl hG))
    · push Not at hle
      change C_gl.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ Z_avoid
      rw [hCgl_out u hle.le (hu.le.trans hRgl_gt1.le)]
      rintro ((hO | hB) | hG)
      · exact disjoint_left.mp hΩ11_obs (hRaw_Ω11 u (hrin_gt.trans hle) (hu.trans hR₁_gt1)) hO
      · rcases mem_iUnion.mp hB with ⟨m, hm⟩
        by_cases hmk : m = k
        · subst hmk; exact hRaw_offBase u (hrin_gt.trans hle) hu hm
        · exact hRaw_offFor u (hrin_gt.trans hle) (hu.trans hR₁_gt1) m hmk hm
      · exact hRaw_offGuard u (hrin_gt.trans hle) (hu.trans hR₁_gt1) hG
  obtain ⟨b_bal, C_bal, hCbal_Ω, hCbal_gen, hCbal_bal, hCbal_offZ, hCbal_core_out, hCbal_match, hCbal_reg⟩ :=
    p1bStep3_p181s3_s2p1_balance_preserving_collar P.orient OG.isClosed_obstacleWExt C_gl hCgl_gen
      hΩ11_o hΩ11_obs ((p1bStep2_core_sub_framing C_gl).trans hCgl_Ω) hZav_cl hCgl_offZ
      hrin_pos hrin_lt1 hRgl_gt1
      (fun u hu1 hu2 => hCgl_out u hu1.le hu2.le) hCgl_bij
  have hrot1 : ((P1.dec₁ k).stage6 j.1).surface.outletRotation (p, .second) = 1 :=
    ((P1.dec₁ k).stage6 j.1).freeFactorUntwisted (p, .second) (Or.inr rfl)
  refine ⟨b_bal, C_bal, r_in, R_gl, hrin_pos, hrin_lt1, hRgl_gt1, hCbal_gen, hCbal_bal,
    fun u hu1 hu2 => by
      have hm := hCbal_match u hu1 hu2
      rwa [((P1.dec₁ k).stage6 j.1).surface.outgoingBoundary_eq, hrot1] at hm,
    hCbal_reg, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu hB; exact hCbal_offZ u hu (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, hB⟩)))
  · intro l hlk; rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hB
    by_cases hu : ‖u.1‖ < 1
    · rw [← discCoreMap4D_eq_core] at hB
      exact hCbal_offZ u.1 hu (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hB⟩)))
    · have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      rw [hCbal_core_out u (by rw [hu1]; exact hrin_lt1.le), ← discCoreMap4D_eq_core] at hB
      change C_gl.disc.extMap (euc2ProdToEuc4 (u.1, 0)) ∈ _ at hB
      rw [hCgl_out u.1 (by rw [hu1]; exact hrin_lt1.le) (by rw [hu1]; exact hRgl_gt1.le)] at hB
      exact hRaw_offFor u.1 (by rw [hu1]; exact hrin_gt.trans hrin_lt1) (by rw [hu1]; exact hR₁_gt1) l hlk hB
  · exact hΩ11_obs.mono_left ((p1bStep2_core_sub_framing C_bal).trans hCbal_Ω)
  · intro l s; rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hG
    by_cases hu : ‖u.1‖ < 1
    · rw [← discCoreMap4D_eq_core] at hG
      exact hCbal_offZ u.1 hu (Or.inr (mem_iUnion.mpr ⟨⟨l, s⟩, hG⟩))
    · have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      rw [hCbal_core_out u (by rw [hu1]; exact hrin_lt1.le), ← discCoreMap4D_eq_core] at hG
      change C_gl.disc.extMap (euc2ProdToEuc4 (u.1, 0)) ∈ _ at hG
      rw [hCgl_out u.1 (by rw [hu1]; exact hrin_lt1.le) (by rw [hu1]; exact hRgl_gt1.le)] at hG
      exact hRaw_offGuard u.1 (by rw [hu1]; exact hrin_gt.trans hrin_lt1) (by rw [hu1]; exact hR₁_gt1)
        (mem_iUnion.mpr ⟨⟨l, s⟩, hG⟩)
  · intro x hx; exact hΩ11_mix x (hCbal_Ω (p1bStep2_core_sub_framing C_bal hx))

set_option maxHeartbeats 1600000 in
/-- **Top-Down Assembly of Step 2 Phase A (`p1bStep3_p181s3_s2p1_of_clearOneGuardSet`, `k = 1`)**:
Reduces **`P1BStep3P181S3_Step2_P1_EmbeddedCollarGuardClearCap`** unconditionally to the single
named piece **`P1BStep3P181S3_S2P1_ClearOneGuardSet`**! -/
theorem p1bStep3_p181s3_s2p1_of_clearOneGuardSet
    (hClearGuard : P1BStep3P181S3_S2P1_ClearOneGuardSet) :
    P1BStep3P181S3_Step2_P1_EmbeddedCollarGuardClearCap := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 P1 r_L δ_L
    hrL_lo hrL_lt1 hδL_pos hδL_small hCol_bij hCol_inj hCol_disj_in k j p
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {q : StandardHandle | (1 / 4 : ℝ) ≤ ‖(q.1 : Euc2)‖}).isCompact)
  let anchor (m : OG.κ) : M := (P1.T6₁ m).collar.collarMap p1bStep3_t6_anchorCollarPt
  let PosIdx := Σ l : OG.κ, {t : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal t = true}
  let BranchIdx := Σ l : OG.κ, (P1.dec₁ l).r₁.Outlet
  let branchOf (a : PosIdx) : BranchIdx := ⟨a.1, ((P1.dec₁ a.1).terminalToSigma a.2.1).1.1⟩
  let guard (a : PosIdx) : Set M := p1bStep3_height2Grope_guardSet (P1.G7_pos a.1 a.2) (r_L a.1 a.2)
  let r1LCol (m : OG.κ) : Set M :=
    (P1.T6₁ m).Φ '' ((P1.dec₁ m).r₁.support ∪ (P1.T6₁ m).L) ∪ range (P1.T6₁ m).collar.collarMap
  let branchSet (b : BranchIdx) : Set M := (P1.T6₁ b.1).Φ '' ((P1.dec₁ b.1).h₁ b.2).support
  have hBase_eq_decomp (m : OG.κ) :
      (P1.T6₁ m).baseCarrier = r1LCol m ∪ ⋃ i₁ : (P1.dec₁ m).r₁.Outlet, branchSet ⟨m, i₁⟩ := by
    ext x; simp only [P1BDirectRerootedSixLevel.baseCarrier, r1LCol, branchSet, mem_union, mem_iUnion]
    constructor
    · rintro (⟨z, hz, rfl⟩ | hcol)
      · rcases hz with hzT | hzL
        · rw [(P1.dec₁ m).eq₁, Tower.support] at hzT
          rcases hzT with hzr1 | hzh1
          · exact Or.inl (Or.inl ⟨z, Or.inl hzr1, rfl⟩)
          · rcases mem_iUnion.mp hzh1 with ⟨i₁, hi₁⟩
            exact Or.inr ⟨i₁, z, hi₁, rfl⟩
        · exact Or.inl (Or.inl ⟨z, Or.inr hzL, rfl⟩)
      · exact Or.inl (Or.inr hcol)
    · rintro ((⟨z, hzr1 | hzL, rfl⟩ | hcol) | ⟨i₁, z, hzh1, rfl⟩)
      · exact Or.inl ⟨z, Or.inl (s2p1_r1_sub_tower (P1.dec₁ m) hzr1), rfl⟩
      · exact Or.inl ⟨z, Or.inr hzL, rfl⟩
      · exact Or.inr hcol
      · exact Or.inl ⟨z, Or.inl (s2p1_h1_sub_tower (P1.dec₁ m) i₁ hzh1), rfl⟩
  -- Global local finiteness & closedness:
  have hBase_lf : LocallyFinite fun m : OG.κ => (P1.T6₁ m).baseCarrier :=
    p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega)
      (fun m => (P1.T6₁ m).baseCarrier) (fun m x hx => p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ m) hx)
  have hBranch_lf : LocallyFinite branchSet :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega)
      (fun m i₁ => branchSet ⟨m, i₁⟩) fun m i₁ x hx =>
        p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ m)
          (by rw [hBase_eq_decomp m]; exact Or.inr (mem_iUnion.mpr ⟨i₁, hx⟩))
  have hR1LCol_lf : LocallyFinite r1LCol :=
    hBase_lf.subset fun m x hx => by rw [hBase_eq_decomp m]; exact Or.inl hx
  have hG7_lf : LocallyFinite fun a : PosIdx => (P1.G7_pos a.1 a.2).grope.carrier :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 3) (m_del := 10) (by omega) (by omega)
      (fun m s => (P1.G7_pos m s).grope.carrier) (fun m s x hx => P1.G7_pos_mixed m s x hx)
  have hGuard_lf : LocallyFinite guard :=
    hG7_lf.subset fun a => p1bStep3_height2Grope_guardSet_subset_carrier _ _
  have hSclean_lf : LocallyFinite fun b : BranchIdx => (P1.S_clean b.1 b.2).closedCarrier :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 7) (m_del := 24) (by omega) (by omega)
      (fun m i₁ => (P1.S_clean m i₁).closedCarrier) (fun m i₁ x hx => P1.S_clean_mixed m i₁ x hx)
  have hBase_cpt (m : OG.κ) : IsCompact (P1.T6₁ m).baseCarrier :=
    (((P1.T6₁ m).tower.compact_support.union (P1.T6₁ m).compactL).image_of_continuousOn
      ((P1.T6₁ m).smooth.continuousOn.mono (P1.T6₁ m).base_sub)).union
      (isCompact_range (P1.T6₁ m).collar.isEmbedding.continuous)
  have hR1LCol_cpt (m : OG.κ) : IsCompact (r1LCol m) :=
    ((((P1.dec₁ m).r₁.compact_support.union (P1.T6₁ m).compactL).image_of_continuousOn
      ((P1.T6₁ m).smooth.continuousOn.mono (union_subset
        ((s2p1_r1_sub_tower (P1.dec₁ m)).trans (subset_union_left.trans (P1.T6₁ m).base_sub))
        (subset_union_right.trans (P1.T6₁ m).base_sub)))).union
      (isCompact_range (P1.T6₁ m).collar.isEmbedding.continuous))
  have hBranch_cpt (b : BranchIdx) : IsCompact (branchSet b) :=
    ((P1.dec₁ b.1).h₁ b.2).compact_support.image_of_continuousOn
      ((P1.T6₁ b.1).smooth.continuousOn.mono
        ((s2p1_h1_sub_tower (P1.dec₁ b.1) b.2).trans (subset_union_left.trans (P1.T6₁ b.1).base_sub)))
  have hGuard_cpt (a : PosIdx) : IsCompact (guard a) :=
    p1bStep3_height2Grope_guardSet_isCompact _ _
  have hForBase_cl : IsClosed (⋃ l : {l : OG.κ // l ≠ k}, (P1.T6₁ l.1).baseCarrier) :=
    (hBase_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun l => (hBase_cpt l.1).isClosed
  have hAllBase_cl : IsClosed (⋃ m : OG.κ, (P1.T6₁ m).baseCarrier) :=
    hBase_lf.isClosed_iUnion fun m => (hBase_cpt m).isClosed
  have hAllR1_cl : IsClosed (⋃ m : OG.κ, r1LCol m) :=
    hR1LCol_lf.isClosed_iUnion fun m => (hR1LCol_cpt m).isClosed
  have hAllGuard_cl : IsClosed (⋃ a : PosIdx, guard a) :=
    hGuard_lf.isClosed_iUnion fun a => (hGuard_cpt a).isClosed
  have hAllSclean_cl : IsClosed (⋃ b : BranchIdx, (P1.S_clean b.1 b.2).closedCarrier) :=
    hSclean_lf.isClosed_iUnion fun b => (P1.S_clean b.1 b.2).isCompact_closedCarrier.isClosed
  -- Guard-set intersection characterization on own `T6₁`:
  have hGuard_inter_ownBase (a : PosIdx) :
      guard a ∩ (P1.T6₁ a.1).baseCarrier ⊆ (P1.T6₁ a.1).Φ '' ((P1.T6₁ a.1).tower.terminalBoundary a.2.1).support := by
    intro y ⟨hyG, hyB⟩
    have hyC : y ∈ (P1.G7_pos a.1 a.2).grope.carrier := p1bStep3_height2Grope_guardSet_subset_carrier _ _ hyG
    have hyb : y ∈ range (P1.G7_pos a.1 a.2).b.map := by
      by_contra hnb
      exact disjoint_left.mp (P1.G7_pos_open_own a.1 a.2) ⟨hyC, hnb⟩ hyB
    have hEq := p1bStep3_height2Grope_guardSet_inter_bdy_eq (P1.G7_pos a.1 a.2) (r_L a.1 a.2)
    exact hEq ▸ ⟨hyG, hyb⟩
  have hGuard_pw : Pairwise fun a₁ a₂ : PosIdx => Disjoint (guard a₁) (guard a₂) := by
    intro a₁ a₂ hne
    refine Disjoint.mono (p1bStep3_height2Grope_guardSet_subset_carrier _ _)
      (p1bStep3_height2Grope_guardSet_subset_carrier _ _) ?_
    by_cases h1 : a₁.1 = a₂.1
    · rcases a₁ with ⟨l, s₁⟩; rcases a₂ with ⟨_, s₂⟩; dsimp only at h1; subst h1
      exact P1.G7_pos_pw_same l fun h => hne (by subst h; rfl)
    · exact P1.G7_pos_pw_cross a₁.1 a₂.1 h1 a₁.2 a₂.2
  have hGuard_disj_r1LCol (a : PosIdx) (m : OG.κ) : Disjoint (guard a) (r1LCol m) := by
    by_cases h1 : a.1 = m
    · subst h1
      rw [disjoint_left]; intro y hyG hyR
      have hyT := hGuard_inter_ownBase a ⟨hyG, by rw [hBase_eq_decomp]; exact Or.inl hyR⟩
      exact disjoint_left.mp (s2p1_baseRest_disj_h1_int (P1.T6₁ a.1) (P1.dec₁ a.1)
        (P1.collar_L_shrunk₁ a.1) (branchOf a).2) (Or.inl hyR)
        (image_mono (s2p1_term_sub_h1_int (P1.dec₁ a.1) (P1.T6₁ a.1).admissible a.2.1) hyT)
    · exact (P1.G7_pos_foreign_base a.1 a.2 m h1).mono
        (p1bStep3_height2Grope_guardSet_subset_carrier _ _)
        (fun _ hx => by rw [hBase_eq_decomp]; exact Or.inl hx)
  have hGuard_disj_otherBranch (a : PosIdx) (b : BranchIdx) (hne : b ≠ branchOf a) :
      Disjoint (guard a) (branchSet b) := by
    by_cases h1 : a.1 = b.1
    · rcases b with ⟨m, i₁⟩; dsimp only at h1; subst h1
      have hi1_ne : i₁ ≠ (branchOf a).2 := fun h => hne (by subst h; rfl)
      rw [disjoint_left]; intro y hyG hyB
      have hyT := hGuard_inter_ownBase a ⟨hyG, by rw [hBase_eq_decomp]; exact Or.inr (mem_iUnion.mpr ⟨i₁, hyB⟩)⟩
      exact disjoint_left.mp (s2p1_baseRest_disj_h1_int (P1.T6₁ a.1) (P1.dec₁ a.1)
        (P1.collar_L_shrunk₁ a.1) (branchOf a).2)
        (Or.inr (mem_iUnion.mpr ⟨⟨i₁, hi1_ne⟩, hyB⟩))
        (image_mono (s2p1_term_sub_h1_int (P1.dec₁ a.1) (P1.T6₁ a.1).admissible a.2.1) hyT)
    · exact (P1.G7_pos_foreign_base a.1 a.2 b.1 h1).mono
        (p1bStep3_height2Grope_guardSet_subset_carrier _ _)
        (fun _ hx => by rw [hBase_eq_decomp]; exact Or.inr (mem_iUnion.mpr ⟨b.2, hx⟩))
  -- Step 0: Identify target `(-)`-side terminal `t_own` and outlet circle `g_own`.
  let o_own : ((P1.dec₁ k).stage6 j.1).Outlet := ⟨(p, .second), Or.inr rfl⟩
  let t_own : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = false} :=
    ⟨(P1.dec₁ k).terminalToSigma.symm ⟨j.1, o_own⟩, by
      unfold SixLevelTowerDecomp.isPlusTerminal; rw [Equiv.apply_symm_apply]; exact j.2⟩
  let g_own : FramedCircle := ((P1.dec₁ k).stage6 j.1).surface.outgoingBoundary (p, .second)
  have ha₁_k : (Tower.attach (P1.dec₁ k).r₁ (P1.dec₁ k).h₁).Admissible := (P1.dec₁ k).eq₁ ▸ (P1.T6₁ k).admissible
  have ha₆_j : (Tower.attach ((P1.dec₁ k).stage6 j.1)
      ((P1.dec₁ k).h₆ j.1.1 j.1.2.1 j.1.2.2.1 j.1.2.2.2.1 j.1.2.2.2.2)).Admissible := by
    have ha₂ := (P1.dec₁ k).eq₂ j.1.1 ▸ ha₁_k.sub j.1.1
    have ha₃ := (P1.dec₁ k).eq₃ _ _ ▸ ha₂.sub j.1.2.1
    have ha₄ := (P1.dec₁ k).eq₄ _ _ _ ▸ ha₃.sub j.1.2.2.1
    have ha₅ := (P1.dec₁ k).eq₅ _ _ _ _ ▸ ha₄.sub j.1.2.2.2.1
    exact (P1.dec₁ k).eq₆ _ _ _ _ _ ▸ ha₅.sub j.1.2.2.2.2
  have hg_germ : SameBoundaryGerm g_own.chart ((P1.T6₁ k).tower.terminalBoundary t_own.1).chart := by
    change SameBoundaryGerm (((P1.dec₁ k).stage6 j.1).outletCircle o_own).chart _
    rw [(P1.dec₁ k).terminalBoundary_symm j.1 o_own]
    exact (ha₆_j.entry o_own).symm
  let raw : Euc2 → M := fun u => (P1.T6₁ k).Φ (g_own.chart (complexToEuc2CLE_A8.symm u, 0))
  have hFcont_bdy_g : ∀ z : BoundaryS1,
      P1.F_cont k t_own (boundaryS1ToD2 z) = raw z.1 := fun z => by
    rw [P1.F_cont_bdy k t_own z]
    have hz_att : (complexToEuc2CLE_A8.symm z.1, (0 : ℂ)) ∈ attachingCircle :=
      attachingCircle_iff.mpr ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact mem_sphere_zero_iff_norm.mp z.2, rfl⟩
    exact congrArg (P1.T6₁ k).Φ (hg_germ.self_of_nhdsSet hz_att).symm
  -- Step 1: Initial two-sided smooth generic cap `(b₀, C₀, d₀, R₀)` from `P1.F_cont` inside `(1, 4)`!
  let W_open₀ : Set M :=
    {x : M | P1BStep3MixedChain r ε 1 4 x (anchor k)} \
      (OG.obstacleWExt ∪ r1LCol k ∪ ⋃ l : {l : OG.κ // l ≠ k}, (P1.T6₁ l.1).baseCarrier)
  have hWopen₀_o : IsOpen W_open₀ :=
    (p1bStep3_mixedChain_isOpen_left P.continuous_r (Or.inl le_rfl) (anchor k)).sdiff
      ((OG.isClosed_obstacleWExt.union (hR1LCol_cpt k).isClosed).union hForBase_cl)
  have hWopen₀_obs : W_open₀ ⊆ OG.obstacleWExtᶜ := fun _ hx hO => hx.2 (Or.inl (Or.inl hO))
  have hFcont_sub_W₀ : range (P1.F_cont k t_own) ⊆ W_open₀ := by
    rintro _ ⟨u, rfl⟩
    refine ⟨P1.F_cont_mixed k t_own _ ⟨u, rfl⟩, ?_⟩
    rintro ((hO | hr1) | hfor)
    · exact disjoint_left.mp (P1.F_cont_obs k t_own) ⟨u, rfl⟩ hO
    · exact disjoint_left.mp (P1.F_cont_disj_r1 k t_own) ⟨u, rfl⟩ hr1
    · rcases mem_iUnion.mp hfor with ⟨⟨l, hne⟩, hl⟩
      exact disjoint_left.mp (P1.F_cont_foreign_base k t_own l hne.symm) ⟨u, rfl⟩ hl
  let W_loc : Set complexTwoSpace := (P1.T6₁ k).W ∩ (P1.T6₁ k).Φ ⁻¹' W_open₀
  have hWloc_o : IsOpen W_loc := (P1.T6₁ k).smooth.continuousOn.isOpen_inter_preimage (P1.T6₁ k).openW hWopen₀_o
  have hg_sub_Wloc : g_own.support ⊆ W_loc := by
    intro z hz
    have hz_term : z ∈ ((P1.T6₁ k).tower.terminalBoundary t_own.1).support :=
      hg_germ.framedCircle_image_eq ▸ hz
    refine ⟨(P1.T6₁ k).base_sub (Or.inl ((P1.T6₁ k).tower.outlet_subset t_own.1 hz_term)), ?_⟩
    rcases hz with ⟨⟨w, v⟩, hwv, rfl⟩
    obtain ⟨hw1, rfl⟩ := attachingCircle_iff.mp hwv
    let z1 : BoundaryS1 := ⟨complexToEuc2CLE_A8 w, mem_sphere_zero_iff_norm.mpr (by rw [complexToEuc2CLE_A8_norm]; exact hw1)⟩
    have hEq : (P1.T6₁ k).Φ (g_own.chart (w, 0)) = P1.F_cont k t_own (boundaryS1ToD2 z1) := by
      rw [hFcont_bdy_g z1]; simp [raw, z1]
    change (P1.T6₁ k).Φ (g_own.chart (w, 0)) ∈ W_open₀
    rw [hEq]; exact hFcont_sub_W₀ ⟨_, rfl⟩
  obtain ⟨b₀, C₀, d₀, R₀, hd₀_pos, hd₀_lt1, hR₀_gt1, hC₀_W₀, hC₀_match, _, hRaw_imm₀, hRaw_inj₀,
      hGen₀, hDP₀_lt, _⟩ :=
    p1bStep3_uniDrv_twoSidedSmoothCap_of_continuousFill P.orient OG.isClosed_obstacleWExt
      hWopen₀_o hWopen₀_obs hWloc_o ((P1.T6₁ k).smooth.mono inter_subset_left)
      ((P1.T6₁ k).injective.mono inter_subset_left) (fun z hz => (P1.T6₁ k).regular z hz.1)
      (by rintro _ ⟨z, hz, rfl⟩; exact hz.2) g_own hg_sub_Wloc (P1.F_cont k t_own) hFcont_sub_W₀
      hFcont_bdy_g (ι_av := PEmpty) PEmpty.elim (fun i => i.elim) (fun i => i.elim)
  -- Step 2: Clean collar near `‖u‖ = 1` avoiding `obs ∪ foreign base ∪ all guards ∪ all S_clean` on `{d₁ < ‖u‖ < R₁}`
  -- AND avoiding `(P1.T6₁ k).baseCarrier` on `{d₁ < ‖u‖ < 1}`!
  have hg_disj_guards : Disjoint ((P1.T6₁ k).Φ '' g_own.support) (⋃ a : PosIdx, guard a) := by
    rw [disjoint_iUnion_right]; rintro ⟨l, s⟩
    rw [hg_germ.framedCircle_image_eq]
    by_cases hlk : l = k
    · subst hlk
      rw [disjoint_left]; rintro y ⟨z, hz, rfl⟩ hyG
      have hyT := hGuard_inter_ownBase ⟨l, s⟩
        ⟨hyG, Or.inl ⟨z, Or.inl ((P1.T6₁ l).tower.outlet_subset t_own.1 hz), rfl⟩⟩
      rcases hyT with ⟨w, hw, hEq⟩
      have hzw : z = w := (P1.T6₁ l).injective
        ((P1.T6₁ l).base_sub (Or.inl ((P1.T6₁ l).tower.outlet_subset t_own.1 hz)))
        ((P1.T6₁ l).base_sub (Or.inl ((P1.T6₁ l).tower.outlet_subset s.1 hw))) hEq.symm
      exact disjoint_left.mp (s2p1_opposite_side_terms_disj (P1.dec₁ l) (P1.T6₁ l).admissible
        (by rw [t_own.2, s.2]; decide)) hz (hzw ▸ hw)
    · exact (P1.G7_pos_foreign_base l s k hlk).symm.mono
        (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl ((P1.T6₁ k).tower.outlet_subset t_own.1 hz), rfl⟩)
        (p1bStep3_height2Grope_guardSet_subset_carrier _ _)
  have hg_disj_Sclean : Disjoint ((P1.T6₁ k).Φ '' g_own.support)
      (⋃ b : BranchIdx, (P1.S_clean b.1 b.2).closedCarrier) := by
    rw [disjoint_iUnion_right]; rintro ⟨l, i₁⟩
    rw [hg_germ.framedCircle_image_eq]
    by_cases hlk : l = k
    · subst hlk
      rw [disjoint_left]; rintro y ⟨z, hz, rfl⟩ hyS
      have hyBase : (P1.T6₁ l).Φ z ∈ (P1.T6₁ l).baseCarrier :=
        Or.inl ⟨z, Or.inl ((P1.T6₁ l).tower.outlet_subset t_own.1 hz), rfl⟩
      have hyNotR2 : (P1.T6₁ l).Φ z ∉ (P1.T6₁ l).Φ '' ((P1.dec₁ l).r₂ i₁).surface.image := by
        rintro ⟨w, hw, hEq⟩
        have hzw : z = w := (P1.T6₁ l).injective
          ((P1.T6₁ l).base_sub (Or.inl ((P1.T6₁ l).tower.outlet_subset t_own.1 hz)))
          ((P1.T6₁ l).base_sub (Or.inl (s2p1_h1_sub_tower (P1.dec₁ l) i₁
            ((p1bStep3_h1_support_eq_r2_union_h2 (P1.dec₁ l) i₁).symm.subset (Or.inl hw))))) hEq.symm
        exact disjoint_left.mp (s2p1_term_disj_any_r2 (P1.dec₁ l) (P1.T6₁ l).admissible t_own.1 i₁) hz (hzw ▸ hw)
      rcases hyS with ((hyΔ | hyM) | hyV) | hyF
      · exact disjoint_left.mp (P1.S_clean l i₁).Δ_clV_disj_base (Or.inl hyΔ) hyBase
      · rcases hyM with ⟨pm, hpm⟩
        obtain ⟨u, _, huEq⟩ := (P1.S_clean l i₁).M_base_loc pm (hpm ▸ hyBase)
        have hu_in_r2 : (P1.S_clean l i₁).F_patch.core u ∈ (P1.T6₁ l).Φ '' ((P1.dec₁ l).r₂ i₁).surface.image := by
          rw [((P1.S_clean l i₁).z_props u).2]
          have hzu := ((P1.S_clean l i₁).z_props u).1
          have hsrc : (P1.S_clean l i₁).z_patch u ∈ ((P1.dec₁ l).r₂ i₁).surface.sites.planeChartSource := by
            have hzu2 := hzu.2
            rw [HandleSites.remainingPlane_iff] at hzu2
            rw [HandleSites.planeChartSource, HandleSites.remainingPlane_iff]
            intro q hq hm
            exact hzu2 q hq (closedDisk_mem.mpr ((closedDisk_mem.mp hm).trans (by norm_num)))
          exact ⟨_, ⟨_, (((P1.dec₁ l).r₂ i₁).surface.sites.planeInclusion_mem_surface_iff hsrc).mpr
            (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hzu.1).le), rfl⟩, rfl⟩
        exact hyNotR2 (hpm ▸ (huEq ▸ hu_in_r2))
      · exact disjoint_left.mp (P1.S_clean l i₁).Δ_clV_disj_base (Or.inr hyV) hyBase
      · exact disjoint_left.mp (P1.S_clean l i₁).F_disj_other_base hyF ⟨hyBase, hyNotR2⟩
    · exact (P1.S_clean_foreign_base l i₁ k hlk).symm.mono_left
        (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl ((P1.T6₁ k).tower.outlet_subset t_own.1 hz), rfl⟩)
  let O_near : Set M := W_open₀ \ ((⋃ a : PosIdx, guard a) ∪ (⋃ b : BranchIdx, (P1.S_clean b.1 b.2).closedCarrier))
  have hOnear_o : IsOpen O_near := hWopen₀_o.sdiff (hAllGuard_cl.union hAllSclean_cl)
  have hOnear_g : (P1.T6₁ k).Φ '' g_own.support ⊆ O_near := by
    rintro y hy
    refine ⟨(by rcases hy with ⟨z, hz, rfl⟩; exact (hg_sub_Wloc hz).2), fun h => h.elim
      (disjoint_left.mp hg_disj_guards hy) (disjoint_left.mp hg_disj_Sclean hy)⟩
  have hRaw_cd₀ : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ raw {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀} := by
    have hO : IsOpen {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hC0_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C₀.disc) :=
      C₀.disc.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    exact hC0_cd.contMDiffOn.congr fun u hu => (hC₀_match u hu.1 hu.2).symm
  obtain ⟨d₁, R₁, hd₁_gt, hd₁_lt1, hR₁_gt1, hR₁_lt, hRaw_Onear, hRaw_offBase⟩ :=
    s2p1_raw_clean_near_circle (P1.T6₁ k) (P1.dec₁ k) (P1.collar_L_shrunk₁ k) t_own.1 g_own hg_germ
      hOnear_o hOnear_g hd₀_lt1 hR₀_gt1 hRaw_cd₀.continuousOn
  have hd₁_pos : 0 < d₁ := hd₀_pos.trans hd₁_gt
  let r_in : ℝ := (d₁ + 1) / 2
  have hrin_gt : d₁ < r_in := by dsimp [r_in]; linarith only [hd₁_lt1]
  have hrin_lt1 : r_in < 1 := by dsimp [r_in]; linarith only [hd₁_lt1]
  have hrin_pos : 0 < r_in := hd₁_pos.trans hrin_gt
  let A_out : Set M := raw '' {w : Euc2 | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ 1}
  have hAout_eq_C0 : A_out = C₀.disc.core '' {w : ClosedD2 | r_in ≤ ‖w.1‖} := by
    ext y; constructor
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      refine ⟨⟨w, mem_closedBall_zero_iff.mpr hw2⟩, hw1, ?_⟩
      rw [← discCoreMap4D_eq_core]; exact hC₀_match w (by linarith only [hd₁_gt, hrin_gt, hw1]) (hw2.trans_lt hR₀_gt1)
    · rintro ⟨w, hw1, rfl⟩
      have hw1' : r_in ≤ ‖(w : Euc2)‖ := hw1
      refine ⟨w.1, ⟨hw1', mem_closedBall_zero_iff.mp w.2⟩, ?_⟩
      rw [← discCoreMap4D_eq_core]; exact (hC₀_match w.1 (by linarith only [hd₁_gt, hrin_gt, hw1']) ((mem_closedBall_zero_iff.mp w.2).trans_lt hR₀_gt1)).symm
  have hAout_cpt : IsCompact A_out := by
    rw [hAout_eq_C0]
    exact (isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)).isCompact.image C₀.disc.core.continuous
  have hC0_in_disj_out : Disjoint (C₀.disc.core '' {u : ClosedD2 | ‖u.1‖ < r_in})
      (C₀.disc.core '' {w : ClosedD2 | r_in ≤ ‖w.1‖}) := by
    rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨w, hw, hEq⟩
    have hu' : ‖(u : Euc2)‖ < r_in := hu
    have hw' : r_in ≤ ‖(w : Euc2)‖ := hw
    have hne : u.1 ≠ w.1 := fun h => by rw [h] at hu'; exact not_lt_of_ge hw' hu'
    have hEqD : discCoreMap4D C₀.disc u.1 = discCoreMap4D C₀.disc w.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq.symm
    have hlt := (hDP₀_lt u.1 u.2 w.1 w.2 hne hEqD).2
    linarith only [hw', hrin_gt, hd₁_gt, hlt]
  let K_bdy_avoid : Set M :=
    OG.obstacleWExt ∪ (⋃ m : OG.κ, (P1.T6₁ m).baseCarrier) ∪
      (⋃ a : PosIdx, guard a) ∪ (⋃ b : BranchIdx, (P1.S_clean b.1 b.2).closedCarrier)
  have hKbdy_cl : IsClosed K_bdy_avoid :=
    ((OG.isClosed_obstacleWExt.union hAllBase_cl).union hAllGuard_cl).union hAllSclean_cl
  have hSr_disj_Kbdy : Disjoint (discCoreMap4D C₀.disc '' Metric.sphere (0 : Euc2) r_in) K_bdy_avoid := by
    rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hK
    have hu_n : ‖u‖ = r_in := mem_sphere_zero_iff_norm.mp hu
    have hEq : discCoreMap4D C₀.disc u = raw u :=
      hC₀_match u (by linarith only [hu_n, hrin_gt, hd₁_gt]) (by linarith only [hu_n, hrin_lt1, hR₀_gt1])
    rw [hEq] at hK
    have hOn := hRaw_Onear u (by linarith only [hu_n, hrin_gt]) (by linarith only [hu_n, hrin_lt1, hR₁_gt1])
    rcases hK with ((hO | hB) | hG) | hS
    · exact hWopen₀_obs hOn.1 hO
    · rcases mem_iUnion.mp hB with ⟨m, hm⟩
      by_cases hmk : m = k
      · subst hmk; exact hRaw_offBase u (by linarith only [hu_n, hrin_gt]) (by linarith only [hu_n, hrin_lt1]) hm
      · exact hOn.1.2 (Or.inr (mem_iUnion.mpr ⟨⟨m, hmk⟩, hm⟩))
    · exact hOn.2 (Or.inl hG)
    · exact hOn.2 (Or.inr hS)
  obtain ⟨b_in, C_in, ρ_t, hρt0, hρt1, hCin_ext, hCin_sub, hCin_open_Aout, hbin_disj_Kbdy⟩ :=
    sub1BC05A_restrict_smoothCap_inner_avoid C₀ hd₁_pos hrin_gt hrin_lt1 hR₁_gt1
      (fun u hu1 hu2 => hC₀_match u (hd₁_gt.trans hu1) (hu2.trans hR₁_lt))
      (hRaw_inj₀.mono (show {u : Euc2 | d₁ < ‖u‖ ∧ ‖u‖ < R₁} ⊆ {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀} from
        fun _ hu => ⟨hd₁_gt.trans hu.1, hu.2.trans hR₁_lt⟩))
      hC0_in_disj_out hKbdy_cl hSr_disj_Kbdy
  have hCin_core (u : ClosedD2) : C_in.disc.core u = discCoreMap4D C₀.disc (r_in • u.1) := by
    rw [← discCoreMap4D_eq_core]; change C_in.disc.extMap (euc2ProdToEuc4 (u.1, 0)) = _
    rw [hCin_ext]; simp [discCoreMap4D]
  have hCin_match : ∀ u : Euc2, d₁ / r_in < ‖u‖ → ‖u‖ < R₁ / r_in →
      C_in.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw (r_in • u) := fun u hu1 hu2 => by
    rw [hCin_ext]; simp only [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
    exact hC₀_match (r_in • u)
      (by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; linarith only [hd₁_gt, (div_lt_iff₀' hrin_pos).mp hu1])
      (by rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; linarith only [hR₁_lt, (lt_div_iff₀' hrin_pos).mp hu2])
  have hCin_gen : P1BStep2GenericCap P.orient C_in := by
    have hCore_eq : discCoreMap4D C_in.disc = fun u => discCoreMap4D C₀.disc (r_in • u) := funext fun u => by
      change C_in.disc.extMap (euc2ProdToEuc4 (u, 0)) = _; rw [hCin_ext]; simp [discCoreMap4D]
    have hC0_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C₀.disc) :=
      C₀.disc.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    have hru_mem (u : Euc2) (hu : u ∈ ClosedD2) : r_in • u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hrin_pos.le]; nlinarith only [hrin_pos, hrin_lt1, mem_closedBall_zero_iff.mp hu, norm_nonneg u])
    refine ⟨fun u hu v hv hne hEq => ?_, fun u hu v hv hne hEq => ?_, fun u hu v hv w hw h12 h13 => ?_, ?_⟩
    · rw [hCore_eq] at hEq
      have hlt := hDP₀_lt (r_in • u) (hru_mem u hu) (r_in • v) (hru_mem v hv)
        (fun h => hne (smul_right_injective Euc2 hrin_pos.ne' h)) hEq
      simp only [norm_smul, Real.norm_of_nonneg hrin_pos.le] at hlt
      exact ⟨by nlinarith only [hrin_pos, hrin_gt, hd₁_gt, hlt.1], by nlinarith only [hrin_pos, hrin_gt, hd₁_gt, hlt.2]⟩
    · rw [hCore_eq] at hEq ⊢
      exact p1bStep2_transverse_smul hrin_pos.ne' hC0_cd
        (hGen₀.transverse _ (hru_mem u hu) _ (hru_mem v hv)
          (fun h => hne (smul_right_injective Euc2 hrin_pos.ne' h)) hEq)
    · rw [hCore_eq] at h12 h13
      rcases hGen₀.no_triple _ (hru_mem u hu) _ (hru_mem v hv) _ (hru_mem w hw) h12 h13 with h | h | h
      · exact Or.inl (smul_right_injective Euc2 hrin_pos.ne' h)
      · exact Or.inr (Or.inl (smul_right_injective Euc2 hrin_pos.ne' h))
      · exact Or.inr (Or.inr (smul_right_injective Euc2 hrin_pos.ne' h))
    · let φ : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 := fun q =>
        (⟨r_in • q.1.1, hru_mem q.1.1 q.1.2⟩, ⟨r_in • q.2.1, hru_mem q.2.1 q.2.2⟩)
      have hφ_inj : Injective φ := fun a b h => Prod.ext
        (Subtype.ext (smul_right_injective Euc2 hrin_pos.ne' (congrArg (fun x => x.1.1) h)))
        (Subtype.ext (smul_right_injective Euc2 hrin_pos.ne' (congrArg (fun x => x.2.1) h)))
      refine (hGen₀.dp_fin.preimage hφ_inj.injOn).subset fun q ⟨hne, hEq⟩ =>
        ⟨fun h => hne (Subtype.ext (smul_right_injective Euc2 hrin_pos.ne' (congrArg Subtype.val h))), ?_⟩
      rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]
      change discCoreMap4D C₀.disc (r_in • q.1.1) = discCoreMap4D C₀.disc (r_in • q.2.1)
      rw [← hCin_core q.1, ← hCin_core q.2]; exact hEq
  -- Step 3: Global open room `Ω_11_38` and finite sets `G_hit : Finset PosIdx` and `B_hit : Finset BranchIdx`!
  let Ω_11_38 : Set M := {x : M | P1BStep3MixedChain r ε 11 38 x (anchor k)} \ OG.obstacleWExt
  have hΩ11_o : IsOpen Ω_11_38 :=
    (p1bStep3_mixedChain_isOpen_left P.continuous_r (Or.inl (by omega)) (anchor k)).sdiff OG.isClosed_obstacleWExt
  have hΩ11_obs : Disjoint Ω_11_38 OG.obstacleWExt := disjoint_sdiff_self_left
  have hΩ11_ctrl : HasControlDiameter r (p1bEpsInt ε) Ω_11_38 :=
    (p1bStep3_mixedBall_hasControlDiam (m_eps := 11) (m_del := 38) (by omega) (by omega) (anchor k)).mono sdiff_subset
  have hW0_sub_Ω11 : W_open₀ ⊆ Ω_11_38 := fun x hx =>
    ⟨p1bStep3_mixedChain_mono (by omega) (by omega) hx.1, hWopen₀_obs hx⟩
  have hCin_core_W0 : range C_in.disc.core ⊆ W_open₀ :=
    (p1bStep2_core_sub_framing C_in).trans (hCin_sub.trans hC₀_W₀)
  have hCin_core_cpt : IsCompact (range C_in.disc.core) := isCompact_range C_in.disc.core.continuous
  have hGhit_fin : {a : PosIdx | (range C_in.disc.core ∩ guard a).Nonempty}.Finite := by
    have hcov : ∀ x ∈ range C_in.disc.core, ∃ V, V ∈ 𝓝 x ∧ {a : PosIdx | (guard a ∩ V).Nonempty}.Finite :=
      fun x _ => hGuard_lf x
    choose V hVx hVfin using hcov
    have hVopen : ∀ x : range C_in.disc.core, ∃ U, IsOpen U ∧ x.1 ∈ U ∧ U ⊆ V x.1 x.2 := fun x => by
      obtain ⟨t, htV, hto, hxt⟩ := _root_.mem_nhds_iff.mp (hVx x.1 x.2)
      exact ⟨t, hto, hxt, htV⟩
    choose U hUo hxU hUV using hVopen
    obtain ⟨F, hF_cov⟩ := hCin_core_cpt.elim_finite_subcover (fun x : range C_in.disc.core => U x) hUo
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
    refine (F.finite_toSet.biUnion fun x _ => hVfin x.1 x.2).subset fun a ⟨y, hyC, hyG⟩ => ?_
    obtain ⟨x, hxF, hyU⟩ := mem_iUnion₂.mp (hF_cov hyC)
    exact mem_biUnion hxF ⟨y, hyG, hUV x hyU⟩
  let G_hit : Finset PosIdx := hGhit_fin.toFinset
  have hGhit_anchor : ∀ a ∈ G_hit, P1BStep3MixedChain r ε 4 14 (anchor a.1) (anchor k) := by
    intro a ha
    obtain ⟨y, hyC, hyG⟩ := hGhit_fin.mem_toFinset.mp ha
    have hy_k : P1BStep3MixedChain r ε 1 4 y (anchor k) := (hCin_core_W0 hyC).1
    have hy_l : P1BStep3MixedChain r ε 3 10 y (anchor a.1) :=
      P1.G7_pos_mixed a.1 a.2 y (p1bStep3_height2Grope_guardSet_subset_carrier _ _ hyG)
    simpa [Nat.add_comm] using p1bStep3_mixedChain_trans (p1bStep3_mixedChain_symm hy_l) hy_k
  let _ : Fintype (P1.dec₁ k).r₁.Outlet := Fintype.ofFinite _
  let kBranches : Finset BranchIdx := Finset.univ.image (fun i₁ : (P1.dec₁ k).r₁.Outlet => (⟨k, i₁⟩ : BranchIdx))
  let B_hit : Finset BranchIdx := kBranches ∪ G_hit.image branchOf
  have hBhit_anchor : ∀ b ∈ B_hit, P1BStep3MixedChain r ε 4 14 (anchor b.1) (anchor k) := by
    intro b hb
    rcases Finset.mem_union.mp hb with hk | hg
    · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hk
      exact p1bStep3_mixedChain_refl 4 14 (anchor k)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg
      exact hGhit_anchor a ha
  have hGuard_in_Ω11 : ∀ a ∈ G_hit, guard a ⊆ Ω_11_38 := fun a ha x hx =>
    ⟨p1bStep3_mixedChain_mono (by omega) (by omega)
      (p1bStep3_mixedChain_trans
        (P1.G7_pos_mixed a.1 a.2 x (p1bStep3_height2Grope_guardSet_subset_carrier _ _ hx))
        (hGhit_anchor a ha)),
     disjoint_left.mp (P1.G7_pos a.1 a.2).obs_clear (p1bStep3_height2Grope_guardSet_subset_carrier _ _ hx)⟩
  have hBranch_in_Ω11 : ∀ b ∈ B_hit, branchSet b ⊆ Ω_11_38 := fun b hb x hx =>
    ⟨p1bStep3_mixedChain_mono (by omega) (by omega)
      (p1bStep3_mixedChain_trans
        (p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ b.1)
          (by rw [hBase_eq_decomp]; exact Or.inr (mem_iUnion.mpr ⟨b.2, hx⟩)))
        (hBhit_anchor b hb)),
     fun hO => by
       rcases hx with ⟨z, hz, rfl⟩
       exact H5.U_sub_ext b.1 ((P1.T6₁ b.1).image_sub ⟨z,
         (P1.T6₁ b.1).base_sub (Or.inl (s2p1_h1_sub_tower (P1.dec₁ b.1) b.2 hz)), rfl⟩) hO⟩
  have hSclean_in_Ω11 : ∀ b ∈ B_hit, (P1.S_clean b.1 b.2).closedCarrier ⊆ Ω_11_38 := fun b hb x hx => by
    refine ⟨p1bStep3_mixedChain_trans (P1.S_clean_mixed b.1 b.2 x hx) (hBhit_anchor b hb), ?_⟩
    rcases hx with ((hΔ | hM) | hV) | hF
    · exact disjoint_left.mp (P1.S_clean b.1 b.2).Δ_obs hΔ
    · exact H5.U_sub_ext b.1 ((P1.T6₁ b.1).image_sub ((P1.S_clean b.1 b.2).M_clV_sub_W (Or.inl hM)))
    · exact disjoint_left.mp (P1.S_clean b.1 b.2).V_seam_cl_obs hV
    · exact H5.U_sub_ext b.1 ((P1.T6₁ b.1).image_sub ((P1.S_clean b.1 b.2).F_range_sub hF))
  -- Step 4 (Phase 1): Clear ALL `a ∈ G_hit` via `s2p1_phase1_clear_guards`!
  let K_out_B : Set M := ⋃ b : {b : BranchIdx // b ∉ B_hit}, branchSet b.1
  have hKoutB_cl : IsClosed K_out_B :=
    (hBranch_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun b => (hBranch_cpt b.1).isClosed
  let K_out_G : Set M := ⋃ a : {a : PosIdx // a ∉ G_hit}, guard a.1
  have hKoutG_cl : IsClosed K_out_G :=
    (hGuard_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun a => (hGuard_cpt a.1).isClosed
  have hCin_disj_allR1 : Disjoint (range C_in.disc.core) (⋃ m : OG.κ, r1LCol m) := by
    rw [disjoint_iUnion_right]; intro m
    by_cases hmk : m = k
    · subst hmk; rw [disjoint_left]; intro y hy hr1; exact (hCin_core_W0 hy).2 (Or.inl (Or.inr hr1))
    · rw [disjoint_left]; intro y hy hr1
      exact (hCin_core_W0 hy).2 (Or.inr (mem_iUnion.mpr ⟨⟨m, hmk⟩, by rw [hBase_eq_decomp]; exact Or.inl hr1⟩))
  have hCin_disj_outB : Disjoint (range C_in.disc.core) K_out_B := by
    rw [disjoint_iUnion_right]; rintro ⟨⟨m, i₁⟩, hnb⟩
    have hmk : m ≠ k := fun h => by
      subst h; exact hnb (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, rfl⟩))
    rw [disjoint_left]; intro y hy hbr
    exact (hCin_core_W0 hy).2 (Or.inr (mem_iUnion.mpr ⟨⟨m, hmk⟩, by rw [hBase_eq_decomp]; exact Or.inr (mem_iUnion.mpr ⟨i₁, hbr⟩)⟩))
  have hCin_disj_outG : Disjoint (range C_in.disc.core) K_out_G := by
    rw [disjoint_iUnion_right]; rintro ⟨a, hna⟩
    rw [disjoint_left]; intro y hyC hyG
    exact hna (hGhit_fin.mem_toFinset.mpr ⟨y, hyC, hyG⟩)
  have hAout_disj_allGuard : Disjoint A_out (⋃ a : PosIdx, guard a) := by
    rw [disjoint_left]; rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩ hG
    exact (hRaw_Onear w (hrin_gt.trans_le hw1) (hw2.trans_lt hR₁_gt1)).2 (Or.inl hG)
  have hAout_disj_allSclean : Disjoint A_out (⋃ b : BranchIdx, (P1.S_clean b.1 b.2).closedCarrier) := by
    rw [disjoint_left]; rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩ hS
    exact (hRaw_Onear w (hrin_gt.trans_le hw1) (hw2.trans_lt hR₁_gt1)).2 (Or.inr hS)
  have hbin_disj_allGuard : Disjoint (range b_in.map) (⋃ a : PosIdx, guard a) :=
    hbin_disj_Kbdy.mono_right (subset_union_right.trans subset_union_left)
  have hCin_Aout : ∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D C_in.disc u ∉ A_out := by
    intro u hu hA
    have hm : C_in.disc.framing (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩) ∈
        C_in.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} :=
      ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_ball_zero_iff.mpr hu, rfl⟩
    rw [hAout_eq_C0] at hA
    have hA' : C_in.disc.framing (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩) ∈
        C₀.disc.core '' {w : ClosedD2 | r_in ≤ ‖w.1‖} := by
      rw [← C_in.disc.extMap_eq]; exact hA
    exact disjoint_left.mp hCin_open_Aout hm hA'
  obtain ⟨C_1, hC1_Ω, _, hC1_germ, hC1_Aout, hC1_R1, hC1_outB, hC1_outG, hC1_hitG⟩ :=
    s2p1_phase1_clear_guards hClearGuard P1 r_L δ_L
      hrL_lo hrL_lt1 hδL_pos hδL_small hCol_bij hCol_inj hCol_disj_in
      hΩ11_o hΩ11_obs hAout_cpt hAllR1_cl hKoutB_cl hKoutG_cl G_hit
      hGuard_in_Ω11
      (fun a _ => hAout_disj_allGuard.mono_right (subset_iUnion guard a))
      (fun a _ => disjoint_iUnion_right.mpr fun m => hGuard_disj_r1LCol a m)
      (fun a ha => disjoint_iUnion_right.mpr fun ⟨b, hnb⟩ =>
        hGuard_disj_otherBranch a b fun h => hnb (h ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
      (fun a ha => disjoint_iUnion_right.mpr fun ⟨a', hna'⟩ => hGuard_pw fun h => hna' (by dsimp only at h; exact h ▸ ha))
      hGuard_pw
      (fun a _ => hbin_disj_allGuard.mono_right (subset_iUnion guard a))
      C_in (hCin_core_W0.trans hW0_sub_Ω11) hCin_gen hCin_Aout
      hCin_disj_allR1 hCin_disj_outB hCin_disj_outG
  have hC1_allGuard : Disjoint (range C_1.disc.core) (⋃ a : PosIdx, guard a) := by
    rw [disjoint_iUnion_right]; intro a
    by_cases ha : a ∈ G_hit
    · exact hC1_hitG a ha
    · exact hC1_outG.mono_right (subset_iUnion (fun x : {x : PosIdx // x ∉ G_hit} => guard x.1) ⟨a, ha⟩)
  obtain ⟨d₁_in, R₁_in, hd1in_gt, hd1in_lt1, hR1in_gt1, hR1in_lt, hC1_match⟩ :=
    p1bStep3_p181s3_s2p1_collar_match_of_germ C_in C_1 hC1_germ
      ((div_lt_one hrin_pos).mpr hrin_gt) ((one_lt_div hrin_pos).mpr (hrin_lt1.trans hR₁_gt1)) hCin_match
  -- Step 5 (Phase 2): Clear ALL branches `b ∈ B_hit` via `s2p1_phase2_clear_branches`!
  have hRaw_disj_branch (b : BranchIdx) : ∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < 1 → raw u ∉ branchSet b := by
    intro u hu1 hu2 hbr
    by_cases hbk : b.1 = k
    · rcases b with ⟨m, i₁⟩; dsimp only at hbk; subst hbk
      exact hRaw_offBase u hu1 hu2 (by rw [hBase_eq_decomp]; exact Or.inr (mem_iUnion.mpr ⟨i₁, hbr⟩))
    · exact (hRaw_Onear u hu1 (hu2.trans hR₁_gt1)).1.2 (Or.inr (mem_iUnion.mpr
        ⟨⟨b.1, hbk⟩, by rw [hBase_eq_decomp]; exact Or.inr (mem_iUnion.mpr ⟨b.2, hbr⟩)⟩))
  have hAout_disj_act (b : BranchIdx) :
      Disjoint A_out ((P1.T6₁ b.1).Φ '' p1bStep2_towerActiveAboveRoot ((P1.dec₁ b.1).h₁ b.2)) := by
    rw [disjoint_left]; rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩ ⟨z, hzAct, hEqz⟩
    have hz_h1 : z ∈ ((P1.dec₁ b.1).h₁ b.2).support :=
      ((p1bStep2_towerActiveAboveRoot_sub_aboveRoot (((P1.dec₁ b.1).eq₁ ▸ (P1.T6₁ b.1).admissible).sub b.2)).trans
        ((p1bStep2_towerAboveRoot_sub_interior (((P1.dec₁ b.1).eq₁ ▸ (P1.T6₁ b.1).admissible).sub b.2)).trans sdiff_subset)) hzAct
    by_cases hw_lt : ‖w‖ < 1
    · exact hRaw_disj_branch b w (hrin_gt.trans_le hw1) hw_lt ⟨z, hz_h1, hEqz⟩
    · have hw_eq1 : ‖w‖ = 1 := le_antisymm hw2 (not_lt.mp hw_lt)
      have hg_w : g_own.chart (complexToEuc2CLE_A8.symm w, 0) ∈ ((P1.T6₁ k).tower.terminalBoundary t_own.1).support :=
        hg_germ.framedCircle_image_eq ▸ ⟨_, attachingCircle_iff.mpr
          ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact hw_eq1, rfl⟩, rfl⟩
      by_cases hbk : b.1 = k
      · rcases b with ⟨m, i₁⟩; dsimp only at hbk; subst hbk
        have hzw : z = g_own.chart (complexToEuc2CLE_A8.symm w, 0) := (P1.T6₁ m).injective
          ((P1.T6₁ m).base_sub (Or.inl (s2p1_h1_sub_tower (P1.dec₁ m) i₁ hz_h1)))
          ((P1.T6₁ m).base_sub (Or.inl ((P1.T6₁ m).tower.outlet_subset t_own.1 hg_w))) hEqz
        exact disjoint_left.mp (p1bStep2_terminalBoundary_disj_activeAboveRoot (P1.T6₁ m).admissible t_own.1)
          (hzw ▸ hg_w) (s2p1_towerActive_h1_sub_tower (P1.dec₁ m) i₁ hzAct)
      · exact (hRaw_Onear w (hrin_gt.trans_le hw1) (hw2.trans_lt hR₁_gt1)).1.2 (Or.inr (mem_iUnion.mpr
          ⟨⟨b.1, hbk⟩, by rw [hBase_eq_decomp]; exact Or.inr (mem_iUnion.mpr ⟨b.2, z, hz_h1, hEqz⟩)⟩))
  have hAout_disj_r2 (b : BranchIdx) :
      Disjoint A_out ((P1.T6₁ b.1).Φ '' ((P1.dec₁ b.1).r₂ b.2).surface.image) := by
    rw [disjoint_left]; rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩ ⟨z, hz, hEqz⟩
    have hz_h1 : z ∈ ((P1.dec₁ b.1).h₁ b.2).support :=
      (p1bStep3_h1_support_eq_r2_union_h2 (P1.dec₁ b.1) b.2).symm.subset (Or.inl hz)
    by_cases hw_lt : ‖w‖ < 1
    · exact hRaw_disj_branch b w (hrin_gt.trans_le hw1) hw_lt ⟨z, hz_h1, hEqz⟩
    · have hw_eq1 : ‖w‖ = 1 := le_antisymm hw2 (not_lt.mp hw_lt)
      have hg_w : g_own.chart (complexToEuc2CLE_A8.symm w, 0) ∈ ((P1.T6₁ k).tower.terminalBoundary t_own.1).support :=
        hg_germ.framedCircle_image_eq ▸ ⟨_, attachingCircle_iff.mpr
          ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact hw_eq1, rfl⟩, rfl⟩
      by_cases hbk : b.1 = k
      · rcases b with ⟨m, i₁⟩; dsimp only at hbk; subst hbk
        have hzw : z = g_own.chart (complexToEuc2CLE_A8.symm w, 0) := (P1.T6₁ m).injective
          ((P1.T6₁ m).base_sub (Or.inl (s2p1_h1_sub_tower (P1.dec₁ m) i₁ hz_h1)))
          ((P1.T6₁ m).base_sub (Or.inl ((P1.T6₁ m).tower.outlet_subset t_own.1 hg_w))) hEqz
        exact disjoint_left.mp (s2p1_term_disj_any_r2 (P1.dec₁ m) (P1.T6₁ m).admissible t_own.1 i₁)
          (hzw ▸ hg_w) hz
      · exact (hRaw_Onear w (hrin_gt.trans_le hw1) (hw2.trans_lt hR₁_gt1)).1.2 (Or.inr (mem_iUnion.mpr
          ⟨⟨b.1, hbk⟩, by rw [hBase_eq_decomp]; exact Or.inr (mem_iUnion.mpr ⟨b.2, z, hz_h1, hEqz⟩)⟩))
  have hRaw_cd₁ : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ raw {u : Euc2 | d₁ < ‖u‖ ∧ ‖u‖ < R₁} :=
    hRaw_cd₀.mono fun _ hu => ⟨hd₁_gt.trans hu.1, hu.2.trans hR₁_lt⟩
  have hRaw_imm₁ : ∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < R₁ → IsManifoldImmersionAt 2 4 raw u :=
    fun u hu1 hu2 => hRaw_imm₀ u (hd₁_gt.trans hu1) (hu2.trans hR₁_lt)
  have hRaw_inj₁ : InjOn raw {u : Euc2 | d₁ < ‖u‖ ∧ ‖u‖ < R₁} :=
    hRaw_inj₀.mono (show {u : Euc2 | d₁ < ‖u‖ ∧ ‖u‖ < R₁} ⊆ {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀} from
      fun _ hu => ⟨hd₁_gt.trans hu.1, hu.2.trans hR₁_lt⟩)
  obtain ⟨b_2, C_2, d_2, R_2, hd2_gt, hd2_lt1, hR2_gt1, hR2_lt, hC2_Ω, hC2_match,
      hC2_Aout, hC2_guard, hC2_allBase⟩ :=
    s2p1_phase2_clear_branches P1 r_L hΩ11_o hΩ11_ctrl hΩ11_obs
      hBase_eq_decomp hGuard_inter_ownBase hAllGuard_cl hAllR1_cl hBranch_cpt
      hd₁_pos hrin_gt hrin_lt1 hR₁_gt1 hRaw_cd₁ hRaw_imm₁ hRaw_inj₁
      B_hit hBranch_in_Ω11 hSclean_in_Ω11 hRaw_disj_branch hAout_disj_act hAout_disj_r2
      (fun b => hAout_disj_allSclean.mono_right (subset_iUnion (fun x : BranchIdx => (P1.S_clean x.1 x.2).closedCarrier) b))
      hKoutB_cl C_1 hd1in_gt hd1in_lt1 hR1in_gt1 hR1in_lt
      hC1_Ω hC1_match hC1_Aout hC1_allGuard hC1_R1 hC1_outB
  -- Step 6: Finalize (`genPos` + inner-to-full glue + kink balance) via `s2p1_finalize_gen_glue_balance`!
  exact s2p1_finalize_gen_glue_balance P1 r_L k j p hΩ11_o hΩ11_ctrl hΩ11_obs (fun _ hx => hx.1)
    hd₁_pos hrin_gt hrin_lt1 hR₁_gt1 hRaw_cd₁ hRaw_imm₁ hRaw_inj₁
    (fun u hu1 hu2 => hW0_sub_Ω11 (hRaw_Onear u hu1 hu2).1)
    (fun u hu1 hu2 l hlk hB => (hRaw_Onear u hu1 hu2).1.2 (Or.inr (mem_iUnion.mpr ⟨⟨l, hlk⟩, hB⟩)))
    (fun u hu1 hu2 hG => (hRaw_Onear u hu1 hu2).2 (Or.inl hG))
    hRaw_offBase (hRaw_disj_branch ⟨k, j.1.1⟩) hAllBase_cl hAllGuard_cl
    C_2 hd2_gt hd2_lt1 hR2_gt1 hR2_lt hC2_Ω hC2_match hC2_Aout hC2_guard hC2_allBase

end S2P1Assembly

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_p181s3_s2p1_of_clearOneGuardSet
