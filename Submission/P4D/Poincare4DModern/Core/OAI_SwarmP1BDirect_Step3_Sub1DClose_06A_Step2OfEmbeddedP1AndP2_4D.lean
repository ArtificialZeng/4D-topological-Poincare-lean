import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_05_Step2Assembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C1_GropeThinToSkel4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Step 2 Assembly with Embedded-Collar `P1` (`OAI_SwarmP1BDirect_Step3_Sub1DClose_06A_Step2OfEmbeddedP1AndP2_4D`)

Bridges the embedded-leaf-collar Step 2 Phase A interface (`P1BStep3Sub1D_Step2_P1_EmbeddedCollar`,
matching the exact `(r_L, δ_L, hCol_bij, hCol_inj, hCol_disj_in)` output of
`FillTwist_03C1.p1bStep3_gropeLeafCollarRadius`) directly to `Sub1BCClose_05`'s exact Phase B
interface (`P1BStep3Step2_P2_SpliceClearFinalizeOnTwisted`), yielding
`P1BStep3Prop181_Step2_MinusFillsG7` without modifying `Sub1BCClose_05` or `P2`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Embedded-Collar Step 2 `P1` & Single-Guard Clearing Interfaces -/

/-- **Embedded-Leaf-Collar Step 2 Piece 1 (`P1BStep3Sub1D_Step2_P1_EmbeddedCollar`)**:
Matches the exact `(r_L, δ_L)` witnesses from `p1bStep3_gropeLeafCollarRadius` and is
character-for-character identical to `P1BStep3P181S3_Step2_P1_EmbeddedCollarGuardClearCap`. -/
def P1BStep3Sub1D_Step2_P1_EmbeddedCollar : Prop :=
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

/-- **Single Height-2 Guard-Set Clearing (`P1BStep3Sub1D_S2P1_ClearOneGuardSet`)**:
Character-for-character identical to `P1BStep3P181S3_S2P1_ClearOneGuardSet`. -/
def P1BStep3Sub1D_S2P1_ClearOneGuardSet : Prop :=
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

/-! ## Section 2 — Tower Support & Cast Helpers -/

section Helpers06A

private lemma s06A_h1_support_rebuild_eq {T : Tower} (dec : SixLevelTowerDecomp T)
    (ha : T.Admissible) (i₁ : dec.r₁.Outlet) :
    ((p1bStep3_rebuiltDecomp dec dec.stage6).h₁ i₁).support = (dec.h₁ i₁).support := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ ha
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ (i₂) : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ (i₂ i₃) : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible :=
    dec.eq₄ i₁ i₂ i₃ ▸ (ha₃ i₂).sub i₃
  have ha₅ (i₂ i₃ i₄) : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible :=
    dec.eq₅ i₁ i₂ i₃ i₄ ▸ (ha₄ i₂ i₃).sub i₄
  have ha₆ (i₂ i₃ i₄ i₅) :
      (Tower.attach (dec.stage6 ⟨i₁, i₂, i₃, i₄, i₅⟩) (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible :=
    dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ (ha₅ i₂ i₃ i₄).sub i₅
  have h5 (i₂ i₃ i₄ i₅) :
      (Tower.singleStage (dec.stage6 ⟨i₁, i₂, i₃, i₄, i₅⟩)).support = (dec.h₅ i₁ i₂ i₃ i₄ i₅).support := by
    rw [Tower.singleStage_W, congrArg Tower.support (dec.eq₆ i₁ i₂ i₃ i₄ i₅)]
    change (dec.stage6 ⟨i₁, i₂, i₃, i₄, i₅⟩).support =
      (dec.stage6 ⟨i₁, i₂, i₃, i₄, i₅⟩).support ∪ ⋃ o, (dec.h₆ i₁ i₂ i₃ i₄ i₅ o).support
    refine subset_antisymm subset_union_left (union_subset Subset.rfl (iUnion_subset fun o => ?_))
    rw [congrArg Tower.support (dec.leaf₆ i₁ i₂ i₃ i₄ i₅ o)]
    change (dec.h₆ i₁ i₂ i₃ i₄ i₅ o).attachingBoundary.support ⊆ _
    rw [((ha₆ i₂ i₃ i₄ i₅).entry o).framedCircle_image_eq]
    exact ((dec.stage6 ⟨i₁, i₂, i₃, i₄, i₅⟩).tips o).trans (dec.stage6 ⟨i₁, i₂, i₃, i₄, i₅⟩).nostrict
  have h4 (i₂ i₃ i₄) :
      (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (fun i₅ => Tower.singleStage (dec.stage6 ⟨i₁, i₂, i₃, i₄, i₅⟩))).support =
        (dec.h₄ i₁ i₂ i₃ i₄).support := by
    rw [congrArg Tower.support (dec.eq₅ i₁ i₂ i₃ i₄), Tower.support, Tower.support]
    congr 1; ext x; simp only [mem_iUnion, h5]
  have h3 (i₂ i₃) :
      (Tower.attach (dec.r₄ i₁ i₂ i₃) (fun i₄ =>
        Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (fun i₅ => Tower.singleStage (dec.stage6 ⟨i₁, i₂, i₃, i₄, i₅⟩)))).support =
        (dec.h₃ i₁ i₂ i₃).support := by
    rw [congrArg Tower.support (dec.eq₄ i₁ i₂ i₃), Tower.support, Tower.support]
    congr 1; ext x; simp only [mem_iUnion, h4]
  have h2 (i₂) :
      (Tower.attach (dec.r₃ i₁ i₂) (fun i₃ =>
        Tower.attach (dec.r₄ i₁ i₂ i₃) (fun i₄ =>
          Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (fun i₅ => Tower.singleStage (dec.stage6 ⟨i₁, i₂, i₃, i₄, i₅⟩))))).support =
        (dec.h₂ i₁ i₂).support := by
    rw [congrArg Tower.support (dec.eq₃ i₁ i₂), Tower.support, Tower.support]
    congr 1; ext x; simp only [mem_iUnion, h3]
  change (Tower.attach (dec.r₂ i₁) _).support = _
  rw [congrArg Tower.support (dec.eq₂ i₁), Tower.support, Tower.support]
  congr 1; ext x; simp only [mem_iUnion, h2]

private lemma s06A_rebuild_support_eq {T : Tower} (dec : SixLevelTowerDecomp T)
    (ha : T.Admissible) :
    (dec.rebuildTower dec.stage6).support = T.support := by
  have hL : (dec.rebuildTower dec.stage6).support =
      dec.r₁.support ∪ ⋃ i₁, ((p1bStep3_rebuiltDecomp dec dec.stage6).h₁ i₁).support := rfl
  have hR : T.support = dec.r₁.support ∪ ⋃ i₁, (dec.h₁ i₁).support :=
    congrArg Tower.support dec.eq₁
  rw [hL, hR]
  congr 1; ext x; simp only [mem_iUnion]
  exact exists_congr fun i₁ => by rw [s06A_h1_support_rebuild_eq dec ha i₁]

private lemma s06A_attach_h1_support_eq {r₁ r₁' : TowerStage .uncapped}
    {h₁ : r₁.Outlet → Tower} {h₁' : r₁'.Outlet → Tower}
    (e : Tower.attach r₁ h₁ = Tower.attach r₁' h₁') (i₁ : r₁.Outlet) :
    ∃ i₁' : r₁'.Outlet, (h₁ i₁).support = (h₁' i₁').support := by
  cases e; exact ⟨i₁, rfl⟩

private lemma s06A_cast_terminalBoundary {T₁ T₂ : Tower} (e : T₁ = T₂) (t : T₁.Terminal) :
    T₁.terminalBoundary t = T₂.terminalBoundary (Equiv.cast (congrArg Tower.Terminal e) t) := by
  subst e; rfl

private lemma s06A_cast_trans {T₁ T₂ T₃ : Tower} (e₁ : T₁ = T₂) (e₂ : T₂ = T₃) (t : T₁.Terminal) :
    Equiv.cast (congrArg Tower.Terminal e₂) (Equiv.cast (congrArg Tower.Terminal e₁) t) =
      Equiv.cast (congrArg Tower.Terminal (e₁.trans e₂)) t := by
  subst e₁; subst e₂; rfl

private lemma s06A_cast_rebuilt_isPlus_and_bdy {T₁ T₀ : Tower}
    (dec₀ : SixLevelTowerDecomp T₀) (e : T₁ = dec₀.rebuildTower dec₀.stage6) (t : T₁.Terminal) :
    (e.symm ▸ p1bStep3_rebuiltDecomp dec₀ dec₀.stage6).isPlusTerminal t =
      dec₀.isPlus5 (dec₀.rebuildTermEquiv dec₀.stage6 (Equiv.cast (congrArg Tower.Terminal e) t)).1 ∧
    T₁.terminalBoundary t =
      (dec₀.stage6 (dec₀.rebuildTermEquiv dec₀.stage6 (Equiv.cast (congrArg Tower.Terminal e) t)).1).outletCircle
        (dec₀.rebuildTermEquiv dec₀.stage6 (Equiv.cast (congrArg Tower.Terminal e) t)).2 := by
  subst e; exact ⟨rfl, rfl⟩

end Helpers06A

/-! ## Section 3 — Step 2 Assembly from Embedded-Collar `P1` and Exact `P2` -/

section Step2Bridge

set_option maxHeartbeats 3200000 in
/-- **Step 2 Assembly with Embedded-Collar `P1` (`p1bStep3_sub1D_step2_of_embeddedP1_and_P2`)**:
Preserves all `(r_L, δ_L, hCol_bij, hCol_inj, hCol_disj_in)` witnesses from
`p1bStep3_gropeLeafCollarRadius` into `P1BStep3Sub1D_Step2_P1_EmbeddedCollar`, while plugging
directly into `Sub1BCClose_05`'s exact `P1BStep3Step2_P2_SpliceClearFinalizeOnTwisted`! -/
theorem p1bStep3_sub1D_step2_of_embeddedP1_and_P2
    (hP1 : P1BStep3Sub1D_Step2_P1_EmbeddedCollar)
    (hP2 : P1BStep3Step2_P2_SpliceClearFinalizeOnTwisted) :
    P1BStep3Prop181_Step2_MinusFillsG7 := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 P1
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  -- Step 1: Extract full embedded leaf collar witnesses `(r_L, δ_L, ...)` for every `(+)`-side grope!
  have hrL_ex (k : OG.κ) (s : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true})
      (i : GropeLeafCapIndex (P1.G7_pos k s).grope) :=
    p1bStep3_gropeLeafCollarRadius (gropeLeafCap (P1.G7_pos k s).grope i)
  choose r_L δ_L hrL_lo hrL_lt1 hδL_pos hδL_small hCol_bij hCol_inj hCol_disj_in using hrL_ex
  have hrL0 (k) (s) (i) : 0 < r_L k s i := by linarith [hrL_lo k s i]
  -- Step 2: Standardize every `P1.T6₁ k` onto `T_std k := (P1.dec₁ k).rebuildTower (P1.dec₁ k).stage6`.
  have hstd_ex (k : OG.κ) := p1bStep3_standardize_sixLevel (P1.T6₁ k) (P1.dec₁ k)
  choose T6_std hstd_tow hstd_W hstd_Φ hstd_L hstd_col hstd_base hstd_germ using hstd_ex
  have hstd_tow' (k : OG.κ) : (T6_std k).tower = (P1.dec₁ k).rebuildTower (P1.dec₁ k).stage6 := by
    rw [hstd_tow k, p1bStep3_replaceMinusStage6_self (P1.dec₁ k)]
  -- Step 3: Run embedded-collar `P1` + `FillTwist_02B.p1bStep3_extract_winding_and_blend`!
  have hBlend_ex (k : OG.κ)
      (j : {j : (P1.dec₁ k).Stage5Idx // (P1.dec₁ k).isPlus5 j = false})
      (p : ((P1.dec₁ k).stage6 j.1).surface.sites.sites) :
      ∃ (w : ℤ) (a₁ a₄ R₃ ε_bl : ℝ) (G_bl : Euc4 → M)
        (b' : FramedDiskBoundary M OG.obstacleWExt) (D' : SmoothCap4D b'),
        0 < a₁ ∧ a₁ < a₄ ∧ a₄ < 1 ∧ 1 < R₃ ∧ 0 < ε_bl ∧
        P1BStep2GenericCap P.orient D' ∧
        discSelfInterSignSum P.orient D'.disc = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_bl
          {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < R₃ ∧ ‖(euc4ToEuc2Prod q).2‖ < ε_bl} ∧
        (∀ u : Euc2, ‖u‖ < R₃ → G_bl (euc2ProdToEuc4 (u, 0)) = discCoreMap4D D'.disc u) ∧
        (∀ u v : Euc2, a₄ ≤ ‖u‖ → ‖u‖ < R₃ → ‖v‖ < ε_bl →
          G_bl (euc2ProdToEuc4 (u, v)) =
            (P1.T6₁ k).Φ (((P1.dec₁ k).stage6 j.1).surface.chart
              (((P1.dec₁ k).stage6 j.1).surface.sites.outletChart p.1 .second 1
                (complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u,
                  l4Disk_complexMulCLM
                    (OAIBridge.circlePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val v)))))) ∧
        (∀ u : Euc2, ‖u‖ < R₃ →
          Function.Bijective
            (fderiv ℝ (chartAt Euc4 (G_bl (euc2ProdToEuc4 (u, 0))) ∘ G_bl) (euc2ProdToEuc4 (u, 0)))) ∧
        (∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D D'.disc u ∉ (P1.T6₁ k).baseCarrier) ∧
        (∀ l, l ≠ k → Disjoint (range D'.disc.core) (P1.T6₁ l).baseCarrier) ∧
        Disjoint (range D'.disc.core) OG.obstacleWExt ∧
        (∀ l s, Disjoint (range D'.disc.core)
          (p1bStep3_height2Grope_guardSet (P1.G7_pos l s) (r_L l s))) ∧
        (∀ x ∈ range D'.disc.core,
          P1BStep3MixedChain r ε 11 38 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
    obtain ⟨b, C, d, R, hd0, hd1, hR1, hGen, hBal, hCol_m, hCol_r, hOpen_own, hFor, hObs, hGrd, hMix⟩ :=
      hP1 ε P OG D H5 P1 r_L δ_L hrL_lo hrL_lt1 hδL_pos hδL_small hCol_bij hCol_inj hCol_disj_in k j p
    have hst_W : ((P1.dec₁ k).stage6 j.1).support ⊆ (P1.T6₁ k).W :=
      ((P1.dec₁ k).stage6_subset j.1).trans (subset_union_left.trans (P1.T6₁ k).base_sub)
    let Ω_star : Set M :=
      {x : M | P1BStep3MixedChain r ε 11 38 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)} ∩
        OG.obstacleWExtᶜ
    have hΩ_o : IsOpen Ω_star :=
      (p1bStep3_mixedChain_isOpen_left P.continuous_r (Or.inl (by omega)) _).inter
        OG.isClosed_obstacleWExt.isOpen_compl
    have hC_Ω : range C.disc.core ⊆ Ω_star := fun x hx =>
      ⟨hMix x hx, disjoint_left.mp hObs hx⟩
    obtain ⟨w, a₁, a₄, R₃, ε_bl, G_bl, b', D', ha₁0, ha₁₄, ha₄1, h1R₃, hεbl,
        hD'_cm, hD'_core, _, hD'_gen, hD'_bal, hG_cd, hG_core, _, hG_out, hG_bij, _⟩ :=
      p1bStep3_extract_winding_and_blend P.orient C hGen hBal ((P1.dec₁ k).stage6 j.1) p
        (P1.T6₁ k).openW (P1.T6₁ k).smooth (P1.T6₁ k).injective (P1.T6₁ k).regular hst_W
        hd0 hd1 hR1 hCol_m hCol_r hΩ_o hC_Ω
    refine ⟨w, a₁, a₄, R₃, ε_bl, G_bl, b', D', ha₁0, ha₁₄, ha₄1, h1R₃, hεbl,
      hD'_gen, hD'_bal, hG_cd, ?_, hG_out, hG_bij, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; rw [hD'_cm]; exact hG_core u hu
    · intro u hu; rw [hD'_cm]; exact hOpen_own u hu
    · intro l hl; rw [hD'_core]; exact hFor l hl
    · rw [hD'_core]; exact hObs
    · intro l s; rw [hD'_core]; exact hGrd l s
    · intro x hx; rw [hD'_core] at hx; exact hMix x hx
  choose w_site a₁_s a₄_s R₃_s εbl_s Gbl_s b'_s D'_s ha₁0_s ha₁₄_s ha₄1_s h1R₃_s hεbl_s
    hGen'_s hBal'_s hGcd_s hGcore_s hGout_s hGbij_s hD'own_s hD'for_s hD'obs_s hD'grd_s hD'mix_s
    using hBlend_ex
  -- Step 4: Twist every `T6_std k → T6₂ k` globally via `l4BodyPush_stage3_handleGauge` + `FillTwist_02A`!
  let twist_m (k : OG.κ) (j : {j : (P1.dec₁ k).Stage5Idx // (P1.dec₁ k).isPlus5 j = false})
      (sd : ScaledDisk) : ℤ :=
    if hp : sd ∈ ((P1.dec₁ k).stage6 j.1).surface.sites.sites then w_site k j ⟨sd, hp⟩ else 0
  have hGauge (k : OG.κ) (j : {j : (P1.dec₁ k).Stage5Idx // (P1.dec₁ k).isPlus5 j = false}) :=
    l4BodyPush_stage3_handleGauge ((P1.dec₁ k).stage6 j.1).surface.sites (twist_m k j)
  choose h_tw hh_sm hh_gen hh_base hh_first using hGauge
  have hL_disj_std (k : OG.κ) (j : {j : (P1.dec₁ k).Stage5Idx // (P1.dec₁ k).isPlus5 j = false}) :
      Disjoint (T6_std k).L ((P1.dec₁ k).stage6 j.1).interiorSupport := by
    rw [hstd_L k, disjoint_left]
    intro x hxL hxInt
    have hst_h1 : ((P1.dec₁ k).stage6 j.1).support ⊆ ((P1.dec₁ k).h₁ j.1.1).support := by
      rcases j with ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, _⟩
      exact (((((congrArg Tower.support ((P1.dec₁ k).eq₆ i₁ i₂ i₃ i₄ i₅) ▸ Tower.stage _).trans
        (congrArg Tower.support ((P1.dec₁ k).eq₅ i₁ i₂ i₃ i₄) ▸ Tower.child_subset _ i₅)).trans
        (congrArg Tower.support ((P1.dec₁ k).eq₄ i₁ i₂ i₃) ▸ Tower.child_subset _ i₄)).trans
        (congrArg Tower.support ((P1.dec₁ k).eq₃ i₁ i₂) ▸ Tower.child_subset _ i₃)).trans
        (congrArg Tower.support ((P1.dec₁ k).eq₂ i₁) ▸ Tower.child_subset _ i₂))
    have hmem_h1 : x ∈ ((P1.dec₁ k).h₁ j.1.1).support := hst_h1 (((P1.dec₁ k).stage6 j.1).nostrict hxInt)
    exact disjoint_left.mp (P1.collar_L_shrunk₁ k (P1.dec₁ k) j.1.1)
      (Or.inr (mem_image_of_mem _ hxL)) (mem_image_of_mem _ hmem_h1)
  have hTw_ex (k : OG.κ) :=
    p1bStep3_twist_grafted_stage6_germ_of_gauges (P1.dec₁ k) (T6_std k)
      (fun j => (P1.dec₁ k).stage6 j.1) (hstd_tow k) (hL_disj_std k)
      (h_tw k) (hh_sm k) (hh_base k) (hh_first k)
  choose T6₂ hT6₂_tow hh_cont Φ_tw hT6₂_L _ _ _ _ hT6₂_col _ _ hT6₂_base hT6₂_W _ hT6₂_eqΦ hT6₂_keep
    _ _ _ hT6₂_sec using hTw_ex
  have hT6₂_tow_reb (k : OG.κ) : (T6₂ k).tower = (P1.dec₁ k).rebuildTower (P1.dec₁ k).stage6 :=
    (hT6₂_tow k).trans (hstd_tow' k)
  have hT6₂_base_eq₁ (k : OG.κ) : (T6₂ k).baseCarrier = (P1.T6₁ k).baseCarrier :=
    (hT6₂_base k).trans (hstd_base k)
  have hT6₂_col_eq₁ (k : OG.κ) : (T6₂ k).collar.collarMap = (P1.T6₁ k).collar.collarMap := by
    rw [hT6₂_col k, hstd_col k]
  have hT6₂_L_eq₁ (k : OG.κ) : (T6₂ k).L = (P1.T6₁ k).L := (hT6₂_L k).trans (hstd_L k)
  have hT6₂_W_sub₁ (k : OG.κ) : (T6₂ k).W ⊆ (P1.T6₁ k).W := (hT6₂_W k).trans (hstd_W k).subset
  have hT6₂_eqΦ₁ (k : OG.κ) :
      EqOn (T6₂ k).Φ (P1.T6₁ k).Φ ((P1.T6₁ k).tower.support ∪ (P1.T6₁ k).L) := by
    have h1 := hT6₂_eqΦ k
    rw [hstd_Φ k, hstd_L k, hstd_tow' k, s06A_rebuild_support_eq (P1.dec₁ k) (P1.T6₁ k).admissible] at h1
    exact h1
  let dec₂ (k : OG.κ) : SixLevelTowerDecomp (T6₂ k).tower :=
    (hT6₂_tow_reb k).symm ▸ p1bStep3_rebuiltDecomp (P1.dec₁ k) (P1.dec₁ k).stage6
  have hColL₂ : ∀ k (dec : SixLevelTowerDecomp (T6₂ k).tower) (i₁ : dec.r₁.Outlet),
      Disjoint (range (T6₂ k).collar.collarMap ∪ (T6₂ k).Φ '' (T6₂ k).L)
        ((T6₂ k).Φ '' (dec.h₁ i₁).support) := by
    intro k dec i₁
    have heq_s : (T6₂ k).tower = (P1.dec₁ k).rebuildTower (P1.dec₁ k).stage6 := hT6₂_tow_reb k
    have hL_im : (T6₂ k).Φ '' (T6₂ k).L = (P1.T6₁ k).Φ '' (P1.T6₁ k).L := by
      rw [hT6₂_L_eq₁ k]; exact ((hT6₂_eqΦ₁ k).mono subset_union_right).image_eq
    have hsub_supp : (dec.h₁ i₁).support ⊆ (P1.T6₁ k).tower.support := by
      have h1 : (dec.h₁ i₁).support ⊆ (T6₂ k).tower.support :=
        (Tower.child_subset dec.h₁ i₁).trans (congrArg Tower.support dec.eq₁).symm.subset
      have h2 : (T6₂ k).tower.support = (P1.T6₁ k).tower.support :=
        (congrArg Tower.support heq_s).trans (s06A_rebuild_support_eq (P1.dec₁ k) (P1.T6₁ k).admissible)
      exact h1.trans h2.subset
    have heq_att : Tower.attach dec.r₁ dec.h₁ =
        Tower.attach (P1.dec₁ k).r₁ (p1bStep3_rebuiltDecomp (P1.dec₁ k) (P1.dec₁ k).stage6).h₁ :=
      dec.eq₁.symm.trans heq_s
    obtain ⟨i₁', hi₁'_eq⟩ := s06A_attach_h1_support_eq heq_att i₁
    have hhi_eq : (dec.h₁ i₁).support = ((P1.dec₁ k).h₁ i₁').support :=
      hi₁'_eq.trans (s06A_h1_support_rebuild_eq (P1.dec₁ k) (P1.T6₁ k).admissible i₁')
    have hhi_im : (T6₂ k).Φ '' (dec.h₁ i₁).support = (P1.T6₁ k).Φ '' ((P1.dec₁ k).h₁ i₁').support := by
      rw [((hT6₂_eqΦ₁ k).mono (hsub_supp.trans subset_union_left)).image_eq, hhi_eq]
    rw [hT6₂_col_eq₁ k, hL_im, hhi_im]
    exact P1.collar_L_shrunk₁ k (P1.dec₁ k) i₁'
  let toSig₂ (k : OG.κ) (t : (T6₂ k).tower.Terminal) :
      Σ j : (P1.dec₁ k).Stage5Idx, ((P1.dec₁ k).stage6 j).Outlet :=
    (P1.dec₁ k).rebuildTermEquiv (P1.dec₁ k).stage6
      (Equiv.cast (congrArg Tower.Terminal (hT6₂_tow_reb k)) t)
  have hplus_eq₂ (k : OG.κ) (t : (T6₂ k).tower.Terminal) :
      (dec₂ k).isPlusTerminal t = (P1.dec₁ k).isPlus5 (toSig₂ k t).1 :=
    (s06A_cast_rebuilt_isPlus_and_bdy (P1.dec₁ k) (hT6₂_tow_reb k) t).1
  have hbdy_eq₂ (k : OG.κ) (t : (T6₂ k).tower.Terminal) :
      (T6₂ k).tower.terminalBoundary t =
        ((P1.dec₁ k).stage6 (toSig₂ k t).1).outletCircle (toSig₂ k t).2 :=
    (s06A_cast_rebuilt_isPlus_and_bdy (P1.dec₁ k) (hT6₂_tow_reb k) t).2
  -- Step 5: Run exact `hP2` on every `(-)`-side terminal `(k, t)` of `T6₂ k`!
  have hNeg_ex (k : OG.κ) (t : {t : (T6₂ k).tower.Terminal // (dec₂ k).isPlusTerminal t = false}) :
      ∃ F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt ((T6₂ k).tower.terminalBoundary t.1)
          (T6₂ k).Φ ((T6₂ k).D_o t.1) ((T6₂ k).U_mod t.1),
        {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ F.disc.disc.core q.1 = F.disc.disc.core q.2}.Finite ∧
        (∀ u : Euc2, ‖u‖ < 1 → F.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (T6₂ k).baseCarrier) ∧
        (∀ l, l ≠ k → Disjoint (range F.disc.disc.core) (P1.T6₁ l).baseCarrier) ∧
        Disjoint (range F.disc.disc.core) OG.obstacleWExt ∧
        (∀ l s, Disjoint (range F.disc.disc.core)
          (p1bStep3_height2Grope_guardSet (P1.G7_pos l s) (r_L l s))) ∧
        (∀ x ∈ range F.disc.disc.core,
          P1BStep3MixedChain r ε 12 40 x ((T6₂ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
    let s := toSig₂ k t.1
    have hs_neg : (P1.dec₁ k).isPlus5 s.1 = false := (hplus_eq₂ k t.1).symm.trans t.2
    let j : {j : (P1.dec₁ k).Stage5Idx // (P1.dec₁ k).isPlus5 j = false} := ⟨s.1, hs_neg⟩
    let o : ((P1.dec₁ k).stage6 j.1).Outlet := s.2
    have ht_bdy : (T6₂ k).tower.terminalBoundary t.1 =
        ((P1.dec₁ k).stage6 j.1).surface.outgoingBoundary (o.1.1, .second) :=
      (hbdy_eq₂ k t.1).trans (p1bStep3_stage6_outletCircle_eq_outgoing (P1.dec₁ k) j.1 o)
    have hgen_o : h_tw k j ∘ ((P1.dec₁ k).stage6 j.1).surface.sites.generatingCircle o.1.1.1 .second =
        l4BodyPush_localizedCirclePow (w_site k j o.1.1) := by
      have h1 := hh_gen k j o.1.1.1 o.1.1.2
      simpa only [twist_m, dite_eq_left o.1.1.2] using h1
    have hfirst_o : h_tw k j (((P1.dec₁ k).stage6 j.1).surface.sites.torusInclusion o.1.1.1 (1, 1)) = 1 :=
      (hh_first k j o.1.1.1 o.1.1.2 1).eq_of_nhds
    have hTw_germ_o : ((T6₂ k).Φ ∘ ((T6₂ k).tower.terminalBoundary t.1).chart) =ᶠ[𝓝ˢ attachingCircle]
        ((P1.T6₁ k).Φ ∘ ((P1.dec₁ k).stage6 j.1).surface.chart ∘ swarmNormalGauge (h_tw k j) (hh_cont k j) ∘
          ((P1.dec₁ k).stage6 j.1).surface.sites.outletChart o.1.1.1 .second 1) := by
      rw [ht_bdy, ← hstd_Φ k]
      exact hT6₂_sec k j o.1.1
    exact hP2 ε P OG D H5 P1 r_L hrL0 hrL_lt1 k (T6₂ k) (hT6₂_tow_reb k) (hT6₂_col_eq₁ k) (hT6₂_base_eq₁ k)
      (hT6₂_L_eq₁ k) (hT6₂_W_sub₁ k) (hT6₂_eqΦ₁ k) j o t.1 ht_bdy (w_site k j o.1.1)
      (h_tw k j) (hh_sm k j) (hh_cont k j) hgen_o hfirst_o hTw_germ_o
      (a₁_s k j o.1.1) (a₄_s k j o.1.1) (R₃_s k j o.1.1) (εbl_s k j o.1.1) (Gbl_s k j o.1.1)
      (b'_s k j o.1.1) (D'_s k j o.1.1)
      (ha₁0_s k j o.1.1) (ha₁₄_s k j o.1.1) (ha₄1_s k j o.1.1) (h1R₃_s k j o.1.1) (hεbl_s k j o.1.1)
      (hGen'_s k j o.1.1) (hBal'_s k j o.1.1) (hGcd_s k j o.1.1) (hGcore_s k j o.1.1) (hGout_s k j o.1.1)
      (hGbij_s k j o.1.1) (hD'own_s k j o.1.1) (hD'for_s k j o.1.1) (hD'obs_s k j o.1.1)
      (hD'grd_s k j o.1.1) (hD'mix_s k j o.1.1)
  choose G7_neg hNeg_fin hNeg_open hNeg_for hNeg_obs hNeg_grd hNeg_mix using hNeg_ex
  let Z_neg : Set M := ⋃ a : Σ k : OG.κ, {t : (T6₂ k).tower.Terminal // (dec₂ k).isPlusTerminal t = false},
    range (G7_neg a.1 a.2).disc.disc.core
  have hZneg_lf : LocallyFinite (fun a : Σ k : OG.κ, {t : (T6₂ k).tower.Terminal // (dec₂ k).isPlusTerminal t = false} =>
      range (G7_neg a.1 a.2).disc.disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite T6₂ (m_eps := 12) (m_del := 40) (by omega) (by omega)
      (fun k t => range (G7_neg k t).disc.disc.core)
      (fun k t x hx => hNeg_mix k t x hx)
  have hZneg_cl : IsClosed Z_neg :=
    hZneg_lf.isClosed_iUnion fun a => (isCompact_range (G7_neg a.1 a.2).disc.disc.core.continuous).isClosed
  let oldPlusOf (k : OG.κ) (t : {t : (T6₂ k).tower.Terminal // (dec₂ k).isPlusTerminal t = true}) :
      {t₁ : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t₁ = true} :=
    ⟨(P1.dec₁ k).terminalToSigma.symm (toSig₂ k t.1), by
      unfold SixLevelTowerDecomp.isPlusTerminal
      rw [Equiv.apply_symm_apply]
      exact (hplus_eq₂ k t.1).symm.trans t.2⟩
  have holdPlus_inj (k : OG.κ) : Injective (oldPlusOf k) := fun t₁ t₂ hEq => by
    have h1 := congrArg Subtype.val hEq
    have h2 : toSig₂ k t₁.1 = toSig₂ k t₂.1 := (P1.dec₁ k).terminalToSigma.symm.injective h1
    have h3 := ((P1.dec₁ k).rebuildTermEquiv (P1.dec₁ k).stage6).injective h2
    exact Subtype.ext ((Equiv.cast (congrArg Tower.Terminal (hT6₂_tow_reb k))).injective h3)
  have hPos_ex (k : OG.κ) (t : {t : (T6₂ k).tower.Terminal // (dec₂ k).isPlusTerminal t = true}) :
      ∃ G' : P1BStep3OutletHeight2Grope P.orient OG.obstacleWExt ((T6₂ k).tower.terminalBoundary t.1) (T6₂ k).Φ,
        G'.grope.carrier ⊆ (P1.G7_pos k (oldPlusOf k t)).grope.carrier ∧
        G'.grope.carrier \ range G'.b.map ⊆
          (P1.G7_pos k (oldPlusOf k t)).grope.carrier \ range (P1.G7_pos k (oldPlusOf k t)).b.map ∧
        Disjoint G'.grope.carrier Z_neg := by
    let t_old := oldPlusOf k t
    let t_std : (T6_std k).tower.Terminal := Equiv.cast (congrArg Tower.Terminal (hT6₂_tow k)) t.1
    have hb_eq : (T6₂ k).tower.terminalBoundary t.1 = (T6_std k).tower.terminalBoundary t_std :=
      s06A_cast_terminalBoundary (hT6₂_tow k) t.1
    have hGerm : SameBoundaryGerm ((T6₂ k).tower.terminalBoundary t.1).chart
        ((P1.T6₁ k).tower.terminalBoundary t_old.1).chart := by
      rw [hb_eq]
      have hg := hstd_germ k t_std
      have hcast : Equiv.cast (congrArg Tower.Terminal (hstd_tow' k)) t_std =
          Equiv.cast (congrArg Tower.Terminal (hT6₂_tow_reb k)) t.1 :=
        s06A_cast_trans (hT6₂_tow k) (hstd_tow' k) t.1
      simpa only [oldPlusOf, toSig₂, hcast] using hg
    have hΦ_germ : (T6₂ k).Φ =ᶠ[𝓝ˢ ((P1.T6₁ k).tower.terminalBoundary t_old.1).support] (P1.T6₁ k).Φ := by
      let K_keep₀ : Set complexTwoSpace :=
        (P1.dec₁ k).body5Support ∪ (T6_std k).L ∪
          ⋃ jP : {j : (P1.dec₁ k).Stage5Idx // (P1.dec₁ k).isPlus5 j = true}, ((P1.dec₁ k).stage6 jP.1).support
      have hsupp_sub : ((P1.T6₁ k).tower.terminalBoundary t_old.1).support ⊆ K_keep₀ := by
        rw [← hGerm.framedCircle_image_eq, hbdy_eq₂ k t.1]
        have hs_pos : (P1.dec₁ k).isPlus5 (toSig₂ k t.1).1 = true := (hplus_eq₂ k t.1).symm.trans t.2
        exact (((P1.dec₁ k).stage6 (toSig₂ k t.1).1).tips (toSig₂ k t.1).2).trans
          ((((P1.dec₁ k).stage6 (toSig₂ k t.1).1).nostrict).trans
            ((subset_iUnion (fun jP : {j : (P1.dec₁ k).Stage5Idx // (P1.dec₁ k).isPlus5 j = true} =>
              ((P1.dec₁ k).stage6 jP.1).support) ⟨(toSig₂ k t.1).1, hs_pos⟩).trans subset_union_right))
      have hkeep := hT6₂_keep k
      rw [hstd_Φ k] at hkeep
      exact hkeep.filter_mono (nhdsSet_mono hsupp_sub)
    let G_ret := (P1.G7_pos k t_old).retag hGerm hΦ_germ
    have hDisj_grd : Disjoint (p1bStep3_height2Grope_guardSet G_ret (r_L k t_old)) Z_neg :=
      disjoint_iUnion_right.mpr fun a => (hNeg_grd a.1 a.2 k t_old).symm
    exact p1bStep3_outletHeight2Grope_thin_avoid_closed G_ret (r_L k t_old) (hrL0 k t_old) (hrL_lt1 k t_old)
      hZneg_cl hDisj_grd
  choose G7_pos₂ hPos_sub hPos_open_sub hPos_disj_Zneg using hPos_ex
  refine ⟨{
    T6₂ := T6₂
    dec₂ := dec₂
    collar_L_shrunk₂ := hColL₂
    G7_pos₂ := G7_pos₂
    G7_pos_pw_same := fun k t₁ t₂ hne =>
      (P1.G7_pos_pw_same k (fun h => hne (holdPlus_inj k h))).mono (hPos_sub k t₁) (hPos_sub k t₂)
    G7_pos_pw_cross := fun k l hne t₁ t₂ =>
      (P1.G7_pos_pw_cross k l hne (oldPlusOf k t₁) (oldPlusOf l t₂)).mono (hPos_sub k t₁) (hPos_sub l t₂)
    G7_pos_open_own := fun k t =>
      (hT6₂_base_eq₁ k).symm ▸ (P1.G7_pos_open_own k (oldPlusOf k t)).mono_left (hPos_open_sub k t)
    G7_pos_foreign_base := fun k t l hne =>
      (hT6₂_base_eq₁ l).symm ▸ (P1.G7_pos_foreign_base k (oldPlusOf k t) l hne).mono_left (hPos_sub k t)
    G7_pos_mixed := fun k t x hx => by
      rw [hT6₂_col_eq₁ k]
      exact P1.G7_pos_mixed k (oldPlusOf k t) x (hPos_sub k t hx)
    G7_neg := G7_neg
    G7_neg_fin_dp := hNeg_fin
    G7_neg_open_own := hNeg_open
    G7_neg_foreign_base := fun k t l hne => (hT6₂_base_eq₁ l).symm ▸ hNeg_for k t l hne.symm
    G7_neg_obs := hNeg_obs
    G7_neg_disj_G7_pos := fun k t l s =>
      (hPos_disj_Zneg l s).symm.mono_left
        (subset_iUnion (fun a : Σ k : OG.κ, {t : (T6₂ k).tower.Terminal // (dec₂ k).isPlusTerminal t = false} =>
          range (G7_neg a.1 a.2).disc.disc.core) ⟨k, t⟩)
    G7_neg_mixed := hNeg_mix }⟩

end Step2Bridge

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_sub1D_step2_of_embeddedP1_and_P2
