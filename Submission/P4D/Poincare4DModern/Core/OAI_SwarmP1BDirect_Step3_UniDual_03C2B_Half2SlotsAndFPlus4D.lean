import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C1B_RoomTMinus4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C2A_ShrinkBdyNormal4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 (Prop. 18.1 Step 3) — Part 3C2B:
# Global Half-2 Live Height-2 Dual Slots & Final Balanced `F7_pos` Caps
(`OAI_SwarmP1BDirect_Step3_UniDual_03C2B_Half2SlotsAndFPlus4D`)

Combines compiled `UniDual_03C1B_RoomTMinus4D`, `UniDual_03C2A_ShrinkBdyNormal4D`,
`UniDual_03B1_DualCoreRooms4D`, and `UniDual_P181_02B1_CollarRestoreAndPushContract4D` to execute
the entire Half-2 dual-slot + `(+)`-side contraction step for ANY `P2 : P1BStep3Prop181Step2Data`
and ANY slot budget `M_slots : P1BStep3UniDualMinusStage3Idx P2 → ℕ`:
1. **`P1BStep3UniDualHandleEnv`** & **`P1BStep3UniDualHandleSlot`**: per-handle live height-2
   dual slot packet with `.closedCarrier`, `.zCenter`, `.shrinkIntoBall`, and `.split` (on-demand
   `P1BStep3SurfaceDualSpheres` via `p1bStep3_p181_slot_split_surfaceDualSpheres`).
2. **`p1bStep3_uniDual_03C2B_build_half2_slots_and_Fplus`**: simultaneously constructs:
   - globally pairwise-disjoint open rooms `U_dual s ⊆ B_{3, 10}(anchor s.1)` avoiding
     `OG.obstacleWExt`, all foreign `baseCarrier`, and all `P2.G7_neg` cores;
   - `M_slots s` pairwise-disjoint live height-2 slots `slots s q` on every `(-)`-side Stage-3
     branch `s` (with injective `zCenter`, avoiding `h₃ ∪ r₃.axisCircles`, `baseCarrier \ r₃`,
     all `F7_pos`, and all `P2.G7_neg`);
   - final globally pairwise core-disjoint balanced `(+)`-side outlet disks `F7_pos k t⁺` at
     `(3, 10)` avoiding `OG.obstacleWExt`, `baseCarrier`, all `P2.G7_neg`, and all live slots!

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

/-! ## Section 1 — Terminal Bijection & Stage-3 Handle Helpers -/

section Stage3Helpers

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

private lemma uniDual_03C2B_isOpen_rem2 (C : HandleSites) : IsOpen (C.remainingPlane (closedDisk 2)) := by
  have heq : C.remainingPlane (closedDisk 2) = (⋃ p ∈ C.sites, p.parametrize '' closedDisk 2)ᶜ := by
    ext z; simp only [HandleSites.remainingPlane, mem_compl_iff, mem_iUnion, exists_prop]
  rw [heq]
  exact (C.finite.isCompact_biUnion fun p _ =>
    (isCompact_closedDisk (2 : ℝ)).image p.continuous_parametrize).isClosed.isOpen_compl

private lemma uniDual_03C2B_rem2_sub_chart (C : HandleSites) :
    C.remainingPlane (closedDisk 2) ⊆ C.planeChartSource := fun z hz => by
  rw [HandleSites.planeChartSource, C.remainingPlane_iff]
  intro p hp hmem
  exact C.remainingPlane_iff.mp hz p hp
    (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))

private lemma uniDual_03C2B_r3_sub_baseCarrier
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆ T6.baseCarrier := by
  have h1 : (dec.r₃ i₁ i₂).surface.image ⊆ T6.tower.support := by
    have h2 := (dec.r₃ i₁ i₂).body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.stage (dec.h₃ i₁ i₂))
    have h3 := h2.trans (Tower.child_subset (dec.h₂ i₁) i₂)
    have h4 := h3.trans (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset dec.h₁ i₁)
    exact congrArg Tower.support dec.eq₁ ▸ h4
  exact (image_mono (h1.trans subset_union_left)).trans subset_union_left

private lemma uniDual_03C2B_r3_sub_W
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    (dec.r₃ i₁ i₂).surface.image ⊆ T6.W := by
  have h1 : (dec.r₃ i₁ i₂).surface.image ⊆ T6.tower.support := by
    have h2 := (dec.r₃ i₁ i₂).body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.stage (dec.h₃ i₁ i₂))
    have h3 := h2.trans (Tower.child_subset (dec.h₂ i₁) i₂)
    have h4 := h3.trans (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset dec.h₁ i₁)
    exact congrArg Tower.support dec.eq₁ ▸ h4
  exact h1.trans (subset_union_left.trans T6.base_sub)

private lemma uniDual_03C2B_r3_axisCircles_props
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    let r₃ := dec.r₃ i₁ i₂
    let K_ax : Set M := T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.axisCircles)
    IsCompact K_ax ∧
    K_ax ⊆ T6.Φ '' r₃.surface.image ∧
    Disjoint K_ax (T6.Φ '' (dec.r₂ i₁).surface.image) ∧
    Disjoint K_ax (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support) := by
  intro r₃ K_ax
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have hi₂_ne : p1bStep3_dualStage2Outlet dec i₂ ≠ i₂ := p1bStep3_dualStage2Outlet_ne dec i₂
  have hr₃_W := uniDual_03C2B_r3_sub_W T6 dec i₁ i₂
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W :=
    dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hr₂_W : (dec.r₂ i₁).surface.image ⊆ T6.W := ((dec.r₂ i₁).body.trans (Tower.stage _)).trans hs₂
  have hh2d_W : (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ⊆ T6.W :=
    (Tower.child_subset (dec.h₂ i₁) _).trans hs₂
  have hax_sub_s : r₃.surface.sites.axisCircles ⊆ r₃.surface.sites.surface :=
    fun _ hx => (r₃.surface.sites.axisCircles_subset_interior hx).1
  have hax_sub_int : r₃.surface.parametrization '' r₃.surface.sites.axisCircles ⊆ (dec.h₂ i₁ i₂).interiorSupport := by
    rintro _ ⟨s, hs, rfl⟩
    have hsi : r₃.surface.parametrization s ∈ r₃.surface.interiorImage := by
      rw [r₃.surface.interiorImage_eq_image]; exact ⟨s, r₃.surface.sites.axisCircles_subset_interior hs, rfl⟩
    refine ⟨(dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body hsi.1), fun hb => ?_⟩
    rw [dec.eq₃ i₁ i₂, Tower.attachingBoundary] at hb; exact hsi.2 hb
  have hKax_cpt : IsCompact K_ax :=
    (r₃.surface.sites.isCompact_axisCircles.image_of_continuousOn
      (r₃.surface.continuousOn_parametrization.mono hax_sub_s)).image_of_continuousOn
      (T6.smooth.continuousOn.mono ((image_mono hax_sub_s).trans hr₃_W))
  refine ⟨hKax_cpt, image_mono (image_mono hax_sub_s), ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
    have hxy := T6.injective (hr₂_W hy) (hr₃_W (image_mono hax_sub_s hx)) hEq
    exact Set.disjoint_left.mp (ha₂.interior_disjoint i₂) (hax_sub_int hx) ((dec.r₂ i₁).body (hxy ▸ hy))
  · rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
    have hxy := T6.injective (hh2d_W hy) (hr₃_W (image_mono hax_sub_s hx)) hEq
    exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint hi₂_ne.symm) (hax_sub_int hx) (hxy ▸ hy)

/-- Map `t : P1BStep3P181H2TermIdx` on the dual `(+)`-side of `s` to its `(+)`-side terminal on `P2.T6₂ s.1`. -/
def uniDual_03C2B_termOf (P2 : P1BStep3Prop181Step2Data D H5)
    (s : P1BStep3UniDualMinusStage3Idx P2)
    (t : P1BStep3P181H2TermIdx (P2.dec₂ s.1) s.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ s.1) s.2.2.1)) :
    {u : (P2.T6₂ s.1).tower.Terminal // (P2.dec₂ s.1).isPlusTerminal u = true} :=
  let dec := P2.dec₂ s.1
  let i₂d := p1bStep3_dualStage2Outlet dec s.2.2.1
  ⟨dec.terminalToSigma.symm ⟨⟨s.2.1, i₂d, t.1, t.2.1, t.2.2.1⟩, t.2.2.2⟩, by
    change dec.isPlus2 (dec.terminalToSigma (dec.terminalToSigma.symm ⟨⟨s.2.1, i₂d, t.1, t.2.1, t.2.2.1⟩, t.2.2.2⟩)).1.2.1 = true
    rw [Equiv.apply_symm_apply]
    have hs : dec.isPlus2 s.2.2.1 = false := s.2.2.2
    dsimp only [i₂d, SixLevelTowerDecomp.isPlus2, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor] at hs ⊢
    cases h : s.2.2.1.1.2 <;> simp [h] at hs ⊢⟩

lemma uniDual_03C2B_plusTerm_of_termOf (P2 : P1BStep3Prop181Step2Data D H5)
    (s : P1BStep3UniDualMinusStage3Idx P2)
    (t : P1BStep3P181H2TermIdx (P2.dec₂ s.1) s.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ s.1) s.2.2.1)) :
    p1bStep3_uniDual_plusTerm_to_minusStage3 P2 s.1 (uniDual_03C2B_termOf P2 s t) = s := by
  rcases s with ⟨l, i₁, ⟨i₂, hi₂⟩⟩
  let dec := P2.dec₂ l
  let i₂d := p1bStep3_dualStage2Outlet dec i₂
  have hσ : dec.terminalToSigma (uniDual_03C2B_termOf P2 ⟨l, i₁, ⟨i₂, hi₂⟩⟩ t).1 =
      ⟨⟨i₁, i₂d, t.1, t.2.1, t.2.2.1⟩, t.2.2.2⟩ :=
    dec.terminalToSigma.apply_symm_apply _
  refine Sigma.ext rfl (heq_of_eq ?_)
  have h1 : (dec.terminalToSigma (uniDual_03C2B_termOf P2 ⟨l, i₁, ⟨i₂, hi₂⟩⟩ t).1).1.1 = i₁ :=
    congrArg (fun x => x.1.1) hσ
  refine Sigma.ext h1 ?_
  have haux : ∀ (σ' : Σ j : dec.Stage5Idx, (dec.stage6 j).Outlet)
      (h : σ' = ⟨⟨i₁, i₂d, t.1, t.2.1, t.2.2.1⟩, t.2.2.2⟩)
      (hp : dec.isPlus2 (p1bStep3_dualStage2Outlet dec σ'.1.2.1) = false),
      HEq (⟨p1bStep3_dualStage2Outlet dec σ'.1.2.1, hp⟩ : {j : (dec.r₂ σ'.1.1).Outlet // dec.isPlus2 j = false})
          (⟨i₂, hi₂⟩ : {j : (dec.r₂ i₁).Outlet // dec.isPlus2 j = false}) := by
    intro σ' h hp; subst h; exact heq_of_eq (Subtype.ext (p1bStep3_uniDual_dualStage2Outlet_invol dec i₂))
  exact haux _ hσ _

lemma uniDual_03C2B_termOf_inj (P2 : P1BStep3Prop181Step2Data D H5)
    (s : P1BStep3UniDualMinusStage3Idx P2) :
    Function.Injective (uniDual_03C2B_termOf P2 s) := by
  intro t₁ t₂ hEq
  have h1 := (P2.dec₂ s.1).terminalToSigma.symm.injective (congrArg Subtype.val hEq)
  rcases t₁ with ⟨a₁, b₁, c₁, o₁⟩; rcases t₂ with ⟨a₂, b₂, c₂, o₂⟩
  cases h1; rfl

/-- Inverse map sending any `(+)`-side terminal `(k, u)` to its `P1BStep3P181H2TermIdx` under `s(k, u)`. -/
def uniDual_03C2B_idxOf (P2 : P1BStep3Prop181Step2Data D H5)
    (k : OG.κ) (u : {u : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal u = true}) :
    P1BStep3P181H2TermIdx (P2.dec₂ (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k u).1)
      (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k u).2.1
      (p1bStep3_dualStage2Outlet (P2.dec₂ (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k u).1)
        (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k u).2.2.1) :=
  let dec := P2.dec₂ k
  let σ := dec.terminalToSigma u.1
  let hinv : σ.1.2.1 = p1bStep3_dualStage2Outlet dec (p1bStep3_dualStage2Outlet dec σ.1.2.1) :=
    (p1bStep3_uniDual_dualStage2Outlet_invol dec σ.1.2.1).symm
  hinv ▸ (⟨σ.1.2.2.1, σ.1.2.2.2.1, σ.1.2.2.2.2, σ.2⟩ : P1BStep3P181H2TermIdx dec σ.1.1 σ.1.2.1)

private lemma uniDual_03C2B_cast_term_mk {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) {i₂ i₂' : (dec.r₂ i₁).Outlet} (h : i₂ = i₂')
    (t : P1BStep3P181H2TermIdx dec i₁ i₂) :
    (⟨⟨i₁, i₂', (h ▸ t).1, (h ▸ t).2.1, (h ▸ t).2.2.1⟩, (h ▸ t).2.2.2⟩ :
      Σ j : dec.Stage5Idx, (dec.stage6 j).Outlet) =
    ⟨⟨i₁, i₂, t.1, t.2.1, t.2.2.1⟩, t.2.2.2⟩ := by
  subst h; rfl

lemma uniDual_03C2B_termOf_idxOf (P2 : P1BStep3Prop181Step2Data D H5)
    (k : OG.κ) (u : {u : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal u = true}) :
    uniDual_03C2B_termOf P2 (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k u) (uniDual_03C2B_idxOf P2 k u) = u := by
  apply Subtype.ext
  dsimp only [uniDual_03C2B_termOf, uniDual_03C2B_idxOf, p1bStep3_uniDual_plusTerm_to_minusStage3]
  rw [uniDual_03C2B_cast_term_mk (P2.dec₂ k) _ (p1bStep3_uniDual_dualStage2Outlet_invol (P2.dec₂ k) _).symm]
  exact (P2.dec₂ k).terminalToSigma.symm_apply_apply u.1

lemma uniDual_03C2B_termOf_bdy_germ (P2 : P1BStep3Prop181Step2Data D H5)
    (s : P1BStep3UniDualMinusStage3Idx P2)
    (t : P1BStep3P181H2TermIdx (P2.dec₂ s.1) s.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ s.1) s.2.2.1)) :
    let dec := P2.dec₂ s.1
    let i₂d := p1bStep3_dualStage2Outlet dec s.2.2.1
    SameBoundaryGerm
      ((P2.T6₂ s.1).tower.terminalBoundary (uniDual_03C2B_termOf P2 s t).1).chart
      ((dec.r₆ s.2.1 i₂d t.1 t.2.1 t.2.2.1).outletCircle t.2.2.2).chart := by
  intro dec i₂d
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ (P2.T6₂ s.1).admissible
  have ha₂ : (Tower.attach (dec.r₂ s.2.1) (dec.h₂ s.2.1)).Admissible := dec.eq₂ s.2.1 ▸ ha₁.sub s.2.1
  have ha₃ : (Tower.attach (dec.r₃ s.2.1 i₂d) (dec.h₃ s.2.1 i₂d)).Admissible := dec.eq₃ s.2.1 i₂d ▸ ha₂.sub i₂d
  have ha₄ : (Tower.attach (dec.r₄ s.2.1 i₂d t.1) (dec.h₄ s.2.1 i₂d t.1)).Admissible :=
    dec.eq₄ s.2.1 i₂d t.1 ▸ ha₃.sub t.1
  have ha₅ : (Tower.attach (dec.r₅ s.2.1 i₂d t.1 t.2.1) (dec.h₅ s.2.1 i₂d t.1 t.2.1)).Admissible :=
    dec.eq₅ s.2.1 i₂d t.1 t.2.1 ▸ ha₄.sub t.2.1
  have ha₆ : (Tower.attach (dec.r₆ s.2.1 i₂d t.1 t.2.1 t.2.2.1) (dec.h₆ s.2.1 i₂d t.1 t.2.1 t.2.2.1)).Admissible :=
    dec.eq₆ s.2.1 i₂d t.1 t.2.1 t.2.2.1 ▸ ha₅.sub t.2.2.1
  change SameBoundaryGerm
    ((P2.T6₂ s.1).tower.terminalBoundary (dec.terminalToSigma.symm ⟨⟨s.2.1, i₂d, t.1, t.2.1, t.2.2.1⟩, t.2.2.2⟩)).chart _
  rw [dec.terminalBoundary_symm ⟨s.2.1, i₂d, t.1, t.2.1, t.2.2.1⟩ t.2.2.2]
  exact ha₆.entry t.2.2.2

end Stage3Helpers

/-! ## Section 2 — Handle Dual Environment & Live Height-2 Dual Slots -/

section HandleSlots

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Per-handle geometric environment for live height-2 dual slots on `(T6, dec, i₁, i₂)` inside `U_dual`. -/
structure P1BStep3UniDualHandleEnv
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (U_dual : Set M) where
  K_avoid_tot : Set M
  K_body_avoid : Set M
  TM : P1BStep3UniDualRoomTMinusPkg T6 dec i₁ i₂ U_dual K_avoid_tot K_body_avoid
  hU_open : IsOpen U_dual
  hU_obs : Disjoint U_dual OG.obstacleWExt
  hr₃_W : (dec.r₃ i₁ i₂).surface.image ⊆ T6.W
  hBase_sub : T6.baseCarrier \ T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆
    K_avoid_tot ∪ (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪
      T6.Φ '' (dec.r₂ i₁).surface.image)
  hH3Ax_sub :
    (⋃ i₃ : (dec.r₃ i₁ i₂).Outlet, T6.Φ '' (dec.h₃ i₁ i₂ i₃).support) ∪
      T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.axisCircles) ⊆
      K_avoid_tot

/-- Live height-2 dual slot `(T_slot, D_slot)` attached to `env`, supporting `.shrinkIntoBall` and `.split`. -/
structure P1BStep3UniDualHandleSlot
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_dual : Set M} (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ U_dual) where
  α_slot : ℝ
  ρ_slot : ℝ
  hα_slot : |α_slot| ≤ 1 / 16
  hρ_slot0 : 0 < ρ_slot
  hρ_slot32 : ρ_slot ≤ 1 / 32
  b_slot : FramedDiskBoundary M OG.obstacleWExt
  T_slot : SmoothModelGrope4D b_slot 2
  D_slot : SmoothCap4D b_slot
  hT_UZ : T_slot.carrier ⊆ U_dual \ T6.baseCarrier
  hD_inj : Function.Injective D_slot.disc.framing
  hD_rng : Set.range D_slot.disc.framing ⊆ Set.range env.TM.D_ext.disc.framing
  hD_fr : ∀ p : StandardHandle,
    D_slot.disc.framing p = (env.TM.D_ext.subCap hα_slot hρ_slot0 hρ_slot32).disc.framing p
  hD_open_disj_T : Disjoint (D_slot.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) T_slot.carrier
  hT_open_disj_D : Disjoint T_slot.openCapsCarrier (Set.range D_slot.disc.framing)

def P1BStep3UniDualHandleSlot.closedCarrier
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_dual : Set M} {env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ U_dual}
    (S : P1BStep3UniDualHandleSlot env) : Set M :=
  S.T_slot.carrier ∪ Set.range S.D_slot.disc.framing

lemma P1BStep3UniDualHandleSlot.isCompact_closedCarrier
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_dual : Set M} {env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ U_dual}
    (S : P1BStep3UniDualHandleSlot env) : IsCompact S.closedCarrier := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  exact ((SmoothModelGrope4D.isCompact_bodyCarrier S.T_slot).union
    (SmoothModelGrope4D.isCompact_capsCarrier S.T_slot)).union
    (isCompact_range S.D_slot.disc.framing.continuous)

lemma P1BStep3UniDualHandleSlot.closedCarrier_sub_U
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_dual : Set M} {env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ U_dual}
    (S : P1BStep3UniDualHandleSlot env) : S.closedCarrier ⊆ U_dual :=
  union_subset (S.hT_UZ.trans sdiff_subset) (S.hD_rng.trans (env.TM.hDext_clean.trans (sdiff_subset.trans inter_subset_right)))

lemma P1BStep3UniDualHandleSlot.closedCarrier_disj_own_nonR3
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_dual : Set M} {env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ U_dual}
    (S : P1BStep3UniDualHandleSlot env) :
    Disjoint S.closedCarrier (T6.baseCarrier \ T6.Φ '' (dec.r₃ i₁ i₂).surface.image) := by
  refine Disjoint.union_left (Set.disjoint_left.mpr fun _ hx hB => (S.hT_UZ hx).2 hB.1) ?_
  rw [Set.disjoint_left]; intro y hy hB
  exact (env.TM.hDext_clean (S.hD_rng hy)).2 (Or.inl (env.hBase_sub hB))

lemma P1BStep3UniDualHandleSlot.closedCarrier_disj_h3_and_r3ax
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_dual : Set M} {env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ U_dual}
    (S : P1BStep3UniDualHandleSlot env) :
    Disjoint S.closedCarrier
      ((⋃ i₃ : (dec.r₃ i₁ i₂).Outlet, T6.Φ '' (dec.h₃ i₁ i₂ i₃).support) ∪
        T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.axisCircles)) := by
  refine Disjoint.union_left ?_ ?_
  · rw [Set.disjoint_left]; intro y hy hH
    refine (S.hT_UZ hy).2 ?_
    rcases hH with h3 | hax
    · rcases mem_iUnion.mp h3 with ⟨i₃, ⟨x, hx, rfl⟩⟩
      have hxT : x ∈ T6.tower.support := by
        rw [dec.eq₁]; refine Tower.child_subset _ i₁ ?_; rw [dec.eq₂ i₁]
        refine Tower.child_subset _ i₂ ?_; rw [dec.eq₃ i₁ i₂]; exact Tower.child_subset _ i₃ hx
      exact Or.inl ⟨x, Or.inl hxT, rfl⟩
    · exact uniDual_03C2B_r3_sub_baseCarrier T6 dec i₁ i₂
        ((uniDual_03C2B_r3_axisCircles_props T6 dec i₁ i₂).2.1 hax)
  · rw [Set.disjoint_left]; intro y hy hH
    exact (env.TM.hDext_clean (S.hD_rng hy)).2 (Or.inl (Or.inl (env.hH3Ax_sub hH)))

/-- Unique Stage-3 planar center `zCenter ∈ ℂ` where `S.D_slot.disc.core 0` meets `(dec.r₃ i₁ i₂).surface`. -/
def P1BStep3UniDualHandleSlot.zCenter
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_dual : Set M} {env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ U_dual}
    (S : P1BStep3UniDualHandleSlot env) : ℂ :=
  let u_c : Euc2 := extMeridHitPt env.TM.ε_ext env.TM.Λ_c env.TM.ρ_ext (Real.sin S.α_slot)
  if hu : ‖u_c‖ = 0 then 0 else
  have hdir : ‖‖u_c‖⁻¹ • u_c‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)), inv_mul_cancel₀ hu]
  (1 - env.TM.ρ_tor * (1 + env.TM.Λ_c * (1 - ‖u_c‖))) •
    (p1bStep3_pinchBridgeCircle env.TM.lam_tor (unitCircleEquivBoundaryS1_A9.symm
      ⟨‖u_c‖⁻¹ • u_c, mem_sphere_zero_iff_norm.mpr hdir⟩)).val

lemma P1BStep3UniDualHandleSlot.zCenter_props
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_dual : Set M} {env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ U_dual}
    (S : P1BStep3UniDualHandleSlot env) :
    S.zCenter ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2) ∧
    S.D_slot.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
      T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization ((dec.r₃ i₁ i₂).surface.sites.planeInclusion S.zCenter)) ∧
    (∀ w : ClosedD2, S.D_slot.disc.core w ∈ T6.Φ '' (dec.r₃ i₁ i₂).surface.image →
      w = ⟨0, mem_closedBall_self zero_le_one⟩) := by
  have hs0 : |Real.sin S.α_slot| ≤ 1 / 8 := (Real.abs_sin_le_abs.trans S.hα_slot).trans (by norm_num)
  obtain ⟨hu_lo, hu_hi, hhit_eq, hhit_uniq, _⟩ := env.TM.hDext_hits (Real.sin S.α_slot) hs0
  set u_c : Euc2 := extMeridHitPt env.TM.ε_ext env.TM.Λ_c env.TM.ρ_ext (Real.sin S.α_slot)
  have hu_pos : 0 < ‖u_c‖ := by linarith only [hu_lo, env.TM.hδB'4, env.TM.hδB8]
  have hcol := env.TM.hSB_collar_r3 u_c (by linarith only [hu_lo, env.TM.hδB'4]) hu_hi.le
  have hz_eq : S.zCenter =
      (1 - env.TM.ρ_tor * (1 + env.TM.Λ_c * (1 - ‖u_c‖))) •
        (p1bStep3_pinchBridgeCircle env.TM.lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u_c‖⁻¹ • u_c, mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne'])⟩)).val := by
    dsimp only [P1BStep3UniDualHandleSlot.zCenter]; rw [dite_eq_right hu_pos.ne']
  have hcore_eq : ∀ w : ClosedD2, S.D_slot.disc.core w =
      env.TM.D_ext.disc.framing (w, ⟨WithLp.toLp 2 ![0, Real.sin S.α_slot],
        mem_closedBall_zero_iff.mpr (uniDual_03C1B_norm_zero_s_le_one hs0)⟩) := fun w => by
    change S.D_slot.disc.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [S.hD_fr (w, ⟨0, mem_closedBall_self zero_le_one⟩),
      ← (env.TM.D_ext.subCap S.hα_slot S.hρ_slot0 S.hρ_slot32).disc.extMap_eq, ← env.TM.D_ext.disc.extMap_eq]
    apply congrArg env.TM.D_ext.disc.extMap
    ext i; fin_cases i <;> simp [handleToEuc4, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4]
  refine ⟨hz_eq ▸ hcol.2.1 hu_hi, ?_, fun w hw => ?_⟩
  · rw [hcore_eq, hhit_eq, hz_eq]; exact hcol.2.2
  · have hSB : env.TM.D_ext.disc.framing (w, ⟨WithLp.toLp 2 ![0, Real.sin S.α_slot],
        mem_closedBall_zero_iff.mpr (uniDual_03C1B_norm_zero_s_le_one hs0)⟩) ∈
        env.TM.S_B.toThickened.coreSurface :=
      env.TM.hDext_r3_to_SB _ (mem_range_self _) (hcore_eq w ▸ hw)
    exact (hhit_uniq w _ hSB rfl).1

/-- In-place normal thinning of a live slot `S` into any round planar guard ball `ball S.zCenter r_z` on `r₃`. -/
theorem P1BStep3UniDualHandleSlot.shrinkIntoBall
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_dual : Set M} {env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ U_dual}
    (S : P1BStep3UniDualHandleSlot env)
    {r_z : ℝ} (hrz0 : 0 < r_z)
    (hB_sub : closedBall S.zCenter r_z ⊆
      ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2)) :
    ∃ S' : P1BStep3UniDualHandleSlot env,
      S'.α_slot = S.α_slot ∧
      S'.closedCarrier ⊆ S.closedCarrier ∧
      Set.range S'.D_slot.disc.framing ∩ T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆
        T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization ''
          ((dec.r₃ i₁ i₂).surface.sites.planeInclusion '' ball S.zCenter r_z)) := by
  let S3 := (dec.r₃ i₁ i₂).surface
  have hB_src : ball S.zCenter r_z ⊆ S3.sites.planeChartSource := fun z hz =>
    uniDual_03C2B_rem2_sub_chart S3.sites (hB_sub (ball_subset_closedBall hz)).2
  have hUb_open : IsOpen (S3.sites.planeInclusion '' ball S.zCenter r_z) :=
    (S3.sites.diffeoOn_planeInclusion.mono hB_src).image isOpen_ball
  let K_rem : Set M := T6.Φ '' (S3.parametrization '' (S3.sites.surface \ S3.sites.planeInclusion '' ball S.zCenter r_z))
  have hKrem_cl : IsClosed K_rem :=
    ((S3.sites.isCompact_surface.diff hUb_open).image_of_continuousOn
      (S3.continuousOn_parametrization.mono sdiff_subset)).image_of_continuousOn
      (T6.smooth.continuousOn.mono ((image_mono sdiff_subset).trans env.hr₃_W)) |>.isClosed
  have hCore_V : Set.range S.D_slot.disc.core ⊆ K_remᶜ := by
    rintro _ ⟨w, rfl⟩ ⟨_, ⟨a, ⟨ha_s, ha_n⟩, rfl⟩, hEq⟩
    have hw0 := S.zCenter_props.2.2 w (hEq ▸ mem_image_of_mem _ (mem_image_of_mem _ ha_s))
    have hpt : S.D_slot.disc.core w = T6.Φ (S3.parametrization (S3.sites.planeInclusion S.zCenter)) := by
      rw [hw0]; exact S.zCenter_props.2.1
    have hz_s : S3.sites.planeInclusion S.zCenter ∈ S3.sites.surface :=
      (S3.sites.planeInclusion_mem_surface_iff (hB_src (mem_ball_self hrz0))).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp S.zCenter_props.1.1).le)
    have ha_eq := S3.embeddingOn_parametrization.injOn ha_s hz_s
      (T6.injective (env.hr₃_W (mem_image_of_mem _ ha_s)) (env.hr₃_W (mem_image_of_mem _ hz_s)) (hEq.trans hpt))
    exact ha_n ⟨S.zCenter, mem_ball_self hrz0, ha_eq.symm⟩
  obtain ⟨ρ', hρ'0, hρ'32, b', T', D', _, _, _, hT'_open, hT'_car, hD'_rngV, hD'_open, hD'_inj, hD'_fr⟩ :=
    p1bStep3_p181_slot_shrink_into_open env.TM.D_ext S.hα_slot S.hρ_slot0 S.hρ_slot32
      S.T_slot S.D_slot S.hD_inj S.hD_fr hKrem_cl.isOpen_compl hCore_V zero_lt_one
  let S' : P1BStep3UniDualHandleSlot env :=
    { α_slot := S.α_slot, ρ_slot := S.ρ_slot * ρ'
      hα_slot := S.hα_slot, hρ_slot0 := mul_pos S.hρ_slot0 hρ'0
      hρ_slot32 := by nlinarith only [S.hρ_slot0, S.hρ_slot32, hρ'0, hρ'32]
      b_slot := b', T_slot := T', D_slot := D'
      hT_UZ := hT'_car.trans S.hT_UZ
      hD_inj := hD'_inj
      hD_rng := (hD'_rngV.trans inter_subset_left).trans S.hD_rng
      hD_fr := hD'_fr
      hD_open_disj_T := S.hD_open_disj_T.mono hD'_open hT'_car
      hT_open_disj_D := S.hT_open_disj_D.mono hT'_open (hD'_rngV.trans inter_subset_left) }
  refine ⟨S', rfl, union_subset_union hT'_car (hD'_rngV.trans inter_subset_left), ?_⟩
  rintro y ⟨hyD, ⟨_, ⟨a, ha_s, rfl⟩, rfl⟩⟩
  by_contra hnot
  exact (hD'_rngV hyD).2 ⟨S3.parametrization a, ⟨a, ⟨ha_s, fun ha_b =>
    hnot ⟨S3.parametrization a, ⟨a, ha_b, rfl⟩, rfl⟩⟩, rfl⟩, rfl⟩

/-- On-demand splitting of one live slot `S` into `N` balanced `P1BStep3SurfaceDualSpheres` avoiding closed `K_avoid`. -/
theorem P1BStep3UniDualHandleSlot.split
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_dual : Set M} {env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ U_dual}
    (S : P1BStep3UniDualHandleSlot env)
    {K_avoid : Set M} (hKavoid_cl : IsClosed K_avoid) (hS_disj : Disjoint S.closedCarrier K_avoid)
    (N : ℕ) :
    Nonempty (P1BStep3SurfaceDualSpheres P.orient OG.obstacleWExt (dec.r₃ i₁ i₂).surface T6.Φ U_dual K_avoid N) :=
  p1bStep3_p181_slot_split_surfaceDualSpheres T6 (dec.r₃ i₁ i₂).surface env.hr₃_W
    env.hU_open env.hU_obs hKavoid_cl env.TM.S₂' env.TM.j' env.TM.S_B
    env.TM.hε0 env.TM.hρext0 env.TM.hρext32 env.TM.hΛc0 env.TM.hδB8 env.TM.hδB'4
    env.TM.hlam0 env.TM.hlam1.le env.TM.D_ext env.TM.hDext_r3_to_SB env.TM.hDext_formula
    env.TM.hDext_hits env.TM.hSB_collar_r3 env.TM.huInv_open env.TM.hOff_core
    S.hα_slot S.hρ_slot0 S.hρ_slot32 S.T_slot S.D_slot S.hD_inj S.hD_rng S.hD_fr
    S.hD_open_disj_T S.hT_open_disj_D
    (fun _ hy => ⟨(S.hT_UZ hy).1, fun hbad => hbad.elim
      (Set.disjoint_left.mp hS_disj (Or.inl hy))
      (fun hr3 => (S.hT_UZ hy).2 (uniDual_03C2B_r3_sub_baseCarrier T6 dec i₁ i₂ hr3))⟩)
    (fun _ hy => ⟨S.closedCarrier_sub_U (Or.inr hy), Set.disjoint_left.mp hS_disj (Or.inr hy)⟩) N

end HandleSlots

/-! ## Section 3 — Global Half-2 Clamped Rooms, Live Slots & Final `F7_pos` -/

section GlobalHalf2Slots

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Global Half-2 package: pairwise-disjoint open rooms `U_dual s ⊆ B_{3, 10}`, live height-2 dual
slots `slots s q` on every `(-)`-side Stage-3 handle, and final balanced `(+)`-side caps `F7_pos`. -/
structure P1BStep3UniDualHalf2SlotsPkg
    (P2 : P1BStep3Prop181Step2Data D H5)
    (M_slots : P1BStep3UniDualMinusStage3Idx P2 → ℕ) where
  U_dual : P1BStep3UniDualMinusStage3Idx P2 → Set M
  U_dual_open : ∀ s, IsOpen (U_dual s)
  U_dual_obs : ∀ s, Disjoint (U_dual s) OG.obstacleWExt
  U_dual_foreign_base : ∀ s m, s.1 ≠ m → Disjoint (U_dual s) (P2.T6₂ m).baseCarrier
  U_dual_neg : ∀ s m u, Disjoint (U_dual s) (Set.range (P2.G7_neg m u).disc.disc.core)
  U_dual_pw : Pairwise fun s₁ s₂ => Disjoint (U_dual s₁) (U_dual s₂)
  U_dual_mixed : ∀ s x, x ∈ U_dual s →
    P1BStep3MixedChain r ε 3 10 x ((P2.T6₂ s.1).collar.collarMap p1bStep3_t6_anchorCollarPt)
  env : ∀ s, P1BStep3UniDualHandleEnv (P2.T6₂ s.1) (P2.dec₂ s.1) s.2.1 s.2.2.1 (U_dual s)
  slots : ∀ s, Fin (M_slots s) → P1BStep3UniDualHandleSlot (env s)
  slots_pw_same : ∀ s, Pairwise fun q₁ q₂ => Disjoint (slots s q₁).closedCarrier (slots s q₂).closedCarrier
  slots_z_inj : ∀ s, Function.Injective fun q => (slots s q).zCenter
  F7_pos : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}),
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1)
  F7_pos_fin_dp : ∀ k t,
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (F7_pos k t).disc.disc.core p.1 = (F7_pos k t).disc.disc.core p.2}.Finite
  F7_pos_open_own : ∀ k t (u : Euc2), ‖u‖ < 1 →
    (F7_pos k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ k).baseCarrier
  F7_pos_foreign_base : ∀ k t l, k ≠ l → Disjoint (Set.range (F7_pos k t).disc.disc.core) (P2.T6₂ l).baseCarrier
  F7_pos_obs : ∀ k t, Disjoint (Set.range (F7_pos k t).disc.disc.core) OG.obstacleWExt
  F7_pos_pw_same : ∀ k, Pairwise fun t₁ t₂ =>
    Disjoint (Set.range (F7_pos k t₁).disc.disc.core) (Set.range (F7_pos k t₂).disc.disc.core)
  F7_pos_pw_cross : ∀ k l, k ≠ l → ∀ t₁ t₂,
    Disjoint (Set.range (F7_pos k t₁).disc.disc.core) (Set.range (F7_pos l t₂).disc.disc.core)
  F7_pos_disj_neg : ∀ k t l u,
    Disjoint (Set.range (F7_pos k t).disc.disc.core) (Set.range (P2.G7_neg l u).disc.disc.core)
  F7_pos_disj_slots : ∀ k t s q,
    Disjoint (Set.range (F7_pos k t).disc.disc.core) (slots s q).closedCarrier
  F7_pos_sub_Udual : ∀ k t,
    Set.range (F7_pos k t).disc.disc.core ⊆ U_dual (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t)
  F7_pos_mixed : ∀ k t x, x ∈ Set.range (F7_pos k t).disc.disc.core →
    P1BStep3MixedChain r ε 3 10 x ((P2.T6₂ k).collar.collarMap p1bStep3_t6_anchorCollarPt)

set_option maxHeartbeats 3200000 in
private theorem uniDual_03C2B_build_per_handle
    (P2 : P1BStep3Prop181Step2Data D H5)
    (s : P1BStep3UniDualMinusStage3Idx P2)
    (U_room : Set M) (hU_open : IsOpen U_room) (hU_obs : Disjoint U_room OG.obstacleWExt)
    (hU_core : p1bStep3_uniDual_dualCoreCompact P2 s ⊆ U_room)
    (G_sh : ∀ t : P1BStep3P181H2TermIdx (P2.dec₂ s.1) s.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ s.1) s.2.2.1),
      P1BStep3OutletHeight2Grope P.orient OG.obstacleWExt
        ((P2.T6₂ s.1).tower.terminalBoundary (uniDual_03C2B_termOf P2 s t).1) (P2.T6₂ s.1).Φ)
    (hGsh_sub_U : ∀ t, (G_sh t).grope.carrier ⊆ U_room)
    (hGsh_open_own : ∀ t, Disjoint ((G_sh t).grope.carrier \ Set.range (G_sh t).b.map) (P2.T6₂ s.1).baseCarrier)
    (hGsh_pw : Pairwise fun t₁ t₂ => Disjoint (G_sh t₁).grope.carrier (G_sh t₂).grope.carrier)
    (hGsh_bdy_other : ∀ t,
      let dec := P2.dec₂ s.1; let i₁ := s.2.1; let i₂ := s.2.2.1; let i₂d := p1bStep3_dualStage2Outlet dec i₂
      Disjoint (Set.range (G_sh t).b.map)
        ((P2.T6₂ s.1).Φ '' ((dec.r₂ i₁).surface.image ∪ (dec.r₃ i₁ i₂).surface.image ∪
          ((dec.r₃ i₁ i₂d).surface.image ∪ (dec.r₄ i₁ i₂d t.1).surface.image ∪
           (dec.r₅ i₁ i₂d t.1 t.2.1).surface.image ∪
           (⋃ i₃' : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}, (dec.h₃ i₁ i₂d i₃'.1).support) ∪
           (⋃ i₄' : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}, (dec.h₄ i₁ i₂d t.1 i₄'.1).support) ∪
           (⋃ i₅' : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1},
             (dec.h₅ i₁ i₂d t.1 t.2.1 i₅'.1).support)))))
    (M_s : ℕ) :
    let T6 := P2.T6₂ s.1; let dec := P2.dec₂ s.1; let i₁ := s.2.1; let i₂ := s.2.2.1
    let i₂d := p1bStep3_dualStage2Outlet dec i₂
    ∃ (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ U_room)
      (slots : Fin M_s → P1BStep3UniDualHandleSlot env)
      (F_pos : ∀ t : P1BStep3P181H2TermIdx dec i₁ i₂d,
        SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          (T6.tower.terminalBoundary (uniDual_03C2B_termOf P2 s t).1) T6.Φ
          (T6.D_o (uniDual_03C2B_termOf P2 s t).1) (T6.U_mod (uniDual_03C2B_termOf P2 s t).1)),
      Pairwise (fun q₁ q₂ => Disjoint (slots q₁).closedCarrier (slots q₂).closedCarrier) ∧
      Function.Injective (fun q => (slots q).zCenter) ∧
      (∀ t, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        (F_pos t).disc.disc.core p.1 = (F_pos t).disc.disc.core p.2}.Finite) ∧
      (∀ t (u : Euc2), ‖u‖ < 1 → (F_pos t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ T6.baseCarrier) ∧
      (∀ t, Set.range (F_pos t).disc.disc.core ⊆ U_room) ∧
      (∀ t q, Disjoint (Set.range (F_pos t).disc.disc.core) (slots q).closedCarrier) ∧
      Pairwise (fun t₁ t₂ => Disjoint (Set.range (F_pos t₁).disc.disc.core) (Set.range (F_pos t₂).disc.disc.core)) := by
  classical
  let T6 := P2.T6₂ s.1; let dec := P2.dec₂ s.1; let i₁ := s.2.1; let i₂ := s.2.2.1
  let i₂d := p1bStep3_dualStage2Outlet dec i₂
  let Idx := P1BStep3P181H2TermIdx dec i₁ i₂d
  have : Finite (dec.r₃ i₁ i₂d).Outlet := inferInstance
  have : ∀ i₃, Finite (dec.r₄ i₁ i₂d i₃).Outlet := fun _ => inferInstance
  have : ∀ i₃ i₄, Finite (dec.r₅ i₁ i₂d i₃ i₄).Outlet := fun _ _ => inferInstance
  have : ∀ i₃ i₄ i₅, Finite (dec.r₆ i₁ i₂d i₃ i₄ i₅).Outlet := fun _ _ _ => inferInstance
  have : Finite Idx := inferInstance
  let _instF : Fintype Idx := Fintype.ofFinite Idx
  have hT6base_cl : IsClosed T6.baseCarrier := T6.isCompact_baseCarrier.isClosed
  have hr₃_W : (dec.r₃ i₁ i₂).surface.image ⊆ T6.W := uniDual_03C2B_r3_sub_W T6 dec i₁ i₂
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W :=
    dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hr₂_W : (dec.r₂ i₁).surface.image ⊆ T6.W := ((dec.r₂ i₁).body.trans (Tower.stage _)).trans hs₂
  have hh2d_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := (Tower.child_subset (dec.h₂ i₁) i₂d).trans hs₂
  -- `K_ext := uniDual_baseRest ∪ Φ '' r₃.axisCircles`, `K_self := ∅`:
  obtain ⟨hKrest_cl, hKrest_tor, hKrest_h2d, hBase_part⟩ :=
    uniDual_baseRest_props T6 dec i₁ i₂ (P2.collar_L_shrunk₂ s.1 dec i₁)
  obtain ⟨hKax_cpt, hKax_r3, hKax_r2, hKax_h2d⟩ := uniDual_03C2B_r3_axisCircles_props T6 dec i₁ i₂
  let K_ax : Set M := T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.axisCircles)
  let K_ext : Set M := uniDual_baseRest T6 dec i₁ i₂ ∪ K_ax
  have hKext_cl : IsClosed K_ext := hKrest_cl.union hKax_cpt.isClosed
  have hKext_tor : Disjoint (K_ext ∪ ∅)
      (T6.Φ '' ((dec.r₂ i₁).surface.chart ''
        (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ)))) := by
    rw [union_empty]
    refine Disjoint.union_left hKrest_tor (hKax_r2.mono_right (image_mono ?_))
    rintro _ ⟨⟨p, w⟩, ⟨⟨t_p, ht, rfl⟩, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨_, (dec.r₂ i₁).surface.sites.torus_mem_surface i₂.1.1.2 t_p ht, rfl⟩
  have hKext_h2d : Disjoint (K_ext ∪ ∅) (T6.Φ '' (dec.h₂ i₁ i₂d).support) := by
    rw [union_empty]; exact Disjoint.union_left hKrest_h2d hKax_h2d
  -- Pairwise-disjoint compact-closure open `W_t t ⊇ (G_sh t).grope.carrier` avoiding `S_other t`!
  let S_other (t : Idx) : Set M :=
    T6.Φ '' ((dec.r₂ i₁).surface.image ∪ (dec.r₃ i₁ i₂).surface.image ∪
      ((dec.r₃ i₁ i₂d).surface.image ∪ (dec.r₄ i₁ i₂d t.1).surface.image ∪
       (dec.r₅ i₁ i₂d t.1 t.2.1).surface.image ∪
       (⋃ i₃' : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}, (dec.h₃ i₁ i₂d i₃'.1).support) ∪
       (⋃ i₄' : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}, (dec.h₄ i₁ i₂d t.1 i₄'.1).support) ∪
       (⋃ i₅' : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1},
         (dec.h₅ i₁ i₂d t.1 t.2.1 i₅'.1).support)))
  have hSother_sub_base : ∀ t, S_other t ⊆ T6.baseCarrier := fun t => by
    have h1sub : (dec.h₁ i₁).support ⊆ T6.tower.support :=
      congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁
    have h2sub : (dec.h₂ i₁ i₂d).support ⊆ T6.tower.support :=
      (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset (dec.h₂ i₁) i₂d).trans h1sub
    have h3sub : (dec.r₃ i₁ i₂d).surface.image ⊆ (dec.h₂ i₁ i₂d).support :=
      (dec.r₃ i₁ i₂d).body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂d) ▸ Tower.stage _)
    have hh3_sub (j₃) : (dec.h₃ i₁ i₂d j₃).support ⊆ (dec.h₂ i₁ i₂d).support :=
      congrArg Tower.support (dec.eq₃ i₁ i₂d) ▸ Tower.child_subset _ j₃
    have h4sub : (dec.r₄ i₁ i₂d t.1).surface.image ⊆ (dec.h₂ i₁ i₂d).support :=
      ((dec.r₄ i₁ i₂d t.1).body.trans (congrArg Tower.support (dec.eq₄ i₁ i₂d t.1) ▸ Tower.stage _)).trans (hh3_sub t.1)
    have hh4_sub (j₄) : (dec.h₄ i₁ i₂d t.1 j₄).support ⊆ (dec.h₂ i₁ i₂d).support :=
      (congrArg Tower.support (dec.eq₄ i₁ i₂d t.1) ▸ Tower.child_subset _ j₄).trans (hh3_sub t.1)
    have h5sub : (dec.r₅ i₁ i₂d t.1 t.2.1).surface.image ⊆ (dec.h₂ i₁ i₂d).support :=
      ((dec.r₅ i₁ i₂d t.1 t.2.1).body.trans (congrArg Tower.support (dec.eq₅ i₁ i₂d t.1 t.2.1) ▸ Tower.stage _)).trans (hh4_sub t.2.1)
    have hh5_sub (j₅) : (dec.h₅ i₁ i₂d t.1 t.2.1 j₅).support ⊆ (dec.h₂ i₁ i₂d).support :=
      (congrArg Tower.support (dec.eq₅ i₁ i₂d t.1 t.2.1) ▸ Tower.child_subset _ j₅).trans (hh4_sub t.2.1)
    have hr2_sub : (dec.r₂ i₁).surface.image ⊆ T6.tower.support :=
      ((dec.r₂ i₁).body.trans (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.stage _)).trans h1sub
    have hr3_sub : (dec.r₃ i₁ i₂).surface.image ⊆ T6.tower.support :=
      (((dec.r₃ i₁ i₂).body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.stage _)).trans
        (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ i₂)).trans h1sub
    refine (image_mono (union_subset (union_subset hr2_sub hr3_sub) ?_)).trans
      ((image_mono subset_union_left).trans subset_union_left)
    refine (union_subset (union_subset (union_subset (union_subset (union_subset h3sub h4sub) h5sub)
      (iUnion_subset fun (j₃ : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}) => hh3_sub j₃.1))
      (iUnion_subset fun (j₄ : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}) => hh4_sub j₄.1))
      (iUnion_subset fun (j₅ : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1}) => hh5_sub j₅.1)).trans h2sub
  have hSother_cl : ∀ t, IsClosed (S_other t) := fun t => by
    have h2W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := hh2d_W
    have hh3_sub (j₃) : (dec.h₃ i₁ i₂d j₃).support ⊆ (dec.h₂ i₁ i₂d).support := dec.eq₃ i₁ i₂d ▸ Tower.child_subset _ j₃
    have hh4_sub (j₄) : (dec.h₄ i₁ i₂d t.1 j₄).support ⊆ (dec.h₂ i₁ i₂d).support :=
      (dec.eq₄ i₁ i₂d t.1 ▸ Tower.child_subset _ j₄).trans (hh3_sub t.1)
    have hh5_sub (j₅) : (dec.h₅ i₁ i₂d t.1 t.2.1 j₅).support ⊆ (dec.h₂ i₁ i₂d).support :=
      (dec.eq₅ i₁ i₂d t.1 t.2.1 ▸ Tower.child_subset _ j₅).trans (hh4_sub t.2.1)
    have hK_cpt : IsCompact ((dec.r₂ i₁).surface.image ∪ (dec.r₃ i₁ i₂).surface.image ∪
        ((dec.r₃ i₁ i₂d).surface.image ∪ (dec.r₄ i₁ i₂d t.1).surface.image ∪
         (dec.r₅ i₁ i₂d t.1 t.2.1).surface.image ∪
         (⋃ i₃' : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}, (dec.h₃ i₁ i₂d i₃'.1).support) ∪
         (⋃ i₄' : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}, (dec.h₄ i₁ i₂d t.1 i₄'.1).support) ∪
         (⋃ i₅' : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1},
           (dec.h₅ i₁ i₂d t.1 t.2.1 i₅'.1).support))) :=
      ((dec.r₂ i₁).surface.isCompact_image.union (dec.r₃ i₁ i₂).surface.isCompact_image).union
        ((((((dec.r₃ i₁ i₂d).surface.isCompact_image.union (dec.r₄ i₁ i₂d t.1).surface.isCompact_image).union
          (dec.r₅ i₁ i₂d t.1 t.2.1).surface.isCompact_image).union
          (isCompact_iUnion fun (j₃ : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}) => (dec.h₃ i₁ i₂d j₃.1).compact_support)).union
          (isCompact_iUnion fun (j₄ : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}) => (dec.h₄ i₁ i₂d t.1 j₄.1).compact_support)).union
          (isCompact_iUnion fun (j₅ : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1}) => (dec.h₅ i₁ i₂d t.1 t.2.1 j₅.1).compact_support))
    have hK_W : ((dec.r₂ i₁).surface.image ∪ (dec.r₃ i₁ i₂).surface.image ∪
        ((dec.r₃ i₁ i₂d).surface.image ∪ (dec.r₄ i₁ i₂d t.1).surface.image ∪
         (dec.r₅ i₁ i₂d t.1 t.2.1).surface.image ∪
         (⋃ i₃' : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}, (dec.h₃ i₁ i₂d i₃'.1).support) ∪
         (⋃ i₄' : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}, (dec.h₄ i₁ i₂d t.1 i₄'.1).support) ∪
         (⋃ i₅' : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1},
           (dec.h₅ i₁ i₂d t.1 t.2.1 i₅'.1).support))) ⊆ T6.W :=
      union_subset (union_subset hr₂_W hr₃_W)
        ((union_subset (union_subset (union_subset (union_subset (union_subset
          ((dec.r₃ i₁ i₂d).body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂d) ▸ Tower.stage _))
          (((dec.r₄ i₁ i₂d t.1).body.trans (congrArg Tower.support (dec.eq₄ i₁ i₂d t.1) ▸ Tower.stage _)).trans (hh3_sub t.1)))
          (((dec.r₅ i₁ i₂d t.1 t.2.1).body.trans (congrArg Tower.support (dec.eq₅ i₁ i₂d t.1 t.2.1) ▸ Tower.stage _)).trans (hh4_sub t.2.1)))
          (iUnion_subset fun (j₃ : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}) => hh3_sub j₃.1))
          (iUnion_subset fun (j₄ : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}) => hh4_sub j₄.1))
          (iUnion_subset fun (j₅ : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1}) => hh5_sub j₅.1)).trans h2W)
    exact (hK_cpt.image_of_continuousOn (T6.smooth.continuousOn.mono hK_W)).isClosed
  have hGsh_cpt : ∀ t : Idx, IsCompact (G_sh t).grope.carrier := fun t =>
    (SmoothModelGrope4D.isCompact_bodyCarrier (G_sh t).grope).union
      (SmoothModelGrope4D.isCompact_capsCarrier (G_sh t).grope)
  have hGsh_disj_Sother : ∀ t : Idx, Disjoint (G_sh t).grope.carrier (S_other t) := fun t => by
    rw [Set.disjoint_left]; intro y hy hSo
    by_cases hyb : y ∈ Set.range (G_sh t).b.map
    · exact Set.disjoint_left.mp (hGsh_bdy_other t) hyb hSo
    · exact Set.disjoint_left.mp (hGsh_open_own t) ⟨hy, hyb⟩ (hSother_sub_base t hSo)
  obtain ⟨W₀, hW₀_o, hGsh_W₀, hW₀_pw⟩ :=
    p1bStep3_lf_compact_disjoint_open_nbhds (fun t : Idx => (G_sh t).grope.carrier)
      hGsh_cpt hGsh_pw (locallyFinite_of_finite _)
  have hWt_ex : ∀ t : Idx, ∃ W_t : Set M, IsOpen W_t ∧ (G_sh t).grope.carrier ⊆ W_t ∧
      closure W_t ⊆ W₀ t ∩ U_room ∩ (S_other t)ᶜ := fun t => by
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    obtain ⟨W_t, hWt_o, hsub, hcl, _⟩ := exists_open_between_and_isCompact_closure (hGsh_cpt t)
      (((hW₀_o t).inter hU_open).inter (hSother_cl t).isOpen_compl)
      (fun y hy => ⟨⟨hGsh_W₀ t hy, hGsh_sub_U t hy⟩, Set.disjoint_left.mp (hGsh_disj_Sother t) hy⟩)
    exact ⟨W_t, hWt_o, hsub, hcl⟩
  choose W_t hWt_o hGsh_Wt hWt_cl using hWt_ex
  let V_out (t : Idx) : Set M := W_t t ∩ (U_room \ (K_ext ∪ T6.baseCarrier))
  have hVout_o : ∀ t, IsOpen (V_out t) := fun t =>
    (hWt_o t).inter (hU_open.sdiff (hKext_cl.union hT6base_cl))
  have hCaps_disj_base : ∀ t : Idx, Disjoint (G_sh t).grope.capsCarrier T6.baseCarrier := fun t =>
    Set.disjoint_left.mpr fun _ hyC hB => Set.disjoint_left.mp (hGsh_open_own t)
      ⟨Or.inr hyC, Set.disjoint_left.mp (p1bStep3_p181_height2_capsCarrier_disj_bdy (G_sh t).grope) hyC⟩ hB
  have hOpen_sub_caps : ∀ t : Idx, (G_sh t).grope.openCapsCarrier ⊆ (G_sh t).grope.capsCarrier := fun t =>
    union_subset_union
      (iUnion_mono fun j => union_subset_union (iUnion_mono fun l => image_subset_range _ _) (iUnion_mono fun l => image_subset_range _ _))
      (iUnion_mono fun j => union_subset_union (iUnion_mono fun l => image_subset_range _ _) (iUnion_mono fun l => image_subset_range _ _))
  have hh1_T : (dec.h₁ i₁).support ⊆ T6.tower.support :=
    congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁
  have hKext_sub_base : K_ext ⊆ T6.baseCarrier := by
    refine union_subset (union_subset (union_subset
      (fun _ ⟨x, hx, h⟩ => Or.inl ⟨x, Or.inr hx, h⟩)
      subset_union_right) ?_) (hKax_r3.trans (uniDual_03C2B_r3_sub_baseCarrier T6 dec i₁ i₂))
    rintro _ ⟨x, hx, rfl⟩
    refine Or.inl ⟨x, Or.inl ?_, rfl⟩
    rcases hx with ((h1 | h2) | h3) | h4
    · exact (congrArg Tower.support dec.eq₁ ▸ Tower.stage dec.h₁) h1
    · rcases mem_iUnion₂.mp h2 with ⟨i₁', _, hi⟩
      exact (congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁') hi
    · rcases mem_iUnion₂.mp h3 with ⟨i₂', _, hi⟩
      exact hh1_T ((congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset (dec.h₂ i₁) i₂') hi)
    · rcases mem_iUnion.mp h4 with ⟨i₃, hi⟩
      exact hh1_T ((congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset (dec.h₂ i₁) i₂)
        ((congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.child_subset (dec.h₃ i₁ i₂) i₃) hi))
  have hh2d_sub_base : T6.Φ '' (dec.h₂ i₁ i₂d).support ⊆ T6.baseCarrier := by
    rintro _ ⟨x, hx, rfl⟩
    exact Or.inl ⟨x, Or.inl (hh1_T ((congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset (dec.h₂ i₁) i₂d) hx)), rfl⟩
  have hr2_sub_base : T6.Φ '' (dec.r₂ i₁).surface.image ⊆ T6.baseCarrier := by
    rintro _ ⟨x, hx, rfl⟩
    exact Or.inl ⟨x, Or.inl (hh1_T ((dec.r₂ i₁).body.trans (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.stage _) hx)), rfl⟩
  -- Step 1: Build `P5` (`03C1A`) and `TM` (`03C1B`) inside `U_room`!
  obtain ⟨P5⟩ := p1bStep3_uniDual_03C1A_build_roomStep5 T6 dec i₁ i₂
    hU_open (fun y hy => hU_core (by rcases hy with ⟨x, hx, rfl⟩; exact ⟨x, Or.inl (Or.inl hx), rfl⟩))
    (fun y hy => hU_core (by rcases hy with ⟨x, hx, rfl⟩; exact ⟨x, Or.inl (Or.inr hx), rfl⟩))
    (fun y hy => hU_core (by rcases hy with ⟨x, hx, rfl⟩; exact ⟨x, Or.inr hx, rfl⟩))
    hKext_cl isClosed_empty hKext_tor hKext_h2d
    (fun t => (G_sh t).grope)
    (fun t => ((G_sh t).collar.symm).trans ((uniDual_03C2B_termOf_bdy_germ P2 s t).fun_comp T6.Φ))
    V_out hVout_o
    (fun t => union_subset (inter_subset_right.trans sdiff_subset)
      (((hOpen_sub_caps t).trans subset_union_right).trans (hGsh_sub_U t)))
    (fun t => hU_obs.mono_left (inter_subset_right.trans sdiff_subset))
    (fun t => by rw [union_empty]; exact Set.disjoint_left.mpr fun _ hV hK => hV.2.2 (Or.inl hK))
    (fun t => Set.disjoint_left.mpr fun _ hV hh => hV.2.2 (Or.inr (hh2d_sub_base hh)))
    (fun t y hy => ⟨hGsh_Wt t (Or.inl hy.1), hGsh_sub_U t (Or.inl hy.1), fun hbad =>
      hbad.elim (fun hKe => Set.disjoint_left.mp (hGsh_open_own t) ⟨Or.inl hy.1, hy.2⟩ (hKext_sub_base hKe))
        (Set.disjoint_left.mp (hGsh_open_own t) ⟨Or.inl hy.1, hy.2⟩)⟩)
    (fun t => by
      rw [union_empty]
      exact Disjoint.union_right
        ((hCaps_disj_base t).mono (hOpen_sub_caps t) hKext_sub_base)
        ((hCaps_disj_base t).mono (hOpen_sub_caps t) hh2d_sub_base))
    (fun t₁ t₂ hne => (hW₀_pw hne).mono
      (union_subset (inter_subset_left.trans ((subset_closure.trans (hWt_cl t₁)).trans (inter_subset_left.trans inter_subset_left)))
        (hGsh_W₀ t₁))
      (union_subset (inter_subset_left.trans ((subset_closure.trans (hWt_cl t₂)).trans (inter_subset_left.trans inter_subset_left)))
        (hGsh_W₀ t₂)))
    (fun t => Set.disjoint_left.mpr fun y hy hsub =>
      (hWt_cl t (closure_mono (union_subset inter_subset_left
        (((hOpen_sub_caps t).trans subset_union_right).trans (hGsh_Wt t))) hy)).2
        (by rcases hsub with ⟨x, hx, rfl⟩; exact ⟨x, Or.inr hx, rfl⟩))
    (fun t => (hGsh_disj_Sother t).mono
      ((p1bStep3_p181_grope2_horizSlice_subset_bodyCarrier (G_sh t).grope).trans subset_union_left)
      (image_mono subset_union_right))
    (fun t => Set.disjoint_left.mpr fun y hy hr2 =>
      (hWt_cl t (subset_closure ((union_subset inter_subset_left
        (((hOpen_sub_caps t).trans subset_union_right).trans (hGsh_Wt t))) hy))).2
        (by rcases hr2 with ⟨x, hx, rfl⟩; exact ⟨x, Or.inl (Or.inl hx), rfl⟩))
    (fun t => Set.disjoint_left.mpr fun y hy hr3 =>
      (hWt_cl t (subset_closure ((union_subset inter_subset_left
        (((hOpen_sub_caps t).trans subset_union_right).trans (hGsh_Wt t))) hy))).2
        (by rcases hr3 with ⟨x, hx, rfl⟩; exact ⟨x, Or.inl (Or.inr hx), rfl⟩))
    (fun t => (hGsh_disj_Sother t).mono
      ((p1bStep3_p181_grope2_horizSlice_subset_bodyCarrier (G_sh t).grope).trans subset_union_left)
      (image_mono (subset_union_left.trans subset_union_left)))
    (fun t => (hCaps_disj_base t).mono_right hr2_sub_base)
    (fun t => (hCaps_disj_base t).mono_right hh2d_sub_base)
  let K_avoid_tot : Set M := (K_ext ∪ ∅) ∪ ⋃ t : Idx, p1bStep3_p181_grope2_horizSlice (G_sh t).grope
  let K_caps_out : Set M := ⋃ t : Idx, (G_sh t).grope.capsCarrier
  have hKtot_cl : IsClosed K_avoid_tot :=
    (hKext_cl.union isClosed_empty).union
      (isCompact_iUnion fun t : Idx => p1bStep3_p181_isCompact_grope2_horizSlice (G_sh t).grope).isClosed
  have hKcapsout_cl : IsClosed K_caps_out :=
    (isCompact_iUnion fun t : Idx => SmoothModelGrope4D.isCompact_capsCarrier (G_sh t).grope).isClosed
  obtain ⟨TM⟩ := p1bStep3_uniDual_03C1B_build_roomTMinus T6 dec i₁ i₂ hU_open hKtot_cl hKcapsout_cl P5
  let env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ U_room :=
    { K_avoid_tot := K_avoid_tot, K_body_avoid := K_caps_out, TM := TM
      hU_open := hU_open, hU_obs := hU_obs, hr₃_W := hr₃_W
      hBase_sub := fun y ⟨hyB, hnr3⟩ => by
        rcases hBase_part hyB with ((hR | hh) | hr2) | hr3
        · exact Or.inl (Or.inl (Or.inl (Or.inl hR)))
        · exact Or.inr (Or.inl hh)
        · exact Or.inr (Or.inr hr2)
        · exact (hnr3 hr3).elim
      hH3Ax_sub := fun y hy => by
        refine Or.inl (Or.inl ?_)
        rcases hy with h3 | hax
        · left; refine Or.inr ?_; rcases mem_iUnion.mp h3 with ⟨i₃, ⟨x, hx, rfl⟩⟩
          exact ⟨x, Or.inr (mem_iUnion.mpr ⟨i₃, hx⟩), rfl⟩
        · right; exact hax }
  -- Step 2: Simultaneously split `TM.T_ext` into `M_s` live height-2 slots & push/contract `G_sh → F_cap`!
  have hDext_inj : Function.Injective TM.D_ext.disc.framing := injOn_univ.mp TM.hDext_injOn
  have hText_UZ : TM.T_ext.carrier ⊆ U_room \ T6.baseCarrier := fun y hy => by
    have hc := TM.hText_car_clean hy
    refine ⟨hc.1, fun hB => ?_⟩
    by_cases hr3 : y ∈ T6.Φ '' (dec.r₃ i₁ i₂).surface.image
    · exact hc.2 (Or.inr hr3)
    · exact hc.2 (Or.inl (Or.inl (env.hBase_sub ⟨hB, hr3⟩)))
  have hDext_open_disj_Text : Disjoint (TM.D_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      TM.T_ext.carrier := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ (hb | hc)
    · exact Set.disjoint_left.mp TM.D_ext.open_disj_bdy ⟨p, hp, rfl⟩ (TM.hText_inter_D ▸ ⟨hb, mem_range_self p⟩)
    · exact Set.disjoint_left.mp TM.hText_caps_disj_D hc (mem_range_self p)
  have hText_open_disj_Dext : Disjoint TM.T_ext.openCapsCarrier (Set.range TM.D_ext.disc.framing) := by
    refine TM.hText_caps_disj_D.mono_left ?_
    let rec hsub : ∀ {d : ℕ} {b' : FramedDiskBoundary M OG.obstacleWExt} (G' : SmoothModelGrope4D b' d),
        SmoothModelGrope4D.openCapsCarrier G' ⊆ SmoothModelGrope4D.capsCarrier G'
      | 0, _, _ => image_subset_range _ _
      | _ + 1, _, G' => union_subset_union (iUnion_mono fun j => hsub (G'.childA j)) (iUnion_mono fun j => hsub (G'.childB j))
    exact hsub TM.T_ext
  have hGsh_horiz_disj : ∀ t : Idx, Disjoint (p1bStep3_p181_grope2_horizSlice (G_sh t).grope)
      (TM.T_ext.carrier ∪ Set.range TM.D_ext.disc.framing) := fun t =>
    Disjoint.union_right
      (Set.disjoint_left.mpr fun _ hh hT => (TM.hText_car_clean hT).2 (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨t, hh⟩))))))
      (Set.disjoint_left.mpr fun _ hh hD => (TM.hDext_clean hD).2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨t, hh⟩)))))
  have hGsh_caps_disj_bodyD : ∀ t : Idx, Disjoint (G_sh t).grope.capsCarrier
      (TM.T_ext.bodyCarrier ∪ Set.range TM.D_ext.disc.framing) := fun t =>
    Disjoint.union_right
      (TM.hText_body_disj_Kbody.symm.mono_left (subset_iUnion (fun t : Idx => (G_sh t).grope.capsCarrier) t))
      (TM.hDext_disj_Kbody.symm.mono_left (subset_iUnion (fun t : Idx => (G_sh t).grope.capsCarrier) t))
  obtain ⟨α_h, ρ_h, hα_h, hρ_h0, hρ_h32, T_ext2, D_ext2, b_F, F_cap,
      hT2_UZ, _, hD2_rng, hD2_inj, hD2_fr, _, hD2_open_T2, hT2_open_D2, hT2_pw,
      hF_open_UZ, hF_rng, hF_disj_T2, hF_germ, hF_pw, hF_dp_open, hF_tr, hF_fin, hF_nt, hF_bal⟩ :=
    p1bStep3_p181_split_Text_height2_push_Gkeep_and_contract_Fplus P.orient hU_open hU_obs hT6base_cl
      TM.T_ext TM.D_ext hDext_inj hText_UZ hDext_open_disj_Text hText_open_disj_Dext
      (TM.hDext_clean.trans (sdiff_subset.trans inter_subset_right))
      (fun t => (G_sh t).grope) hGsh_pw (fun t => (G_sh t).leaf_transverse)
      (fun t y hy => ⟨hGsh_sub_U t hy.1, Set.disjoint_left.mp (hGsh_open_own t) hy⟩)
      hGsh_horiz_disj hGsh_caps_disj_bodyD M_s
  let slots : Fin M_s → P1BStep3UniDualHandleSlot env := fun q =>
    { α_slot := α_h q, ρ_slot := ρ_h, hα_slot := hα_h q, hρ_slot0 := hρ_h0, hρ_slot32 := hρ_h32
      b_slot := TM.b_ext.subDisc (hα_h q) hρ_h0 hρ_h32
      T_slot := T_ext2 q, D_slot := D_ext2 q
      hT_UZ := hT2_UZ q, hD_inj := hD2_inj q, hD_rng := hD2_rng q, hD_fr := hD2_fr q
      hD_open_disj_T := hD2_open_T2 q, hT_open_disj_D := hT2_open_D2 q }
  have hslots_z_inj : Function.Injective (fun q : Fin M_s => (slots q).zCenter) := by
    intro q₁ q₂ hEq
    dsimp only at hEq
    by_contra hne
    have hpt : (slots q₁).D_slot.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
        (slots q₂).D_slot.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ := by
      rw [(slots q₁).zCenter_props.2.1, (slots q₂).zCenter_props.2.1, hEq]
    exact Set.disjoint_left.mp (hT2_pw hne) (Or.inr ((slots q₁).D_slot.disc.range_core_subset (mem_range_self _)))
      (Or.inr (hpt ▸ (slots q₂).D_slot.disc.range_core_subset (mem_range_self _)))
  let F_pos : ∀ t : Idx, SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      (T6.tower.terminalBoundary (uniDual_03C2B_termOf P2 s t).1) T6.Φ
      (T6.D_o (uniDual_03C2B_termOf P2 s t).1) (T6.U_mod (uniDual_03C2B_termOf P2 s t).1) := fun t =>
    { b := b_F t, disc := F_cap t
      dp_open := fun u hu v hv hne hEq => hF_dp_open t u v hu hv hne hEq
      transverse := fun u hu v hv hne hEq => hF_tr t u v hu hv hne hEq
      no_triple := fun u hu v hv w hw h1 h2 => hF_nt t u v w hu hv hw h1 h2
      balanced := hF_bal t
      collar := (G_sh t).collar.trans (hF_germ t).symm
      D_diffeo := T6.D_diffeo _, D_germ := T6.D_germ _
      model_open := T6.model_open _, model_disk := T6.model_disk _ }
  refine ⟨env, slots, F_pos, hT2_pw, hslots_z_inj, hF_fin, ?_, ?_, hF_disj_T2, hF_pw⟩
  · intro t u hu hB
    let uC : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu.le⟩
    have hEq : (F_pos t).disc.disc.core uC = (F_pos t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) :=
      ((F_pos t).disc.disc.extMap_eq (uC, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    exact (hF_open_UZ t ⟨uC, mem_ball_zero_iff.mpr hu, rfl⟩).2 (hEq ▸ hB)
  · intro t
    exact (hF_rng t).trans (union_subset sdiff_subset
      ((SmoothModelGrope4D.bdry_subset_bodyCarrier (G_sh t).grope).trans (subset_union_left.trans (hGsh_sub_U t))))

set_option maxHeartbeats 3200000 in
/-- **Master Global Half-2 Live Dual-Slot & `F7_pos` Constructor (`p1bStep3_uniDual_03C2B_build_half2_slots_and_Fplus`)**:
Executes Half 2 simultaneously across ALL `(-)`-side Stage-3 handles for any `P2 : P1BStep3Prop181Step2Data`
and any slot budget `M_slots`, producing globally pairwise-disjoint open dual rooms `U_dual s ⊆ B_{3, 10}`,
`M_slots s` live height-2 dual slots `slots s q` on every handle, AND final balanced `(+)`-side caps `F7_pos`! -/
theorem p1bStep3_uniDual_03C2B_build_half2_slots_and_Fplus
    (P2 : P1BStep3Prop181Step2Data D H5)
    (M_slots : P1BStep3UniDualMinusStage3Idx P2 → ℕ) :
    Nonempty (P1BStep3UniDualHalf2SlotsPkg P2 M_slots) := by
  classical
  let SIdx := P1BStep3UniDualMinusStage3Idx P2
  let MinusIdx := Σ k : OG.κ, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  -- Step 1: Obtain `R : P1BStep3UniDualDualRoomsPkg P2` (`03B1`) for pairwise-disjoint core neighborhoods `R.U_dual s`.
  obtain ⟨R⟩ := p1bStep3_uniDual_half2_dualRooms P2
  -- Step 2: Clamp every `(P2.G7_pos₂ s.1 (termOf s t))` outer boundary normal into `R.U_dual s \ S_other s t`!
  have hGsh_ex : ∀ (s : SIdx)
      (t : P1BStep3P181H2TermIdx (P2.dec₂ s.1) s.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ s.1) s.2.2.1)),
      let T6 := P2.T6₂ s.1; let dec := P2.dec₂ s.1; let i₁ := s.2.1; let i₂ := s.2.2.1
      let i₂d := p1bStep3_dualStage2Outlet dec i₂
      let S_oth : Set M := T6.Φ '' ((dec.r₂ i₁).surface.image ∪ (dec.r₃ i₁ i₂).surface.image ∪
        ((dec.r₃ i₁ i₂d).surface.image ∪ (dec.r₄ i₁ i₂d t.1).surface.image ∪
         (dec.r₅ i₁ i₂d t.1 t.2.1).surface.image ∪
         (⋃ i₃' : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}, (dec.h₃ i₁ i₂d i₃'.1).support) ∪
         (⋃ i₄' : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}, (dec.h₄ i₁ i₂d t.1 i₄'.1).support) ∪
         (⋃ i₅' : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1},
           (dec.h₅ i₁ i₂d t.1 t.2.1 i₅'.1).support)))
      ∃ G' : P1BStep3OutletHeight2Grope P.orient OG.obstacleWExt
        (T6.tower.terminalBoundary (uniDual_03C2B_termOf P2 s t).1) T6.Φ,
        Set.range G'.b.map ⊆ R.U_dual s \ S_oth ∧
        G'.grope.carrier ⊆ (P2.G7_pos₂ s.1 (uniDual_03C2B_termOf P2 s t)).grope.carrier ∧
        G'.grope.carrier \ Set.range G'.b.map ⊆
          (P2.G7_pos₂ s.1 (uniDual_03C2B_termOf P2 s t)).grope.carrier \
            Set.range (P2.G7_pos₂ s.1 (uniDual_03C2B_termOf P2 s t)).b.map := fun s t => by
    let T6 := P2.T6₂ s.1; let dec := P2.dec₂ s.1; let i₁ := s.2.1; let i₂ := s.2.2.1
    let i₂d := p1bStep3_dualStage2Outlet dec i₂
    have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
    have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W :=
      dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
    have hr₂_W : (dec.r₂ i₁).surface.image ⊆ T6.W := ((dec.r₂ i₁).body.trans (Tower.stage _)).trans hs₂
    have hr₃_W : (dec.r₃ i₁ i₂).surface.image ⊆ T6.W := uniDual_03C2B_r3_sub_W T6 dec i₁ i₂
    have hh2d_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := (Tower.child_subset (dec.h₂ i₁) i₂d).trans hs₂
    have hh3_sub (j₃) : (dec.h₃ i₁ i₂d j₃).support ⊆ (dec.h₂ i₁ i₂d).support := dec.eq₃ i₁ i₂d ▸ Tower.child_subset _ j₃
    have hh4_sub (j₄) : (dec.h₄ i₁ i₂d t.1 j₄).support ⊆ (dec.h₂ i₁ i₂d).support :=
      (dec.eq₄ i₁ i₂d t.1 ▸ Tower.child_subset _ j₄).trans (hh3_sub t.1)
    have hh5_sub (j₅) : (dec.h₅ i₁ i₂d t.1 t.2.1 j₅).support ⊆ (dec.h₂ i₁ i₂d).support :=
      (dec.eq₅ i₁ i₂d t.1 t.2.1 ▸ Tower.child_subset _ j₅).trans (hh4_sub t.2.1)
    have : Finite (dec.r₃ i₁ i₂d).Outlet := inferInstance
    have : Finite (dec.r₄ i₁ i₂d t.1).Outlet := inferInstance
    have : Finite (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet := inferInstance
    let S_oth_c : Set complexTwoSpace :=
      (dec.r₂ i₁).surface.image ∪ (dec.r₃ i₁ i₂).surface.image ∪
      ((dec.r₃ i₁ i₂d).surface.image ∪ (dec.r₄ i₁ i₂d t.1).surface.image ∪
       (dec.r₅ i₁ i₂d t.1 t.2.1).surface.image ∪
       (⋃ i₃' : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}, (dec.h₃ i₁ i₂d i₃'.1).support) ∪
       (⋃ i₄' : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}, (dec.h₄ i₁ i₂d t.1 i₄'.1).support) ∪
       (⋃ i₅' : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1},
         (dec.h₅ i₁ i₂d t.1 t.2.1 i₅'.1).support))
    have hSoth_W : S_oth_c ⊆ T6.W :=
      union_subset (union_subset hr₂_W hr₃_W)
        ((union_subset (union_subset (union_subset (union_subset (union_subset
          ((dec.r₃ i₁ i₂d).body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂d) ▸ Tower.stage _))
          (((dec.r₄ i₁ i₂d t.1).body.trans (congrArg Tower.support (dec.eq₄ i₁ i₂d t.1) ▸ Tower.stage _)).trans (hh3_sub t.1)))
          (((dec.r₅ i₁ i₂d t.1 t.2.1).body.trans (congrArg Tower.support (dec.eq₅ i₁ i₂d t.1 t.2.1) ▸ Tower.stage _)).trans (hh4_sub t.2.1)))
          (iUnion_subset fun (j₃ : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}) => hh3_sub j₃.1))
          (iUnion_subset fun (j₄ : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}) => hh4_sub j₄.1))
          (iUnion_subset fun (j₅ : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1}) => hh5_sub j₅.1)).trans hh2d_W)
    have hSoth_cl : IsClosed (T6.Φ '' S_oth_c) :=
      ((((dec.r₂ i₁).surface.isCompact_image.union (dec.r₃ i₁ i₂).surface.isCompact_image).union
        ((((((dec.r₃ i₁ i₂d).surface.isCompact_image.union (dec.r₄ i₁ i₂d t.1).surface.isCompact_image).union
          (dec.r₅ i₁ i₂d t.1 t.2.1).surface.isCompact_image).union
          (isCompact_iUnion fun (j₃ : {i₃' : (dec.r₃ i₁ i₂d).Outlet // i₃' ≠ t.1}) => (dec.h₃ i₁ i₂d j₃.1).compact_support)).union
          (isCompact_iUnion fun (j₄ : {i₄' : (dec.r₄ i₁ i₂d t.1).Outlet // i₄' ≠ t.2.1}) => (dec.h₄ i₁ i₂d t.1 j₄.1).compact_support)).union
          (isCompact_iUnion fun (j₅ : {i₅' : (dec.r₅ i₁ i₂d t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1}) => (dec.h₅ i₁ i₂d t.1 t.2.1 j₅.1).compact_support))).image_of_continuousOn
        (T6.smooth.continuousOn.mono hSoth_W)).isClosed
    obtain ⟨hg_h2d, hg_disj⟩ := p1bStep3_uniDual_03C2A_stage6_outletCircle_disj_other T6.admissible dec i₁ i₂ t
    have hsupp_eq : (T6.tower.terminalBoundary (uniDual_03C2B_termOf P2 s t).1).support =
        ((dec.r₆ i₁ i₂d t.1 t.2.1 t.2.2.1).outletCircle t.2.2.2).support :=
      (uniDual_03C2B_termOf_bdy_germ P2 s t).framedCircle_image_eq
    have hUatt_g : T6.Φ '' (T6.tower.terminalBoundary (uniDual_03C2B_termOf P2 s t).1).support ⊆
        R.U_dual s \ (T6.Φ '' S_oth_c) := by
      rw [hsupp_eq]; rintro _ ⟨x, hx, rfl⟩
      refine ⟨R.U_dual_core s ⟨x, Or.inl (Or.inr (hg_h2d hx)), rfl⟩, fun ⟨z, hz, hEq⟩ => ?_⟩
      exact Set.disjoint_left.mp hg_disj hx ((T6.injective (hSoth_W hz) (hh2d_W (hg_h2d hx)) hEq) ▸ hz)
    obtain ⟨G', hG'_bdy, _, _, _, hG'_car, hG'_open, _⟩ :=
      p1bStep3_uniDual_03C2A_grope2_shrinkBdyNormal P.orient (P2.G7_pos₂ s.1 (uniDual_03C2B_termOf P2 s t))
        ((R.U_dual_open s).sdiff hSoth_cl) hUatt_g
    exact ⟨G', hG'_bdy, hG'_car, hG'_open⟩
  choose G_sh hGsh_bdy hGsh_sub_orig hGsh_open_sub using hGsh_ex
  -- Step 3: Build globally pairwise-disjoint open rooms `U_dual s ⊆ B_{3, 10}` containing `K_core s ∪ ⋃ t, (G_sh s t).carrier`!
  let K_grp (s : SIdx) : Set M :=
    p1bStep3_uniDual_dualCoreCompact P2 s ∪
      ⋃ t : P1BStep3P181H2TermIdx (P2.dec₂ s.1) s.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ s.1) s.2.2.1),
        (G_sh s t).grope.carrier
  have hKcore_sub_base : ∀ s : SIdx, p1bStep3_uniDual_dualCoreCompact P2 s ⊆ (P2.T6₂ s.1).baseCarrier := fun s => by
    let T6 := P2.T6₂ s.1; let dec := P2.dec₂ s.1; let i₁ := s.2.1; let i₂ := s.2.2.1
    let i₂d := p1bStep3_dualStage2Outlet dec i₂
    have hh1_T : (dec.h₁ i₁).support ⊆ T6.tower.support :=
      congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁
    rintro _ ⟨x, (h3 | hh) | htor, rfl⟩
    · exact uniDual_03C2B_r3_sub_baseCarrier T6 dec i₁ i₂ ⟨x, h3, rfl⟩
    · exact Or.inl ⟨x, Or.inl (hh1_T ((congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset (dec.h₂ i₁) i₂d) hh)), rfl⟩
    · rcases htor with ⟨⟨p, w⟩, ⟨⟨tp, htp, rfl⟩, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      exact Or.inl ⟨_, Or.inl (hh1_T ((dec.r₂ i₁).body.trans (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.stage _)
        ⟨_, (dec.r₂ i₁).surface.sites.torus_mem_surface i₂.1.1.2 tp htp, rfl⟩)), rfl⟩
  have hKgrp_cpt : ∀ s : SIdx, IsCompact (K_grp s) := fun s => by
    let T6 := P2.T6₂ s.1; let dec := P2.dec₂ s.1; let i₁ := s.2.1; let i₂ := s.2.2.1
    let i₂d := p1bStep3_dualStage2Outlet dec i₂
    have : Finite (dec.r₃ i₁ i₂d).Outlet := inferInstance
    have : ∀ i₃, Finite (dec.r₄ i₁ i₂d i₃).Outlet := fun _ => inferInstance
    have : ∀ i₃ i₄, Finite (dec.r₅ i₁ i₂d i₃ i₄).Outlet := fun _ _ => inferInstance
    have : ∀ i₃ i₄ i₅, Finite (dec.r₆ i₁ i₂d i₃ i₄ i₅).Outlet := fun _ _ _ => inferInstance
    have : Finite (P1BStep3P181H2TermIdx dec i₁ i₂d) := inferInstance
    have hKcore_cpt : IsCompact (p1bStep3_uniDual_dualCoreCompact P2 s) := by
      have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
      have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W :=
        dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
      have hr₂_W : (dec.r₂ i₁).surface.image ⊆ T6.W := ((dec.r₂ i₁).body.trans (Tower.stage _)).trans hs₂
      have htor_cpt : IsCompact ((dec.r₂ i₁).surface.chart ''
          (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))) :=
        ((isCompact_puncturedTorus.image_of_continuousOn
          ((dec.r₂ i₁).surface.sites.diffeoOn_torusInclusion i₂.1.1.2 |>.cont.mono puncturedTorus_subset_chart)).prod
          isCompact_singleton).image_of_continuousOn
          ((dec.r₂ i₁).surface.diffeoOn.cont.mono fun ⟨p, w⟩ ⟨⟨tp, htp, hpeq⟩, hw⟩ =>
            ⟨hpeq ▸ (dec.r₂ i₁).surface.sites.torus_mem_surface i₂.1.1.2 tp htp, hw⟩)
      have htor_W : (dec.r₂ i₁).surface.chart ''
          (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ T6.W := by
        rintro _ ⟨⟨p, w⟩, ⟨⟨tp, htp, rfl⟩, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        exact hr₂_W ⟨_, (dec.r₂ i₁).surface.sites.torus_mem_surface i₂.1.1.2 tp htp, rfl⟩
      exact (((dec.r₃ i₁ i₂).surface.isCompact_image.union (dec.h₂ i₁ i₂d).compact_support).union htor_cpt).image_of_continuousOn
        (T6.smooth.continuousOn.mono (union_subset (union_subset (uniDual_03C2B_r3_sub_W T6 dec i₁ i₂)
          ((Tower.child_subset (dec.h₂ i₁) i₂d).trans hs₂)) htor_W))
    exact hKcore_cpt.union (isCompact_iUnion fun t =>
      (SmoothModelGrope4D.isCompact_bodyCarrier (G_sh s t).grope).union
        (SmoothModelGrope4D.isCompact_capsCarrier (G_sh s t).grope))
  have hGsh_disj_otherCore : ∀ (s₁ s₂ : SIdx), s₁ ≠ s₂ → ∀ t,
      Disjoint (G_sh s₁ t).grope.carrier (p1bStep3_uniDual_dualCoreCompact P2 s₂) := fun s₁ s₂ hne t => by
    rw [Set.disjoint_left]; intro y hy hC
    by_cases h12 : s₁.1 = s₂.1
    · by_cases hyb : y ∈ Set.range (G_sh s₁ t).b.map
      · exact Set.disjoint_left.mp (R.U_dual_pw hne) (hGsh_bdy s₁ t hyb).1 (R.U_dual_core s₂ hC)
      · exact Set.disjoint_left.mp (P2.G7_pos_open_own s₁.1 (uniDual_03C2B_termOf P2 s₁ t))
          (hGsh_open_sub s₁ t ⟨hy, hyb⟩) (h12 ▸ hKcore_sub_base s₂ hC)
    · exact Set.disjoint_left.mp (P2.G7_pos_foreign_base s₁.1 (uniDual_03C2B_termOf P2 s₁ t) s₂.1 h12)
        (hGsh_sub_orig s₁ t hy) (hKcore_sub_base s₂ hC)
  have hKgrp_pw : Pairwise fun s₁ s₂ : SIdx => Disjoint (K_grp s₁) (K_grp s₂) := fun s₁ s₂ hne => by
    refine Disjoint.union_left (Disjoint.union_right
      ((R.U_dual_pw hne).mono (R.U_dual_core s₁) (R.U_dual_core s₂))
      (disjoint_iUnion_right.mpr fun t₂ => (hGsh_disj_otherCore s₂ s₁ hne.symm t₂).symm))
      (Disjoint.union_right
        (disjoint_iUnion_left.mpr fun t₁ => hGsh_disj_otherCore s₁ s₂ hne t₁)
        (disjoint_iUnion_left.mpr fun t₁ => disjoint_iUnion_right.mpr fun t₂ => ?_))
    refine Disjoint.mono (hGsh_sub_orig s₁ t₁) (hGsh_sub_orig s₂ t₂) ?_
    by_cases h12 : s₁.1 = s₂.1
    · rcases s₁ with ⟨l₁, i₁, i₂⟩; rcases s₂ with ⟨l₂, j₁, j₂⟩; dsimp only at h12; subst h12
      exact P2.G7_pos_pw_same l₁ fun hEq => hne (by
        rw [← uniDual_03C2B_plusTerm_of_termOf P2 ⟨l₁, i₁, i₂⟩ t₁,
          ← uniDual_03C2B_plusTerm_of_termOf P2 ⟨l₁, j₁, j₂⟩ t₂, hEq])
    · exact P2.G7_pos_pw_cross s₁.1 s₂.1 h12 _ _
  have hKgrp_mix : ∀ s x, x ∈ K_grp s →
      P1BStep3MixedChain r ε 3 10 x ((P2.T6₂ s.1).collar.collarMap p1bStep3_t6_anchorCollarPt) := by
    intro s x hx
    rcases hx with hC | hG
    · exact R.U_dual_mixed s x (R.U_dual_core s hC)
    · rcases mem_iUnion.mp hG with ⟨t, ht⟩
      exact P2.G7_pos_mixed s.1 (uniDual_03C2B_termOf P2 s t) x (hGsh_sub_orig s t ht)
  have hKgrp_lf : LocallyFinite K_grp := by
    let I (l : OG.κ) := Σ i₁ : (P2.dec₂ l).r₁.Outlet,
      {i₂ : ((P2.dec₂ l).r₂ i₁).Outlet // (P2.dec₂ l).isPlus2 i₂ = false}
    have : ∀ l, Finite (I l) := fun l => by
      have : Finite (P2.dec₂ l).r₁.Outlet := inferInstance
      have : ∀ i₁, Finite ((P2.dec₂ l).r₂ i₁).Outlet := fun _ => inferInstance
      infer_instance
    exact p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (I := I) (m_eps := 3) (m_del := 10)
      (by norm_num) (by norm_num) (fun l j => K_grp ⟨l, j.1, j.2⟩) (fun l j x hx => hKgrp_mix ⟨l, j.1, j.2⟩ x hx)
  obtain ⟨U₀, hU₀_o, hKgrp_U₀, hU₀_pw⟩ := p1bStep3_lf_compact_disjoint_open_nbhds K_grp hKgrp_cpt hKgrp_pw hKgrp_lf
  have hNeg_cl : IsClosed (⋃ a : MinusIdx, Set.range (P2.G7_neg a.1 a.2).disc.disc.core) :=
    (p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (m_eps := 12) (m_del := 40) (by norm_num) (by norm_num)
      (fun k t => Set.range (P2.G7_neg k t).disc.disc.core) P2.G7_neg_mixed).isClosed_iUnion
      fun a => (isCompact_range (P2.G7_neg a.1 a.2).disc.disc.core.continuous).isClosed
  have hFor_cl (l : OG.κ) : IsClosed (⋃ m : {m : OG.κ // m ≠ l}, (P2.T6₂ m.1).baseCarrier) :=
    ((p1bStep3_t6_baseCarrier_locallyFinite P2.T6₂).comp_injective Subtype.val_injective).isClosed_iUnion
      fun m => (P2.T6₂ m.1).isCompact_baseCarrier.isClosed
  let B310 (l : OG.κ) : Set M :=
    {x : M | P1BStep3MixedChain r ε 3 10 x ((P2.T6₂ l).collar.collarMap p1bStep3_t6_anchorCollarPt)}
  let U_dual (s : SIdx) : Set M :=
    U₀ s ∩ B310 s.1 ∩
      (OG.obstacleWExt ∪ (⋃ m : {m : OG.κ // m ≠ s.1}, (P2.T6₂ m.1).baseCarrier) ∪
        (⋃ a : MinusIdx, Set.range (P2.G7_neg a.1 a.2).disc.disc.core))ᶜ
  have hU_open : ∀ s, IsOpen (U_dual s) := fun s =>
    ((hU₀_o s).inter (p1bStep3_mixedChain_isOpen_left P.continuous_r (Or.inl (by norm_num)) _)).inter
      ((OG.isClosed_obstacleWExt.union (hFor_cl s.1)).union hNeg_cl).isOpen_compl
  have hU_obs : ∀ s, Disjoint (U_dual s) OG.obstacleWExt := fun s =>
    Set.disjoint_left.mpr fun _ hx hO => hx.2 (Or.inl (Or.inl hO))
  have hU_for : ∀ s m, s.1 ≠ m → Disjoint (U_dual s) (P2.T6₂ m).baseCarrier := fun s m hsm =>
    Set.disjoint_left.mpr fun _ hx hB => hx.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, hsm.symm⟩, hB⟩)))
  have hU_neg : ∀ s m u, Disjoint (U_dual s) (Set.range (P2.G7_neg m u).disc.disc.core) := fun s m u =>
    Set.disjoint_left.mpr fun _ hx hN => hx.2 (Or.inr (mem_iUnion.mpr ⟨⟨m, u⟩, hN⟩))
  have hU_pw : Pairwise fun s₁ s₂ => Disjoint (U_dual s₁) (U_dual s₂) := fun _ _ hne =>
    (hU₀_pw hne).mono (inter_subset_left.trans inter_subset_left) (inter_subset_left.trans inter_subset_left)
  have hKgrp_U : ∀ s, K_grp s ⊆ U_dual s := fun s x hx => by
    refine ⟨⟨hKgrp_U₀ s hx, hKgrp_mix s x hx⟩, ?_⟩
    rintro ((hObs | hFor) | hNeg)
    · rcases hx with hC | hG
      · exact Set.disjoint_left.mp (R.U_dual_obs s) (R.U_dual_core s hC) hObs
      · rcases mem_iUnion.mp hG with ⟨t, ht⟩
        exact Set.disjoint_left.mp (P2.G7_pos₂ s.1 (uniDual_03C2B_termOf P2 s t)).obs_clear (hGsh_sub_orig s t ht) hObs
    · rcases mem_iUnion.mp hFor with ⟨⟨m, hm⟩, hxm⟩
      rcases hx with hC | hG
      · exact Set.disjoint_left.mp (R.U_dual_foreign_base s m hm.symm) (R.U_dual_core s hC) hxm
      · rcases mem_iUnion.mp hG with ⟨t, ht⟩
        exact Set.disjoint_left.mp (P2.G7_pos_foreign_base s.1 (uniDual_03C2B_termOf P2 s t) m hm.symm)
          (hGsh_sub_orig s t ht) hxm
    · rcases mem_iUnion.mp hNeg with ⟨a, hxa⟩
      rcases hx with hC | hG
      · exact Set.disjoint_left.mp (R.U_dual_neg s a.1 a.2) (R.U_dual_core s hC) hxa
      · rcases mem_iUnion.mp hG with ⟨t, ht⟩
        exact Set.disjoint_left.mp (P2.G7_neg_disj_G7_pos a.1 a.2 s.1 (uniDual_03C2B_termOf P2 s t))
          hxa (hGsh_sub_orig s t ht)
  -- Step 4: Run `uniDual_03C2B_build_per_handle` independently on every `(-)`-side Stage-3 handle `s`!
  have hPer : ∀ s : SIdx,
      let T6 := P2.T6₂ s.1; let dec := P2.dec₂ s.1; let i₁ := s.2.1; let i₂ := s.2.2.1
      let i₂d := p1bStep3_dualStage2Outlet dec i₂
      ∃ (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ (U_dual s))
        (slots : Fin (M_slots s) → P1BStep3UniDualHandleSlot env)
        (F_pos : ∀ t : P1BStep3P181H2TermIdx dec i₁ i₂d,
          SwarmLevel4OutletDisk P.orient OG.obstacleWExt
            (T6.tower.terminalBoundary (uniDual_03C2B_termOf P2 s t).1) T6.Φ
            (T6.D_o (uniDual_03C2B_termOf P2 s t).1) (T6.U_mod (uniDual_03C2B_termOf P2 s t).1)),
        Pairwise (fun q₁ q₂ => Disjoint (slots q₁).closedCarrier (slots q₂).closedCarrier) ∧
        Function.Injective (fun q => (slots q).zCenter) ∧
        (∀ t, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          (F_pos t).disc.disc.core p.1 = (F_pos t).disc.disc.core p.2}.Finite) ∧
        (∀ t (u : Euc2), ‖u‖ < 1 → (F_pos t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ T6.baseCarrier) ∧
        (∀ t, Set.range (F_pos t).disc.disc.core ⊆ U_dual s) ∧
        (∀ t q, Disjoint (Set.range (F_pos t).disc.disc.core) (slots q).closedCarrier) ∧
        Pairwise (fun t₁ t₂ => Disjoint (Set.range (F_pos t₁).disc.disc.core) (Set.range (F_pos t₂).disc.disc.core)) := fun s =>
    uniDual_03C2B_build_per_handle P2 s (U_dual s) (hU_open s) (hU_obs s)
      (subset_union_left.trans (hKgrp_U s)) (G_sh s)
      (fun t => ((subset_iUnion _ t).trans subset_union_right).trans (hKgrp_U s))
      (fun t => (P2.G7_pos_open_own s.1 (uniDual_03C2B_termOf P2 s t)).mono_left (hGsh_open_sub s t))
      (fun t₁ t₂ hne => (P2.G7_pos_pw_same s.1 (fun h => hne (uniDual_03C2B_termOf_inj P2 s h))).mono
        (hGsh_sub_orig s t₁) (hGsh_sub_orig s t₂))
      (fun t => Set.disjoint_left.mpr fun _ hb hS => (hGsh_bdy s t hb).2 hS)
      (M_slots s)
  choose env slots F_pos_raw hSlots_pw hSlots_z hFraw_fin hFraw_own hFraw_U hFraw_slot hFraw_pw using hPer
  -- Step 5: Re-index `F_pos_raw` onto `(k, t⁺)` via `uniDual_03C2B_termOf_idxOf`!
  let F7_pos (k : OG.κ) (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}) :
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1) :=
    let s := p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t
    let idx := uniDual_03C2B_idxOf P2 k t
    have hEq : (uniDual_03C2B_termOf P2 s idx).1 = t.1 := congrArg Subtype.val (uniDual_03C2B_termOf_idxOf P2 k t)
    hEq ▸ F_pos_raw s idx
  have hrec_core : ∀ (k : OG.κ) {t₁ t₂ : (P2.T6₂ k).tower.Terminal} (h : t₁ = t₂)
      (F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt ((P2.T6₂ k).tower.terminalBoundary t₁)
        (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t₁) ((P2.T6₂ k).U_mod t₁)) (u : ClosedD2),
      (h ▸ F).disc.disc.core u = F.disc.disc.core u := by
    intro k _ _ h; subst h; intros; rfl
  have hrec_ext : ∀ (k : OG.κ) {t₁ t₂ : (P2.T6₂ k).tower.Terminal} (h : t₁ = t₂)
      (F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt ((P2.T6₂ k).tower.terminalBoundary t₁)
        (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t₁) ((P2.T6₂ k).U_mod t₁)) (z : Euc4),
      (h ▸ F).disc.disc.extMap z = F.disc.disc.extMap z := by
    intro k _ _ h; subst h; intros; rfl
  have hF7_core_eq : ∀ k t (u : ClosedD2),
      (F7_pos k t).disc.disc.core u =
        (F_pos_raw (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t) (uniDual_03C2B_idxOf P2 k t)).disc.disc.core u :=
    fun k t u => hrec_core k (congrArg Subtype.val (uniDual_03C2B_termOf_idxOf P2 k t)) _ u
  have hF7_ext_eq : ∀ k t (z : Euc4),
      (F7_pos k t).disc.disc.extMap z =
        (F_pos_raw (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t) (uniDual_03C2B_idxOf P2 k t)).disc.disc.extMap z :=
    fun k t z => hrec_ext k (congrArg Subtype.val (uniDual_03C2B_termOf_idxOf P2 k t)) _ z
  have hF7_rng_eq : ∀ k t,
      Set.range (F7_pos k t).disc.disc.core =
        Set.range (F_pos_raw (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t) (uniDual_03C2B_idxOf P2 k t)).disc.disc.core := by
    intro k t; ext y; simp [hF7_core_eq]
  have hF7_sub_U : ∀ k t,
      Set.range (F7_pos k t).disc.disc.core ⊆ U_dual (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t) := fun k t => by
    rw [hF7_rng_eq]; exact hFraw_U _ _
  exact ⟨{
    U_dual := U_dual, U_dual_open := hU_open, U_dual_obs := hU_obs
    U_dual_foreign_base := hU_for, U_dual_neg := hU_neg, U_dual_pw := hU_pw
    U_dual_mixed := fun _ _ hx => hx.1.2
    env := env, slots := slots, slots_pw_same := hSlots_pw, slots_z_inj := hSlots_z
    F7_pos := F7_pos
    F7_pos_fin_dp := fun k t => by
      convert hFraw_fin (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t) (uniDual_03C2B_idxOf P2 k t) using 1
      ext ⟨u, v⟩; simp [hF7_core_eq]
    F7_pos_open_own := fun k t u hu => by
      rw [hF7_ext_eq]; exact hFraw_own (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t) (uniDual_03C2B_idxOf P2 k t) u hu
    F7_pos_foreign_base := fun k t l hkl => (hU_for _ l hkl).mono_left (hF7_sub_U k t)
    F7_pos_obs := fun k t => (hU_obs _).mono_left (hF7_sub_U k t)
    F7_pos_pw_same := fun k t₁ t₂ hne => by
      dsimp only
      by_cases hs : p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t₁ = p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t₂
      · rw [hF7_rng_eq k t₁, hF7_rng_eq k t₂]
        have haux : ∀ (s₁ s₂ : P1BStep3UniDualMinusStage3Idx P2) (h : s₁ = s₂)
            (i₁ : P1BStep3P181H2TermIdx (P2.dec₂ s₁.1) s₁.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ s₁.1) s₁.2.2.1))
            (i₂ : P1BStep3P181H2TermIdx (P2.dec₂ s₂.1) s₂.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ s₂.1) s₂.2.2.1)),
            (h ▸ i₁) ≠ i₂ →
            Disjoint (Set.range (F_pos_raw s₁ i₁).disc.disc.core) (Set.range (F_pos_raw s₂ i₂).disc.disc.core) := by
          intro s₁ s₂ h i₁ i₂ hne'; subst h; exact hFraw_pw s₁ hne'
        refine haux _ _ hs (uniDual_03C2B_idxOf P2 k t₁) (uniDual_03C2B_idxOf P2 k t₂) fun hEq => hne ?_
        have hterm : ∀ (s₁ s₂ : P1BStep3UniDualMinusStage3Idx P2) (h : s₁ = s₂)
            (i₁ : P1BStep3P181H2TermIdx (P2.dec₂ s₁.1) s₁.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ s₁.1) s₁.2.2.1))
            (i₂ : P1BStep3P181H2TermIdx (P2.dec₂ s₂.1) s₂.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ s₂.1) s₂.2.2.1)),
            (h ▸ i₁) = i₂ →
            HEq (uniDual_03C2B_termOf P2 s₁ i₁) (uniDual_03C2B_termOf P2 s₂ i₂) := by
          intro s₁ s₂ h i₁ i₂ heq'; subst h; subst heq'; rfl
        have hheq := hterm _ _ hs (uniDual_03C2B_idxOf P2 k t₁) (uniDual_03C2B_idxOf P2 k t₂) hEq
        rw [uniDual_03C2B_termOf_idxOf P2 k t₁, uniDual_03C2B_termOf_idxOf P2 k t₂] at hheq
        exact eq_of_heq hheq
      · exact (hU_pw hs).mono (hF7_sub_U k t₁) (hF7_sub_U k t₂)
    F7_pos_pw_cross := fun k l hkl t₁ t₂ =>
      (hU_pw (fun h => hkl (congrArg Sigma.fst h))).mono (hF7_sub_U k t₁) (hF7_sub_U l t₂)
    F7_pos_disj_neg := fun k t l u => (hU_neg _ l u).mono_left (hF7_sub_U k t)
    F7_pos_disj_slots := fun k t s q => by
      by_cases hs : p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t = s
      · rw [hF7_rng_eq k t]
        have haux : ∀ (s₁ s₂ : P1BStep3UniDualMinusStage3Idx P2) (h : s₁ = s₂)
            (i₁ : P1BStep3P181H2TermIdx (P2.dec₂ s₁.1) s₁.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ s₁.1) s₁.2.2.1))
            (q' : Fin (M_slots s₂)),
            Disjoint (Set.range (F_pos_raw s₁ i₁).disc.disc.core) (slots s₂ q').closedCarrier := by
          intro s₁ s₂ h i₁ q'; subst h; exact hFraw_slot s₁ i₁ q'
        exact haux _ s hs (uniDual_03C2B_idxOf P2 k t) q
      · exact (hU_pw hs).mono (hF7_sub_U k t) (slots s q).closedCarrier_sub_U
    F7_pos_sub_Udual := hF7_sub_U
    F7_pos_mixed := fun k t x hx => (hF7_sub_U k t hx).1.2
  }⟩

end GlobalHalf2Slots

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.P1BStep3UniDualHandleSlot.shrinkIntoBall
#print axioms Poincare4DModern.Core.P1BStep3UniDualHandleSlot.split
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_03C2B_build_half2_slots_and_Fplus
