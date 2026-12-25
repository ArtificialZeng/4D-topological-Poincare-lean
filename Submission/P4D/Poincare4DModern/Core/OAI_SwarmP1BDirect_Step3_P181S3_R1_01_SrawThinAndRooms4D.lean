import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S1_01_RichStep1Assembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_08_RichThinRawFamily4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_04A_Prop181Step0_CleanRooms4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03A_Stage3ClearEngine4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S2P1_02_TopDownAssembly4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — `P1_rich` Lane R1 Part 01:
# Normal-Thinned `S_raw_thin` & Clean Precompact Handle Rooms `W_h, U_room, U_minus`
(`OAI_SwarmP1BDirect_Step3_P181S3_R1_01_SrawThinAndRooms4D`)

Over **any** grafted base `B : ∀ k, CdxS1GraftedBase P0 k` (`CdxS1_02`) and
`hCol : P1BStep3CollarAndLShrunk C1`:
1. Constructs normal-thinned `S_raw_thin` satisfying EVERY Section (B) field of
   `P1BStep3P181S3_Step1Piece1RichData` plus global far-torus clearance off all handle tori
   on `(B k).T6, (B k).dec`, together with the closed global carrier `Z_Sraw` and thinned `P0_thin`.
2. Constructs globally pairwise-disjoint precompact open initial rooms `U_room h ⊆ H5.U h.1`
   around the full handle core `r₃⁺ ∪ h₂⁻ ∪ puncturedTorus`, clean `(-)`-subrooms `U_minus h`,
   closed torus-avoiding obstacle sets `K_avoid_tor h := uniDual_baseRest ∪ r₃⁺.axisCircles`,
   and **`S_raw_thin`-free clean handle rooms `W_h h := U_room h \ Z_Sraw`** satisfying EVERY
   `W_h` condition in Section (C) of `P1BStep3P181S3_Step1Piece1RichData`, while containing all of
   `r₃⁺`, `h₂⁻`, `U_minus h`, and the far handle torus core `farTorusCore` for `R2` and `R3`!

Fully proved in standard Lean foundations.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private uniDual_03B1_dualCore_pre_sub_h1_int uniDual_03B1_dualCore_pre_disj_same_r2 from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03B1_DualCoreRooms4D
open private uniDual_03C2B_r3_axisCircles_props from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C2B_Half2SlotsAndFPlus4D
open private s2p1_term_sub_h2_int s2p1_term_sub_h1_int from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S2P1_02_TopDownAssembly4D
open private uniDual_terminalBoundary_disj_r2_r3_h2d from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03A_Stage3ClearEngine4D

section R1SrawThinAndRooms

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}

/-! ## Section 1 — Grafted-Base Handle Cores, Far Tori & `K_avoid_tor` -/

/-- Full punctured handle torus model in `complexTwoSpace` for `(dec, i₁, i₂)`. -/
def p181s3_r1_torusModel {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) : Set complexTwoSpace :=
  (dec.r₂ i₁).surface.chart '' (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))

/-- Far handle torus core (removing the wider `ball 0 (4/3)` seam disk) in `M`. -/
def p181s3_r1_farTorusCore {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) : Set M :=
  T6.Φ '' ((dec.r₂ i₁).surface.chart ''
    (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' (diskInTorus '' ball (0 : ℂ) (4 / 3))ᶜ) ×ˢ ({(0 : ℂ)} : Set ℂ)))

/-- Model-space handle core `r₃⁺ ∪ h₂⁻ ∪ puncturedTorus` for `(dec, i₁, i₂)`. -/
def p181s3_r1_handleModel {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) : Set complexTwoSpace :=
  (dec.r₃ i₁ i₂).surface.image ∪ (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪ p181s3_r1_torusModel dec i₁ i₂

/-- Ambient handle core inside `M` for any `B : ∀ k, CdxS1GraftedBase P0 k`. -/
def p181s3_r1_handleCore {P0 : P1BStep3Prop181Step0Data C1 S0} (B : ∀ k, CdxS1GraftedBase P0 k)
    (h : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec)) : Set M :=
  (B h.1).T6.Φ '' p181s3_r1_handleModel (B h.1).dec h.2.1 h.2.2.1

/-- Closed torus-avoiding base obstacle `uniDual_baseRest ∪ r₃⁺.axisCircles` for `B`. -/
def p181s3_r1_Kavoid {P0 : P1BStep3Prop181Step0Data C1 S0} (B : ∀ k, CdxS1GraftedBase P0 k)
    (h : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec)) : Set M :=
  uniDual_baseRest (B h.1).T6 (B h.1).dec h.2.1 h.2.2.1 ∪
  (B h.1).T6.Φ '' (((B h.1).dec.r₃ h.2.1 h.2.2.1).surface.parametrization '' ((B h.1).dec.r₃ h.2.1 h.2.2.1).surface.sites.axisCircles)

private lemma r1_dual_isMinus {T : Tower} (dec : SixLevelTowerDecomp T)
    {i₁ : dec.r₁.Outlet} (i₂ : (dec.r₂ i₁).Outlet) (hp : dec.isPlus2 i₂ = true) :
    dec.isPlus2 (p1bStep3_dualStage2Outlet dec i₂) = false := by
  dsimp only [SixLevelTowerDecomp.isPlus2, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor] at hp ⊢
  cases h : i₂.1.2 <;> simp [h] at hp ⊢

private lemma r1_h2_sub_tower {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) : (dec.h₂ i₁ i₂).support ⊆ T.support :=
  ((congrArg Tower.support (dec.eq₂ i₁)).symm ▸ Tower.child_subset (dec.h₂ i₁) i₂).trans
    ((congrArg Tower.support dec.eq₁).symm ▸ Tower.child_subset dec.h₁ i₁)

private lemma r1_torusModel_sub_r2 {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    p181s3_r1_torusModel dec i₁ i₂ ⊆ (dec.r₂ i₁).surface.image := by
  rintro _ ⟨⟨s, w⟩, ⟨⟨t, ht, rfl⟩, hw⟩, rfl⟩
  have hw0 : w = 0 := hw; subst hw0
  exact ⟨_, (dec.r₂ i₁).surface.sites.torus_mem_surface i₂.1.1.2 t ht, rfl⟩

private lemma r1_farTorusModel_eq_cast {r₂ r₂' : TowerStage .uncapped} (hr : r₂ = r₂') (i₂ : r₂.Outlet) :
    r₂.surface.chart '' ((r₂.surface.sites.torusInclusion i₂.1.1.1 '' (diskInTorus '' ball (0 : ℂ) (4 / 3))ᶜ) ×ˢ ({(0 : ℂ)} : Set ℂ)) =
    r₂'.surface.chart '' ((r₂'.surface.sites.torusInclusion (hr ▸ i₂).1.1.1 '' (diskInTorus '' ball (0 : ℂ) (4 / 3))ᶜ) ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
  subst hr; rfl

private lemma r1_isPlus2_cast {r₂ r₂' : TowerStage .uncapped} (hr : r₂ = r₂') (o : r₂.Outlet) : (hr ▸ o).1.2 = o.1.2 := by subst hr; rfl
private lemma r1_outletCircle_cast {r₂ r₂' : TowerStage .uncapped} (hr : r₂ = r₂') (o : r₂.Outlet) :
    (r₂.outletCircle o).support = (r₂'.outletCircle (hr ▸ o)).support := by subst hr; rfl
private lemma r1_cast_symm_cast {r₂ r₂' : TowerStage .uncapped} (hr : r₂ = r₂') (o' : r₂'.Outlet) : hr ▸ (hr.symm ▸ o') = o' := by subst hr; rfl
private lemma r1_uncapped_support_sub_image (r₂ : TowerStage .uncapped) : r₂.support ⊆ r₂.surface.image := by
  intro x hx; rcases hx with h | ⟨h, _⟩
  · exact h
  · cases h

/-- The far handle torus core on a grafted base `B` agrees verbatim with `cdxS1_stage2TorusCore`. -/
theorem p181s3_r1_farTorusCore_eq_orig
    {P0 : P1BStep3Prop181Step0Data C1 S0} {k : OG.κ} (B : CdxS1GraftedBase P0 k)
    (i₁ : B.dec.r₁.Outlet) (i₂ : (B.dec.r₂ i₁).Outlet) :
    p181s3_r1_farTorusCore B.T6 B.dec i₁ i₂ =
      cdxS1_stage2TorusCore k (B.hr1_eq ▸ i₁) (B.hr2_eq i₁ ▸ i₂) := by
  unfold p181s3_r1_farTorusCore cdxS1_stage2TorusCore
  rw [r1_farTorusModel_eq_cast (B.hr2_eq i₁) i₂]
  refine (B.hΦ_eqOn_r1r2.mono ?_).image_eq
  rintro _ ⟨⟨s, w⟩, ⟨⟨t, ht, rfl⟩, hw⟩, rfl⟩
  have hw0 : w = 0 := hw; subst hw0
  have ht' : t ∈ puncturedTorus :=
    compl_subset_compl.mpr (image_mono (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4 / 3))) ht
  exact Or.inr (mem_iUnion.mpr ⟨B.hr1_eq ▸ i₁, _,
    ((S0.dec k).r₂ (B.hr1_eq ▸ i₁)).surface.sites.torus_mem_surface (B.hr2_eq i₁ ▸ i₂).1.1.2 t ht', rfl⟩)

/-- Every `(-)`-side Stage-2 subtree of any grafted base `B` stays inside `P0.U_clean`. -/
theorem p181s3_r1_minus_h2_sub_Uclean
    {P0 : P1BStep3Prop181Step0Data C1 S0} {k : OG.κ} (B : CdxS1GraftedBase P0 k)
    (i₁ : B.dec.r₁.Outlet) (i₂ : (B.dec.r₂ i₁).Outlet) (hm : B.dec.isPlus2 i₂ = false) :
    B.T6.Φ '' (B.dec.h₂ i₁ i₂).support ⊆ P0.U_clean k (B.hr1_eq ▸ i₁) := by
  let i₁' := B.hr1_eq ▸ i₁; let i₂' := B.hr2_eq i₁ ▸ i₂
  have hm' : (S0.dec k).isPlus2 i₂' = false := by
    dsimp only [SixLevelTowerDecomp.isPlus2] at hm ⊢
    rw [r1_isPlus2_cast (B.hr2_eq i₁) i₂]; exact hm
  have ha₁ : (Tower.attach B.dec.r₁ B.dec.h₁).Admissible := B.dec.eq₁ ▸ B.T6.admissible
  have ha₂ : (Tower.attach (B.dec.r₂ i₁) (B.dec.h₂ i₁)).Admissible := B.dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₁_old : (Tower.attach (S0.dec k).r₁ (S0.dec k).h₁).Admissible := (S0.dec k).eq₁ ▸ (C1.T6 k).admissible
  have ha₂_old : (Tower.attach ((S0.dec k).r₂ i₁') ((S0.dec k).h₂ i₁')).Admissible :=
    (S0.dec k).eq₂ i₁' ▸ ha₁_old.sub i₁'
  have hAtt_to_clean : ∀ x ∈ (B.dec.h₂ i₁ i₂).attachingBoundary.support,
      B.T6.Φ x ∈ P0.U_clean k i₁' := fun x hx => by
    have hx_out : x ∈ ((B.dec.r₂ i₁).outletCircle i₂).support := (ha₂.entry i₂).framedCircle_image_eq ▸ hx
    have hx_r2' : x ∈ ((S0.dec k).r₂ i₁').surface.image :=
      B.hr2_eq i₁ ▸ r1_uncapped_support_sub_image (B.dec.r₂ i₁) ((ha₂.contact i₂).symm ▸ hx).1
    have hx_out' : x ∈ (((S0.dec k).r₂ i₁').outletCircle i₂').support :=
      r1_outletCircle_cast (B.hr2_eq i₁) i₂ ▸ hx_out
    have hx_h2' : x ∈ ((S0.dec k).h₂ i₁' i₂').support :=
      ((ha₂_old.contact i₂').symm ▸ ((ha₂_old.entry i₂').framedCircle_image_eq.symm ▸ hx_out')).2
    rw [B.hΦ_eqOn_r1r2 (Or.inr (mem_iUnion.mpr ⟨i₁', hx_r2'⟩))]
    exact P0.U_clean_contains_minus k i₁' i₂' hm' ⟨x, hx_h2', rfl⟩
  have hW_h2 (o : (B.dec.r₂ i₁).Outlet) : (B.dec.h₂ i₁ o).support ⊆ B.T6.W :=
    (r1_h2_sub_tower B.dec i₁ o).trans (subset_union_left.trans B.T6.base_sub)
  have hW_r2 : (B.dec.r₂ i₁).surface.image ⊆ B.T6.W :=
    (((B.dec.r₂ i₁).body.trans ((congrArg Tower.support (B.dec.eq₂ i₁)).symm ▸ Tower.stage _)).trans
      ((congrArg Tower.support B.dec.eq₁).symm ▸ Tower.child_subset B.dec.h₁ i₁)).trans
        (subset_union_left.trans B.T6.base_sub)
  rintro y ⟨x, hx, rfl⟩
  have hx1 : x ∈ (B.dec.h₁ i₁).support :=
    (congrArg Tower.support (B.dec.eq₂ i₁)).symm ▸ Tower.child_subset (B.dec.h₂ i₁) i₂ hx
  rcases B.h1_sub i₁ ⟨x, hx1, rfl⟩ with ⟨z, hz, hzEq⟩ | hclean
  · rw [congrArg Tower.support ((S0.dec k).eq₂ i₁')] at hz
    rcases hz with hz_r2 | hz_ch
    · have hz_im : z ∈ ((S0.dec k).r₂ i₁').surface.image := r1_uncapped_support_sub_image _ hz_r2
      have hΦz : B.T6.Φ z = B.T6.Φ x :=
        (B.hΦ_eqOn_r1r2 (Or.inr (mem_iUnion.mpr ⟨i₁', hz_im⟩))).trans hzEq
      have hzx : z = x := B.T6.injective (hW_r2 (B.hr2_eq i₁ ▸ hz_im)) (hW_h2 i₂ hx) hΦz
      exact hAtt_to_clean x (ha₂.contact i₂ ▸ ⟨(B.dec.r₂ i₁).body (hzx ▸ (B.hr2_eq i₁ ▸ hz_im)), hx⟩)
    · rcases mem_iUnion.mp hz_ch with ⟨o', ho'⟩
      by_cases hp' : (S0.dec k).isPlus2 o' = true
      · let o : (B.dec.r₂ i₁).Outlet := (B.hr2_eq i₁).symm ▸ o'
        have hp : B.dec.isPlus2 o = true := by
          dsimp only [SixLevelTowerDecomp.isPlus2] at hp' ⊢
          rw [r1_isPlus2_cast (B.hr2_eq i₁).symm o']; exact hp'
        have him : (C1.T6 k).Φ z ∈ B.T6.Φ '' (B.dec.h₂ i₁ o).support := by
          rw [B.hPlus_h2_img_eq i₁ o hp, r1_cast_symm_cast (B.hr2_eq i₁) o']; exact ⟨z, ho', rfl⟩
        rcases him with ⟨w, hw, hwEq⟩
        have hwx : w = x := B.T6.injective (hW_h2 o hw) (hW_h2 i₂ hx) (hwEq.trans hzEq)
        have ho_ne : i₂ ≠ o := fun h => by rw [h, hp] at hm; exact Bool.false_ne_true hm.symm
        by_cases hxb : x ∈ (B.dec.h₂ i₁ i₂).attachingBoundary.support
        · exact hAtt_to_clean x hxb
        · exact (Set.disjoint_left.mp (ha₂.sibling_interior_disjoint ho_ne) ⟨hx, hxb⟩ (hwx ▸ hw)).elim
      · exact hzEq ▸ P0.U_clean_contains_minus k i₁' o' (Bool.eq_false_iff.mpr hp') ⟨z, ho', rfl⟩
  · exact hclean

/-- Collar-and-`L` shrinkage inherited directly by any grafted base `B`. -/
theorem p181s3_r1_collarLShrunk
    (hCol : P1BStep3CollarAndLShrunk C1)
    {P0 : P1BStep3Prop181Step0Data C1 S0} {k : OG.κ} (B : CdxS1GraftedBase P0 k)
    (i₁ : B.dec.r₁.Outlet) :
    Disjoint (range B.T6.collar.collarMap ∪ B.T6.Φ '' B.T6.L)
      (B.T6.Φ '' (B.dec.h₁ i₁).support) := by
  have hCL : range B.T6.collar.collarMap ∪ B.T6.Φ '' B.T6.L ⊆
      range (C1.T6 k).collar.collarMap ∪ (C1.T6 k).Φ '' (C1.T6 k).L :=
    union_subset (B.hCol_eq ▸ subset_union_left) (B.hL_img_sub.trans subset_union_right)
  refine Disjoint.mono hCL (B.h1_sub i₁) (Disjoint.union_right (hCol k (S0.dec k) (B.hr1_eq ▸ i₁)) ?_)
  refine (P0.U_clean_disj_r1_L_col k (B.hr1_eq ▸ i₁)).symm.mono ?_ subset_closure
  rintro x (hxC | hxL); exact Or.inr hxC; exact Or.inl (image_mono subset_union_right hxL)

/-- Complete static properties of `p181s3_r1_Kavoid` for any grafted base `B`. -/
theorem p181s3_r1_Kavoid_props
    (hCol : P1BStep3CollarAndLShrunk C1)
    {P0 : P1BStep3Prop181Step0Data C1 S0} (B : ∀ k, CdxS1GraftedBase P0 k)
    (h : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec)) :
    let T6 := (B h.1).T6; let dec := (B h.1).dec
    let i₁ := h.2.1; let i₂ := h.2.2.1; let i₂d := p1bStep3_dualStage2Outlet dec i₂
    IsClosed (p181s3_r1_Kavoid B h) ∧
    Disjoint (p181s3_r1_Kavoid B h) (T6.Φ '' p181s3_r1_torusModel dec i₁ i₂) ∧
    Disjoint (p181s3_r1_Kavoid B h) (T6.Φ '' (dec.h₂ i₁ i₂d).support) ∧
    T6.baseCarrier \ T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆
      p181s3_r1_Kavoid B h ∪ (T6.Φ '' (dec.h₂ i₁ i₂d).support ∪ T6.Φ '' (dec.r₂ i₁).surface.image) ∧
    (⋃ i₃ : (dec.r₃ i₁ i₂).Outlet, T6.Φ '' (dec.h₃ i₁ i₂ i₃).support) ∪
      T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.axisCircles) ⊆
      p181s3_r1_Kavoid B h := by
  intro T6 dec i₁ i₂ i₂d
  obtain ⟨hRest_cl, hRest_tor, hRest_h2d, hBase_part⟩ :=
    uniDual_baseRest_props T6 dec i₁ i₂ (p181s3_r1_collarLShrunk hCol (B h.1) i₁)
  obtain ⟨hAx_cpt, _, hAx_r2, hAx_h2d⟩ := uniDual_03C2B_r3_axisCircles_props T6 dec i₁ i₂
  refine ⟨hRest_cl.union hAx_cpt.isClosed,
    Disjoint.union_left hRest_tor (hAx_r2.mono_right (image_mono (r1_torusModel_sub_r2 dec i₁ i₂))),
    Disjoint.union_left hRest_h2d hAx_h2d, ?_, ?_⟩
  · intro y ⟨hyB, hnr3⟩
    rcases hBase_part hyB with ((hR | hh) | hr2) | hr3
    · exact Or.inl (Or.inl hR)
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr hr2)
    · exact (hnr3 hr3).elim
  · refine union_subset (iUnion_subset fun i₃ => ?_) subset_union_right
    rintro _ ⟨x, hx, rfl⟩
    exact Or.inl (Or.inr ⟨x, Or.inr (mem_iUnion.mpr ⟨i₃, hx⟩), rfl⟩)

private lemma r1_handleModel_sub_tower {k : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D H5.U k) (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    p181s3_r1_handleModel dec i₁ i₂ ⊆ T6.tower.support :=
  (uniDual_03B1_dualCore_pre_sub_h1_int T6 dec i₁ i₂).trans fun _ hx =>
    (dec.eq₁.symm ▸ Tower.child_subset dec.h₁ i₁) hx.1

private lemma r1_handleModel_disj_sameTower {k : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D H5.U k) (dec : SixLevelTowerDecomp T6.tower)
    {i₁ j₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet} {j₂ : (dec.r₂ j₁).Outlet}
    (h1 : dec.isPlus2 i₂ = true) (h2 : dec.isPlus2 j₂ = true)
    (hne : (⟨i₁, i₂⟩ : Σ a : dec.r₁.Outlet, (dec.r₂ a).Outlet) ≠ ⟨j₁, j₂⟩)
    {j₂' : (dec.r₂ j₁).Outlet} (hsite : j₂'.1.1 = j₂.1.1) :
    Disjoint (T6.Φ '' p181s3_r1_handleModel dec i₁ i₂) (T6.Φ '' p181s3_r1_handleModel dec j₁ j₂') := by
  rw [Set.disjoint_left]; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
  have hxEq : x₁ = x₂ := T6.injective
    ((r1_handleModel_sub_tower T6 dec i₁ i₂).trans (subset_union_left.trans T6.base_sub) hx₁)
    ((r1_handleModel_sub_tower T6 dec j₁ j₂').trans (subset_union_left.trans T6.base_sub) hx₂) hEq.symm
  subst hxEq
  by_cases hi1 : i₁ = j₁
  · subst hi1
    have hi2_ne : i₂ ≠ j₂ := fun he => hne (by subst he; rfl)
    have hfac : i₂.1.2 = j₂.1.2 := by
      dsimp only [SixLevelTowerDecomp.isPlus2] at h1 h2
      cases hf1 : i₂.1.2 <;> cases hf2 : j₂.1.2 <;> simp [hf1, hf2] at h1 h2 ⊢
    have hp_ne : i₂.1.1 ≠ j₂'.1.1 := fun hp => hi2_ne (Subtype.ext (Prod.ext (hp.trans hsite) hfac))
    exact Set.disjoint_left.mp (uniDual_03B1_dualCore_pre_disj_same_r2 T6 dec i₁ hp_ne) hx₁ hx₂
  · have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
    exact Set.disjoint_left.mp (ha₁.2.2.2 hi1)
      (uniDual_03B1_dualCore_pre_sub_h1_int T6 dec i₁ i₂ hx₁)
      (uniDual_03B1_dualCore_pre_sub_h1_int T6 dec j₁ j₂' hx₂)

private lemma r1_handleCore_props {P0 : P1BStep3Prop181Step0Data C1 S0}
    (B : ∀ k, CdxS1GraftedBase P0 k) :
    let H := P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec)
    (∀ h : H, IsCompact (p181s3_r1_handleCore B h)) ∧
    (∀ h : H, p181s3_r1_handleCore B h ⊆ (B h.1).T6.Φ '' (B h.1).T6.W) ∧
    (∀ h : H, p181s3_r1_handleCore B h ⊆ (B h.1).T6.baseCarrier) ∧
    Pairwise (fun h₁ h₂ : H => Disjoint (p181s3_r1_handleCore B h₁) (p181s3_r1_handleCore B h₂)) ∧
    (∀ h₁ h₂ : H, h₁ ≠ h₂ →
      Disjoint (p181s3_r1_handleCore B h₁) ((B h₂.1).T6.Φ '' ((B h₂.1).dec.h₂ h₂.2.1 h₂.2.2.1).support)) ∧
    (∀ (h : H) (l : OG.κ) (t : {t : (B l).T6.tower.Terminal // (B l).dec.isPlusTerminal t = true}),
      Disjoint (p181s3_r1_handleCore B h) (range ((B l).cap7_pos t).disc.disc.core)) := by
  intro H
  have hSubW (h : H) : p181s3_r1_handleCore B h ⊆ (B h.1).T6.Φ '' (B h.1).T6.W :=
    image_mono ((r1_handleModel_sub_tower (B h.1).T6 (B h.1).dec h.2.1 h.2.2.1).trans
      (subset_union_left.trans (B h.1).T6.base_sub))
  have hSubBase (h : H) : p181s3_r1_handleCore B h ⊆ (B h.1).T6.baseCarrier :=
    (image_mono ((r1_handleModel_sub_tower (B h.1).T6 (B h.1).dec h.2.1 h.2.2.1).trans
      subset_union_left)).trans subset_union_left
  refine ⟨fun h => ?_, hSubW, hSubBase, fun h₁ h₂ hne => ?_, fun h₁ h₂ hne => ?_, fun h l t => ?_⟩
  · let T6 := (B h.1).T6; let dec := (B h.1).dec; let r₂ := dec.r₂ h.2.1
    have hKtor : IsCompact (p181s3_r1_torusModel dec h.2.1 h.2.2.1) := by
      have h1 : IsCompact (r₂.surface.sites.torusInclusion h.2.2.1.1.1.1 '' puncturedTorus) :=
        isCompact_puncturedTorus.image_of_continuousOn
          ((r₂.surface.sites.diffeoOn_torusInclusion h.2.2.1.1.1.2).cont.mono puncturedTorus_subset_chart)
      exact (h1.prod isCompact_singleton).image_of_continuousOn
        (r₂.surface.diffeoOn.cont.mono fun ⟨a, w⟩ ⟨⟨t, ht, ha⟩, hw⟩ =>
          ⟨ha ▸ r₂.surface.sites.torus_mem_surface h.2.2.1.1.1.2 t ht, hw⟩)
    exact (((dec.r₃ h.2.1 h.2.2.1).surface.isCompact_image.union
      (dec.h₂ h.2.1 (p1bStep3_dualStage2Outlet dec h.2.2.1)).compact_support).union hKtor).image_of_continuousOn
      (T6.smooth.continuousOn.mono ((r1_handleModel_sub_tower T6 dec h.2.1 h.2.2.1).trans
        (subset_union_left.trans T6.base_sub)))
  · by_cases hl : h₁.1 = h₂.1
    · rcases h₁ with ⟨l₁, i₁, ⟨a, ha⟩⟩; rcases h₂ with ⟨l₂, j₁, ⟨b, hb⟩⟩; dsimp only at hl; subst hl
      exact r1_handleModel_disj_sameTower (B l₁).T6 (B l₁).dec ha hb (fun he => hne (by cases he; rfl)) rfl
    · exact (p1bStep3_t6_baseCarrier_pairwise_disjoint (fun k => (B k).T6) hl).mono (hSubBase h₁) (hSubBase h₂)
  · by_cases hl : h₁.1 = h₂.1
    · rcases h₁ with ⟨l₁, i₁, ⟨a, ha⟩⟩; rcases h₂ with ⟨l₂, j₁, ⟨b, hb⟩⟩; dsimp only at hl; subst hl
      let dec := (B l₁).dec; let j₂d := p1bStep3_dualStage2Outlet dec b
      have hSub : (dec.h₂ j₁ b).support ⊆ p181s3_r1_handleModel dec j₁ j₂d := by
        unfold p181s3_r1_handleModel; rw [p1bStep3_uniDual_dualStage2Outlet_invol]
        exact subset_union_right.trans subset_union_left
      exact (r1_handleModel_disj_sameTower (B l₁).T6 dec ha hb (j₂' := j₂d)
        (fun he => hne (by cases he; rfl)) rfl).mono_right (image_mono hSub)
    · exact (H5.U_pw hl).mono ((hSubW h₁).trans (B h₁.1).T6.image_sub)
        ((image_mono ((r1_h2_sub_tower (B h₂.1).dec h₂.2.1 h₂.2.2.1).trans
          (subset_union_left.trans (B h₂.1).T6.base_sub))).trans (B h₂.1).T6.image_sub)
  · by_cases hl : h.1 = l
    · rcases h with ⟨k, i₁, i₂⟩; dsimp only at hl; subst hl
      let T6 := (B k).T6; let dec := (B k).dec; let t₀ := (B k).ePlusTerm t
      rw [Set.disjoint_right]; rintro _ ⟨v, rfl⟩ hK
      by_cases hv : ‖(v : Euc2)‖ < 1
      · rcases (B k).hbase_sub (hSubBase ⟨k, i₁, i₂⟩ hK) with hOld | hU
        · rw [(B k).hcap7_pos_core t v] at hOld
          exact Set.disjoint_left.mp (S0.cap7_open_base k t₀.1 k)
            ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hv, rfl⟩ hOld
        · rcases mem_iUnion.mp hU with ⟨j₁, hj₁⟩
          exact Set.disjoint_left.mp (P0.U_clean_disj_own_plus_cap7 k j₁ t₀.1 t₀.2)
            (subset_closure hj₁) ⟨v, ((B k).hcap7_pos_core t v).symm⟩
      · have hv1 : ‖(v : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hv)
        let zc : ℂ := complexToEuc2CLE_A8.symm v.1
        have hzc_att : (zc, (0 : ℂ)) ∈ attachingCircle :=
          attachingCircle_iff.mpr ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact hv1, rfl⟩
        have hcol := ((B k).cap7_pos t).collar.self_of_nhdsSet hzc_att
        have h4 : complexTwoToEuc4CLE_A8 (zc, 0) = euc2ProdToEuc4 (v.1, 0) := by
          rw [complexTwoToEuc4CLE_A8_apply, map_zero]
          exact congrArg euc2ProdToEuc4 (Prod.ext (complexToEuc2CLE_A8.apply_symm_apply v.1) rfl)
        change T6.Φ ((T6.tower.terminalBoundary t.1).chart (zc, 0)) =
          ((B k).cap7_pos t).disc.disc.extMap (complexTwoToEuc4CLE_A8 (zc, 0)) at hcol
        rw [h4] at hcol
        have hcol' : T6.Φ ((T6.tower.terminalBoundary t.1).chart (zc, 0)) = ((B k).cap7_pos t).disc.disc.core v :=
          hcol.trans (((B k).cap7_pos t).disc.disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩))
        let x₀ := (T6.tower.terminalBoundary t.1).chart (zc, 0)
        have hx₀ : x₀ ∈ (T6.tower.terminalBoundary t.1).support := ⟨_, hzc_att, rfl⟩
        rcases hK with ⟨y, hy, hyEq⟩
        have he := T6.injective
          ((r1_handleModel_sub_tower T6 dec i₁ i₂.1).trans (subset_union_left.trans T6.base_sub) hy)
          ((T6.tower.outlet_subset t.1).trans (subset_union_left.trans T6.base_sub) hx₀) (hyEq.trans hcol'.symm)
        have hterm := uniDual_terminalBoundary_disj_r2_r3_h2d T6 dec i₁ i₂.1 t.1
        refine Set.disjoint_left.mp (Disjoint.union_left (Disjoint.union_left hterm.2.1.symm ?_)
          (hterm.1.symm.mono_left (r1_torusModel_sub_r2 dec i₁ i₂.1))) (he ▸ hy) hx₀
        have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
        let s := dec.terminalToSigma t.1; let i₂d := p1bStep3_dualStage2Outlet dec i₂.1
        by_cases h1 : s.1.1 = i₁
        · have h2 : s.1.2.1 ≠ h1.symm ▸ i₂d := fun heq => by
            have hpl : dec.isPlus2 s.1.2.1 = true := t.2
            have hm : dec.isPlus2 (h1.symm ▸ i₂d) = false := by cases h1; exact r1_dual_isMinus dec i₂.1 i₂.2
            rw [heq, hm] at hpl; exact Bool.false_ne_true hpl
          cases h1
          exact ((dec.eq₂ s.1.1 ▸ ha₁.sub s.1.1).sibling_interior_disjoint h2).symm.mono_right
            (s2p1_term_sub_h2_int dec T6.admissible t.1)
        · exact (ha₁.sibling_interior_disjoint h1).symm.mono
            (dec.eq₂ i₁ ▸ Tower.child_subset (dec.h₂ i₁) i₂d) (s2p1_term_sub_h1_int dec T6.admissible t.1)
    · have hCoreEq : range ((B l).cap7_pos t).disc.disc.core =
          range (S0.cap7_gp l ((B l).ePlusTerm t).1).disc.disc.core := by
        ext y; simp [(B l).hcap7_pos_core t]
      rw [hCoreEq]
      refine Disjoint.mono_left ((hSubBase h).trans (B h.1).hbase_sub) (Disjoint.union_left ?_ ?_)
      · exact (S0.cap7_foreign_base l ((B l).ePlusTerm t).1 h.1 (Ne.symm hl)).symm.mono_right
          (S0.cap7_gp l ((B l).ePlusTerm t).1).disc.disc.range_core_subset
      · exact disjoint_iUnion_left.mpr fun j₁ =>
          (P0.U_clean_disj_for_cap7 h.1 j₁ l hl _).mono_left subset_closure

/-! ## Section 2 — Master Section-(B) + `W_h` Room Package & Unconditional Constructor -/

/-- **Lane R1 Part 01 Output (`P1BStep3P181S3_R1_HandleRoomsData`)**:
Complete Section (B) (`S_raw_thin`) + all `W_h`, `U_room`, `U_minus`, `K_avoid_tor` handle-room
infrastructure over any `B : ∀ k, CdxS1GraftedBase P0 k` (`CdxS1_02`), providing room for `R2` and `R3`. -/
structure P1BStep3P181S3_R1_HandleRoomsData
    (P0 : P1BStep3Prop181Step0Data C1 S0) (B : ∀ k, CdxS1GraftedBase P0 k) where
  S_raw_thin : ∀ k (i₁ : (S0.dec k).r₁.Outlet), P1BStep3Stage2DualSphere (C1.T6 k) (S0.dec k) i₁
  hSraw_thin_car : ∀ k i₁, (S_raw_thin k i₁).closedCarrier ⊆ (P0.S_raw k i₁).closedCarrier
  hSraw_thin_mvf : ∀ k i₁, (S_raw_thin k i₁).mvfClosedCarrier ⊆ (P0.S_raw k i₁).mvfClosedCarrier
  hSraw_thin_in_W : ∀ k (i₁ : (S0.dec k).r₁.Outlet),
    range (S_raw_thin k i₁).F_patch.framing ∪ range (S_raw_thin k i₁).M0.disc.framing ∪
      closure (S_raw_thin k i₁).V_seam ⊆ (B k).T6.Φ '' (B k).T6.W
  P0_thin : P1BStep3Prop181Step0Data C1 S0
  hP0_thin_Sraw : P0_thin.S_raw = S_raw_thin
  hP0_thin_Uclean : P0_thin.U_clean = P0.U_clean
  hP0_thin_Wpi1 : P0_thin.W_pi1_clean = P0.W_pi1_clean
  Z_Sraw : Set M
  hZSraw_eq : Z_Sraw = ⋃ a : (Σ l : OG.κ, (S0.dec l).r₁.Outlet), (S_raw_thin a.1 a.2).closedCarrier
  hZSraw_closed : IsClosed Z_Sraw
  hZSraw_disj_farTor : ∀ h : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec),
    Disjoint Z_Sraw (p181s3_r1_farTorusCore (B h.1).T6 (B h.1).dec h.2.1 h.2.2.1)
  hZSraw_disj_r3 : ∀ h : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec),
    Disjoint Z_Sraw ((B h.1).T6.Φ '' ((B h.1).dec.r₃ h.2.1 h.2.2.1).surface.image)
  hZSraw_disj_Uclean : ∀ l j₁, Disjoint Z_Sraw (closure (P0.U_clean l j₁))
  U_room : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec) → Set M
  U_minus : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec) → Set M
  K_avoid_tor : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec) → Set M
  hUroom_open : ∀ h, IsOpen (U_room h)
  hUroom_cpt : ∀ h, IsCompact (closure (U_room h))
  hUroom_cl_sub_H5U : ∀ h, closure (U_room h) ⊆ H5.U h.1
  hUroom_obs : ∀ h, Disjoint (U_room h) OG.obstacleWExt
  hUroom_cl_pw : Pairwise fun h₁ h₂ => Disjoint (closure (U_room h₁)) (closure (U_room h₂))
  hUroom_core : ∀ h, p181s3_r1_handleCore B h ⊆ U_room h
  hUroom_disj_cap7 : ∀ h l t, Disjoint (closure (U_room h)) (range ((B l).cap7_pos t).disc.disc.core)
  hUroom_disj_other_h2 : ∀ h₁ h₂, h₁ ≠ h₂ →
    Disjoint (closure (U_room h₁)) ((B h₂.1).T6.Φ '' ((B h₂.1).dec.h₂ h₂.2.1 h₂.2.2.1).support)
  hKavoid_closed : ∀ h, IsClosed (K_avoid_tor h)
  hKavoid_disj_tor : ∀ h,
    Disjoint (K_avoid_tor h) ((B h.1).T6.Φ '' p181s3_r1_torusModel (B h.1).dec h.2.1 h.2.2.1)
  hKavoid_base_sub : ∀ h,
    (B h.1).T6.baseCarrier \ (B h.1).T6.Φ '' ((B h.1).dec.r₃ h.2.1 h.2.2.1).surface.image ⊆
      K_avoid_tor h ∪ ((B h.1).T6.Φ '' ((B h.1).dec.h₂ h.2.1
        (p1bStep3_dualStage2Outlet (B h.1).dec h.2.2.1)).support ∪
        (B h.1).T6.Φ '' ((B h.1).dec.r₂ h.2.1).surface.image)
  hKavoid_h3ax_sub : ∀ h,
    (⋃ i₃ : ((B h.1).dec.r₃ h.2.1 h.2.2.1).Outlet,
        (B h.1).T6.Φ '' ((B h.1).dec.h₃ h.2.1 h.2.2.1 i₃).support) ∪
      (B h.1).T6.Φ '' (((B h.1).dec.r₃ h.2.1 h.2.2.1).surface.parametrization ''
        ((B h.1).dec.r₃ h.2.1 h.2.2.1).surface.sites.axisCircles) ⊆ K_avoid_tor h
  hUminus_open : ∀ h, IsOpen (U_minus h)
  hUminus_sub_Uroom : ∀ h, U_minus h ⊆ U_room h
  hUminus_sub_Uclean : ∀ h, U_minus h ⊆ P0.U_clean h.1 ((B h.1).hr1_eq ▸ h.2.1)
  hUminus_h2d : ∀ h,
    (B h.1).T6.Φ '' ((B h.1).dec.h₂ h.2.1 (p1bStep3_dualStage2Outlet (B h.1).dec h.2.2.1)).support ⊆ U_minus h
  hUminus_disj_Kavoid : ∀ h, Disjoint (K_avoid_tor h) (U_minus h)
  hUminus_disj_ZSraw : ∀ h, Disjoint Z_Sraw (U_minus h)
  W_h : P181S3PlusHdl (fun k => (B k).T6) (fun k => (B k).dec) → Set M
  hWh_eq : ∀ h, W_h h = U_room h \ Z_Sraw
  hWh_open : ∀ h, IsOpen (W_h h)
  hWh_cpt : ∀ h, IsCompact (closure (W_h h))
  hWh_cl_sub_H5U : ∀ h, closure (W_h h) ⊆ H5.U h.1
  hWh_sub_H5U : ∀ h, W_h h ⊆ H5.U h.1
  hWh_obs : ∀ h, Disjoint (W_h h) OG.obstacleWExt
  hWh_pw : Pairwise fun h₁ h₂ => Disjoint (W_h h₁) (W_h h₂)
  hWh_cl_pw : Pairwise fun h₁ h₂ => Disjoint (closure (W_h h₁)) (closure (W_h h₂))
  hWh_disj_Sraw : ∀ h l j₁, Disjoint (W_h h) (S_raw_thin l j₁).closedCarrier
  hWh_disj_cap7 : ∀ h l t, Disjoint (W_h h) (range ((B l).cap7_pos t).disc.disc.core)
  hWh_disj_other_h2 : ∀ h₁ h₂, h₁ ≠ h₂ →
    Disjoint (W_h h₁) ((B h₂.1).T6.Φ '' ((B h₂.1).dec.h₂ h₂.2.1 h₂.2.2.1).support)
  hWh_contains_r3 : ∀ h, (B h.1).T6.Φ '' ((B h.1).dec.r₃ h.2.1 h.2.2.1).surface.image ⊆ W_h h
  hWh_contains_Uminus : ∀ h, U_minus h ⊆ W_h h
  hWh_contains_farTor : ∀ h, p181s3_r1_farTorusCore (B h.1).T6 (B h.1).dec h.2.1 h.2.2.1 ⊆ W_h h

set_option maxHeartbeats 2400000 in
/-- **Unconditional Section-(B) + `W_h` Handle-Room Constructor (`p1bStep3_p181s3_r1_build_handleRooms`)**:
Builds `S_raw_thin`, `Z_Sraw`, `U_room`, `U_minus`, `K_avoid_tor`, and `W_h := U_room \ Z_Sraw`
over any grafted base `B : ∀ k, CdxS1GraftedBase P0 k` (`CdxS1_02`). -/
theorem p1bStep3_p181s3_r1_build_handleRooms
    (hCol : P1BStep3CollarAndLShrunk C1) (P0 : P1BStep3Prop181Step0Data C1 S0)
    (B : ∀ k, CdxS1GraftedBase P0 k) : Nonempty (P1BStep3P181S3_R1_HandleRoomsData P0 B) := by
  classical
  let T6₁ := fun k => (B k).T6; let dec₁ := fun k => (B k).dec
  let H := P181S3PlusHdl T6₁ dec₁
  let CapIdx := Σ l : OG.κ, {t : (T6₁ l).tower.Terminal // (dec₁ l).isPlusTerminal t = true}
  obtain ⟨S_raw_thin, hCar, hMvf, hInW, hDisjTor⟩ := cdxS1_rich_thin_raw_family P0 B
  let P0_thin : P1BStep3Prop181Step0Data C1 S0 :=
    { P0 with
      S_raw := S_raw_thin
      S_raw_foreign_base := fun k i₁ l hne => (P0.S_raw_foreign_base k i₁ l hne).mono_left (hCar k i₁)
      S_raw_MVF_disj_cap7 := fun k i₁ l t => (P0.S_raw_MVF_disj_cap7 k i₁ l t).mono_left (hMvf k i₁)
      S_raw_MVF_disj_h2 := fun k i₁ i₁' i₂ => (P0.S_raw_MVF_disj_h2 k i₁ i₁' i₂).mono_left (hMvf k i₁)
      S_raw_mixed := fun k i₁ x hx => P0.S_raw_mixed k i₁ x (hCar k i₁ hx)
      U_clean_disj_Sraw := fun k i₁ l j₁ => (P0.U_clean_disj_Sraw k i₁ l j₁).mono_right (hCar l j₁) }
  let Z_Sraw : Set M := ⋃ a : (Σ l : OG.κ, (S0.dec l).r₁.Outlet), (S_raw_thin a.1 a.2).closedCarrier
  have hZSraw_cl : IsClosed Z_Sraw := by
    have : ∀ l : OG.κ, Finite (S0.dec l).r₁.Outlet := fun _ => inferInstance
    exact (p1bStep3_mixedRad_finitePerK_locallyFinite C1.T6 (I := fun l => (S0.dec l).r₁.Outlet)
      (m_eps := 1) (m_del := 4) (by omega) (by omega) (fun l j => (S_raw_thin l j).closedCarrier)
      (fun l j _ hx => P0_thin.S_raw_mixed l j _ hx)).isClosed_iUnion
      (fun a => (S_raw_thin a.1 a.2).isCompact_closedCarrier.isClosed)
  have hZSraw_farTor (h : H) : Disjoint Z_Sraw (p181s3_r1_farTorusCore (T6₁ h.1) (dec₁ h.1) h.2.1 h.2.2.1) := by
    rw [p181s3_r1_farTorusCore_eq_orig (B h.1) h.2.1 h.2.2.1]
    exact disjoint_iUnion_left.mpr fun a => hDisjTor a.1 a.2 h.1 _ _
  have hZSraw_r3 (h : H) : Disjoint Z_Sraw ((T6₁ h.1).Φ '' ((dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image) := by
    have hr3_h2 : (T6₁ h.1).Φ '' ((dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image ⊆
        (C1.T6 h.1).Φ '' ((S0.dec h.1).h₂ ((B h.1).hr1_eq ▸ h.2.1) ((B h.1).hr2_eq h.2.1 ▸ h.2.2.1)).support := by
      rw [← (B h.1).hPlus_h2_img_eq h.2.1 h.2.2.1 h.2.2.2]
      exact image_mono (((dec₁ h.1).r₃ h.2.1 h.2.2.1).body.trans
        ((congrArg Tower.support ((dec₁ h.1).eq₃ h.2.1 h.2.2.1)).symm ▸ Tower.stage _))
    have hsub_base : (C1.T6 h.1).Φ '' ((S0.dec h.1).h₂ ((B h.1).hr1_eq ▸ h.2.1)
        ((B h.1).hr2_eq h.2.1 ▸ h.2.2.1)).support ⊆ (C1.T6 h.1).baseCarrier :=
      (image_mono ((r1_h2_sub_tower (S0.dec h.1) _ _).trans subset_union_left)).trans subset_union_left
    refine (disjoint_iUnion_left.mpr fun a => ?_).mono_right hr3_h2
    by_cases hkl : a.1 = h.1
    · rcases a with ⟨l, j₁⟩; dsimp only at hkl; subst l
      let S := S_raw_thin h.1 j₁
      exact (Disjoint.union_left (S.Δ_clV_disj_base.mono subset_union_left hsub_base)
        (P0_thin.S_raw_MVF_disj_h2 h.1 j₁ _ _)).mono_left fun _ hx =>
          hx.elim (fun h1 => h1.elim (fun h2 => h2.elim Or.inl (fun hM => Or.inr (Or.inl (Or.inl hM))))
            (fun hV => Or.inr (Or.inl (Or.inr hV)))) (fun hF => Or.inr (Or.inr hF))
    · exact (P0_thin.S_raw_foreign_base a.1 a.2 h.1 hkl).mono_right hsub_base
  have hZSraw_Uclean (l : OG.κ) (j₁ : (S0.dec l).r₁.Outlet) : Disjoint Z_Sraw (closure (P0.U_clean l j₁)) :=
    disjoint_iUnion_left.mpr fun a => (P0_thin.U_clean_disj_Sraw l j₁ a.1 a.2).symm
  obtain ⟨hKc_cpt, hKc_W, _, hKc_pw, hKc_other, hKc_cap⟩ := r1_handleCore_props B
  let I (k : OG.κ) := Σ i₁ : (dec₁ k).r₁.Outlet, {i₂ : ((dec₁ k).r₂ i₁).Outlet // (dec₁ k).isPlus2 i₂ = true}
  have : ∀ k, Finite (I k) := fun k => by
    have : Finite (dec₁ k).r₁.Outlet := inferInstance
    have : ∀ i₁, Finite ((dec₁ k).r₂ i₁).Outlet := fun _ => inferInstance; infer_instance
  let Hplus (h : H) : Set M := (T6₁ h.1).Φ '' ((dec₁ h.1).h₂ h.2.1 h.2.2.1).support
  have hHplus_W (h : H) : Hplus h ⊆ (T6₁ h.1).Φ '' (T6₁ h.1).W :=
    image_mono ((r1_h2_sub_tower (dec₁ h.1) h.2.1 h.2.2.1).trans (subset_union_left.trans (T6₁ h.1).base_sub))
  have hHplus_cpt (h : H) : IsCompact (Hplus h) :=
    ((dec₁ h.1).h₂ h.2.1 h.2.2.1).compact_support.image_of_continuousOn
      ((T6₁ h.1).smooth.continuousOn.mono ((r1_h2_sub_tower (dec₁ h.1) h.2.1 h.2.2.1).trans
        (subset_union_left.trans (T6₁ h.1).base_sub)))
  have hKlf : LocallyFinite (p181s3_r1_handleCore B) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite T6₁ (I := I) (m_eps := 0) (m_del := 1) (by omega) (by omega)
      (fun k p => p181s3_r1_handleCore B ⟨k, p⟩)
      (fun k p _ hx => p1bStep3_mixedChain_of_mem_H5U (T6₁ k) ((T6₁ k).image_sub (hKc_W ⟨k, p⟩ hx)))
  have hHlf : LocallyFinite Hplus :=
    p1bStep3_mixedRad_finitePerK_locallyFinite T6₁ (I := I) (m_eps := 0) (m_del := 1) (by omega) (by omega)
      (fun k p => Hplus ⟨k, p⟩)
      (fun k p _ hx => p1bStep3_mixedChain_of_mem_H5U (T6₁ k) ((T6₁ k).image_sub (hHplus_W ⟨k, p⟩ hx)))
  let J (k : OG.κ) := {t : (T6₁ k).tower.Terminal // (dec₁ k).isPlusTerminal t = true}
  have : ∀ k, Finite (J k) := fun k => by have : Finite (T6₁ k).tower.Terminal := inferInstance; infer_instance
  let Zcap : Set M := ⋃ a : CapIdx, range ((B a.1).cap7_pos a.2).disc.disc.core
  have hZcap_cl : IsClosed Zcap :=
    (p1bStep3_mixedRad_finitePerK_locallyFinite T6₁ (I := J) (m_eps := 1) (m_del := 1) (by omega) (by omega)
      (fun k t => range ((B k).cap7_pos t).disc.disc.core) (fun k t _ hx => by
        rw [(B k).hCol_eq]
        have heq : range ((B k).cap7_pos t).disc.disc.core =
            range (S0.cap7_gp k ((B k).ePlusTerm t).1).disc.disc.core := by ext y; simp [(B k).hcap7_pos_core t]
        exact routeB_cap7_gp_mixedChain_1_1 S0 k ((B k).ePlusTerm t).1 (heq ▸ hx))).isClosed_iUnion
      fun a => (isCompact_range ((B a.1).cap7_pos a.2).disc.disc.core.continuous).isClosed
  let Zother (h : H) : Set M := ⋃ j : {j : H // j ≠ h}, Hplus j.1
  have hZother_cl (h : H) : IsClosed (Zother h) :=
    (hHlf.comp_injective Subtype.val_injective).isClosed_iUnion fun j => (hHplus_cpt j.1).isClosed
  obtain ⟨U₀, hU₀_o, hKU₀, hU₀_pw⟩ :=
    p1bStep3_lf_compact_disjoint_open_nbhds (p181s3_r1_handleCore B) hKc_cpt hKc_pw hKlf
  choose U_room hUroom_o hCore_U hUroom_cpt hUroom_cl using fun h : H =>
    routeB_exists_open_closure_subset (hKc_cpt h)
      (((hU₀_o h).inter (H5.U_open h.1)).sdiff (hZcap_cl.union (hZother_cl h))) fun x hx => by
        refine ⟨⟨hKU₀ h hx, (T6₁ h.1).image_sub (hKc_W h hx)⟩, ?_⟩
        rintro (hc | ho)
        · rcases mem_iUnion.mp hc with ⟨a, ha⟩; exact Set.disjoint_left.mp (hKc_cap h a.1 a.2) hx ha
        · rcases mem_iUnion.mp ho with ⟨j, hj⟩; exact Set.disjoint_left.mp (hKc_other h j.1 (Ne.symm j.2)) hx hj
  let K_avoid_tor (h : H) : Set M := p181s3_r1_Kavoid B h; have hKprops (h : H) := p181s3_r1_Kavoid_props hCol B h
  let U_minus (h : H) : Set M := (U_room h ∩ P0.U_clean h.1 ((B h.1).hr1_eq ▸ h.2.1)) \ K_avoid_tor h
  let W_h (h : H) : Set M := U_room h \ Z_Sraw
  have hUroom_cl_H5U (h : H) : closure (U_room h) ⊆ H5.U h.1 := (hUroom_cl h).trans (sdiff_subset.trans inter_subset_right)
  have hUroom_cl_pw : Pairwise fun h₁ h₂ : H => Disjoint (closure (U_room h₁)) (closure (U_room h₂)) := fun _ _ hne =>
    (hU₀_pw hne).mono ((hUroom_cl _).trans (sdiff_subset.trans inter_subset_left)) ((hUroom_cl _).trans (sdiff_subset.trans inter_subset_left))
  have hUroom_cap (h : H) (l : OG.κ) (t : {t : (T6₁ l).tower.Terminal // (dec₁ l).isPlusTerminal t = true}) :
      Disjoint (closure (U_room h)) (range ((B l).cap7_pos t).disc.disc.core) :=
    Set.disjoint_left.mpr fun _ hx ht => (hUroom_cl h hx).2 (Or.inl (mem_iUnion.mpr ⟨⟨l, t⟩, ht⟩))
  have hUroom_other (h₁ h₂ : H) (hne : h₁ ≠ h₂) : Disjoint (closure (U_room h₁)) (Hplus h₂) :=
    Set.disjoint_left.mpr fun _ hx hh => (hUroom_cl h₁ hx).2 (Or.inr (mem_iUnion.mpr ⟨⟨h₂, hne.symm⟩, hh⟩))
  have hUminus_h2d (h : H) :
      (T6₁ h.1).Φ '' ((dec₁ h.1).h₂ h.2.1 (p1bStep3_dualStage2Outlet (dec₁ h.1) h.2.2.1)).support ⊆ U_minus h :=
    subset_sdiff.mpr ⟨subset_inter ((image_mono (subset_union_right.trans subset_union_left)).trans (hCore_U h))
      (p181s3_r1_minus_h2_sub_Uclean (B h.1) h.2.1 _ (r1_dual_isMinus (dec₁ h.1) h.2.2.1 h.2.2.2)), (hKprops h).2.2.1.symm⟩
  have hUminus_ZSraw (h : H) : Disjoint Z_Sraw (U_minus h) :=
    (hZSraw_Uclean h.1 ((B h.1).hr1_eq ▸ h.2.1)).mono_right ((sdiff_subset.trans inter_subset_right).trans subset_closure)
  refine ⟨{
    S_raw_thin := S_raw_thin, hSraw_thin_car := hCar, hSraw_thin_mvf := hMvf, hSraw_thin_in_W := hInW
    P0_thin := P0_thin, hP0_thin_Sraw := rfl, hP0_thin_Uclean := rfl, hP0_thin_Wpi1 := rfl
    Z_Sraw := Z_Sraw, hZSraw_eq := rfl, hZSraw_closed := hZSraw_cl
    hZSraw_disj_farTor := hZSraw_farTor, hZSraw_disj_r3 := hZSraw_r3, hZSraw_disj_Uclean := hZSraw_Uclean
    U_room := U_room, U_minus := U_minus, K_avoid_tor := K_avoid_tor, hUroom_open := hUroom_o
    hUroom_cpt := hUroom_cpt, hUroom_cl_sub_H5U := hUroom_cl_H5U, hUroom_cl_pw := hUroom_cl_pw, hUroom_core := hCore_U
    hUroom_obs := fun h => Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext h.1 (hUroom_cl_H5U h (subset_closure hx))
    hUroom_disj_cap7 := hUroom_cap, hUroom_disj_other_h2 := hUroom_other
    hKavoid_closed := fun h => (hKprops h).1, hKavoid_disj_tor := fun h => (hKprops h).2.1
    hKavoid_base_sub := fun h => (hKprops h).2.2.2.1, hKavoid_h3ax_sub := fun h => (hKprops h).2.2.2.2
    hUminus_open := fun h => ((hUroom_o h).inter (P0.U_clean_open h.1 _)).sdiff (hKprops h).1
    hUminus_sub_Uroom := fun _ => sdiff_subset.trans inter_subset_left
    hUminus_sub_Uclean := fun _ => sdiff_subset.trans inter_subset_right
    hUminus_h2d := hUminus_h2d, hUminus_disj_Kavoid := fun _ => Set.disjoint_right.mpr fun _ hy => hy.2
    hUminus_disj_ZSraw := hUminus_ZSraw, W_h := W_h, hWh_eq := fun _ => rfl, hWh_open := fun h => (hUroom_o h).sdiff hZSraw_cl
    hWh_cpt := fun h => (hUroom_cpt h).of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
    hWh_cl_sub_H5U := fun h => (closure_mono sdiff_subset).trans (hUroom_cl_H5U h)
    hWh_sub_H5U := fun h => sdiff_subset.trans (subset_closure.trans (hUroom_cl_H5U h))
    hWh_obs := fun h => Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext h.1 (hUroom_cl_H5U h (subset_closure hx.1))
    hWh_pw := fun _ _ hne => (hUroom_cl_pw hne).mono (sdiff_subset.trans subset_closure) (sdiff_subset.trans subset_closure)
    hWh_cl_pw := fun _ _ hne => (hUroom_cl_pw hne).mono (closure_mono sdiff_subset) (closure_mono sdiff_subset)
    hWh_disj_Sraw := fun h l j₁ => Set.disjoint_left.mpr fun _ hx hS => hx.2 (mem_iUnion.mpr ⟨⟨l, j₁⟩, hS⟩)
    hWh_disj_cap7 := fun h l t => (hUroom_cap h l t).mono_left (sdiff_subset.trans subset_closure)
    hWh_disj_other_h2 := fun h₁ h₂ hne => (hUroom_other h₁ h₂ hne).mono_left (sdiff_subset.trans subset_closure)
    hWh_contains_r3 := fun h => subset_sdiff.mpr ⟨(image_mono (subset_union_left.trans subset_union_left)).trans (hCore_U h), (hZSraw_r3 h).symm⟩
    hWh_contains_Uminus := fun h => subset_sdiff.mpr ⟨sdiff_subset.trans inter_subset_left, (hUminus_ZSraw h).symm⟩
    hWh_contains_farTor := fun h => subset_sdiff.mpr ⟨?_, (hZSraw_farTor h).symm⟩ }⟩
  exact (image_mono (image_mono (prod_mono_left (image_mono
    (compl_subset_compl.mpr (image_mono (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4 / 3)))))))).trans
    ((image_mono subset_union_right).trans (hCore_U h))

end R1SrawThinAndRooms
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p181s3_r1_farTorusCore_eq_orig
#print axioms Poincare4DModern.Core.p181s3_r1_minus_h2_sub_Uclean
#print axioms Poincare4DModern.Core.p181s3_r1_collarLShrunk
#print axioms Poincare4DModern.Core.p181s3_r1_Kavoid_props
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_r1_build_handleRooms
