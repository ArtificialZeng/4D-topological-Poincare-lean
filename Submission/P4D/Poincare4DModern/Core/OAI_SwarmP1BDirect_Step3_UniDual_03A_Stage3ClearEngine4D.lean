import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_02_DualFactory4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_03B_PushOffAndDownToStage34D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03D2_Stage3ClearHits4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_Close4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Complete Stage-3 Dual-Sphere Clearing Engine (`UniDual_03A`)
(`OAI_SwarmP1BDirect_Step3_UniDual_03A_Stage3ClearEngine4D`)

Wires the compiled Push-Off + Push-Down Driver (`p1bStep3_pushOff_and_pushDown_to_stage3`,
`Sub1BCClose_03B`), the compiled Balanced Stage-3 Hit-Clearing Engine
(`p1bStep3_sub1E_stage3_clear_hits_balanced`, `Sub1E_03D2`), and the compiled All-`baseCarrier ∪
K_caps`-Clear Stage-2 Dual-Sphere Factory (`UniDual_02`) into complete, modular cap-off-cap
clearing engines matching the exact postcondition of `P1BStep3ClearCapOffSideCapEngine`:
1. **`uniDual_closedBaseOffR3`** & **`uniDual_closedBaseOffR3_props`**: closed subset of
   `T6.baseCarrier` covering `T6.baseCarrier \ T6.Φ '' r₃.surface.image` and disjoint from
   `T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior)`.
2. **`p1bStep3_uniDual_clearCapOffSideCap_of_stage6Spec`**: parametric Stage-3 clearing engine
   taking ANY Stage-6 `UniDualStage6AvoidSpec` family on the dual Stage-2 branch `(dec l).h₂ i₁ i₂d`
   and closing ALL 12 postconditions of `P1BStep3ClearCapOffSideCapEngine`!
3. **`p1bStep3_uniDual_clearCapOffSideCap_modeI_untwisted`**: sharp untwisted Stage-6 Mode-I
   instantiation (closing `P1BStep3ClearCapOffSideCapEngine` whenever Stage-6 `.first` caps are
   untwisted, matching the `4×4` `GL₄(ℤ)` and `A₅` obstruction boundary in `UniDual_01A`!).
4. **`p1bStep3_uniDual_clearCapOffSideCap_modeII`**: 100% UNCONDITIONAL Mode-II clearing engine for
   arbitrary twisted Stage-6 `r₆` (ANY `k ∈ ℤ`!) given embedded `.second`-outlet auxiliary disks
   `D_aux`.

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

/-! ## Section 1 — Closed `baseCarrier` Complement Off `r₃.regularInterior` & Terminal-Boundary Helpers -/

section ClosedBaseOffR3

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Closed subset of `T6.baseCarrier` covering `T6.baseCarrier \ T6.Φ '' (dec.r₃ i₁ i₂).surface.image`,
equal to `uniDual_baseRest ∪ T6.Φ '' (dec.h₂ i₁ i₂d).support ∪ T6.Φ '' (dec.r₂ i₁).surface.image`. -/
def uniDual_closedBaseOffR3 {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) : Set M :=
  uniDual_baseRest T6 dec i₁ i₂ ∪
    T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪
    T6.Φ '' (dec.r₂ i₁).surface.image

private lemma uniDual_child_int_sub_parent_int {m} {r_p : TowerStage m} {h_p : r_p.Outlet → Tower}
    (hp : (Tower.attach r_p h_p).Admissible) (o : r_p.Outlet) :
    (h_p o).interiorSupport ⊆ (Tower.attach r_p h_p).interiorSupport := by
  intro x hx
  refine ⟨Tower.child_subset h_p o hx.1, fun hb => ?_⟩
  exact hx.2 ((hp.contact o) ▸ ⟨subset_union_left (r_p.surface.attachingBoundary_subset_image hb), hx.1⟩)

private lemma uniDual_regInt_sub_interiorImage (S : FramedSurface) :
    S.parametrization '' S.sites.regularInterior ⊆ S.interiorImage := by
  rw [S.interiorImage_eq_image]; exact image_mono (by exact fun _ hx => hx.1)

lemma uniDual_closedBaseOffR3_props
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (hColL : Disjoint (Set.range T6.collar.collarMap ∪ T6.Φ '' T6.L)
      (T6.Φ '' (dec.h₁ i₁).support)) :
    let K_bl := uniDual_closedBaseOffR3 T6 dec i₁ i₂
    IsClosed K_bl ∧
    T6.baseCarrier \ T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆ K_bl ∧
    K_bl ⊆ T6.baseCarrier ∧
    Disjoint K_bl
      (T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.regularInterior)) := by
  classical
  intro K_bl
  let i₂d := p1bStep3_dualStage2Outlet dec i₂
  have hi₂_ne : i₂d ≠ i₂ := p1bStep3_dualStage2Outlet_ne dec i₂
  obtain ⟨hKrest_cl, _, _, hBase_cov⟩ := uniDual_baseRest_props T6 dec i₁ i₂ hColL
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W :=
    dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hs₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).support ⊆ T6.W :=
    dec.eq₃ i₁ i₂ ▸ (Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂
  have hh2d_sub_T : (dec.h₂ i₁ i₂d).support ⊆ T6.tower.support := by
    intro x hx; rw [dec.eq₁]; refine Tower.child_subset dec.h₁ i₁ ?_
    rw [dec.eq₂ i₁]; exact Tower.child_subset (dec.h₂ i₁) i₂d hx
  have hr2_sub_T : (dec.r₂ i₁).surface.image ⊆ T6.tower.support := by
    intro x hx; rw [dec.eq₁]; refine Tower.child_subset dec.h₁ i₁ ?_
    rw [dec.eq₂ i₁]; exact Tower.stage (dec.h₂ i₁) ((dec.r₂ i₁).body hx)
  have hh2d_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := hh2d_sub_T.trans (subset_union_left.trans T6.base_sub)
  have hr2_W : (dec.r₂ i₁).surface.image ⊆ T6.W := hr2_sub_T.trans (subset_union_left.trans T6.base_sub)
  have hr3_W : (dec.r₃ i₁ i₂).surface.image ⊆ T6.W :=
    ((dec.r₃ i₁ i₂).body.trans (Tower.stage (dec.h₃ i₁ i₂))).trans hs₃
  have hcl_h2d : IsClosed (T6.Φ '' (dec.h₂ i₁ i₂d).support) :=
    ((dec.h₂ i₁ i₂d).compact_support.image_of_continuousOn (T6.smooth.continuousOn.mono hh2d_W)).isClosed
  have hcl_r2 : IsClosed (T6.Φ '' (dec.r₂ i₁).surface.image) :=
    ((dec.r₂ i₁).surface.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hr2_W)).isClosed
  refine ⟨(hKrest_cl.union hcl_h2d).union hcl_r2, ?_, ?_, ?_⟩
  · rintro y ⟨hyB, hnr3⟩
    rcases hBase_cov hyB with ((h1 | h2) | h3) | h4
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3
    · exact (hnr3 h4).elim
  · refine union_subset (union_subset ?_ (fun _ ⟨x, hx, hEq⟩ => Or.inl ⟨x, Or.inl (hh2d_sub_T hx), hEq⟩))
      (fun _ ⟨x, hx, hEq⟩ => Or.inl ⟨x, Or.inl (hr2_sub_T hx), hEq⟩)
    rintro y ((⟨z, hzL, rfl⟩ | hcol) | ⟨z, hz, rfl⟩)
    · exact Or.inl ⟨z, Or.inr hzL, rfl⟩
    · exact Or.inr hcol
    · refine Or.inl ⟨z, Or.inl ?_, rfl⟩
      rcases hz with ((hr1 | hh1) | hh2) | hh3
      · rw [dec.eq₁]; exact Tower.stage dec.h₁ hr1
      · rcases mem_iUnion₂.mp hh1 with ⟨i₁', _, hmem⟩
        rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁' hmem
      · rcases mem_iUnion₂.mp hh2 with ⟨i₂', _, hmem⟩
        rw [dec.eq₁]; refine Tower.child_subset dec.h₁ i₁ ?_
        rw [dec.eq₂ i₁]; exact Tower.child_subset (dec.h₂ i₁) i₂' hmem
      · rcases mem_iUnion.mp hh3 with ⟨i₃, hmem⟩
        rw [dec.eq₁]; refine Tower.child_subset dec.h₁ i₁ ?_
        rw [dec.eq₂ i₁]; refine Tower.child_subset (dec.h₂ i₁) i₂ ?_
        rw [dec.eq₃ i₁ i₂]; exact Tower.child_subset (dec.h₃ i₁ i₂) i₃ hmem
  · rw [Set.disjoint_left]
    rintro y hyK ⟨_, ⟨s, hs_reg, rfl⟩, hEq⟩
    let x := (dec.r₃ i₁ i₂).surface.parametrization s
    have hx_intImg : x ∈ (dec.r₃ i₁ i₂).surface.interiorImage :=
      uniDual_regInt_sub_interiorImage (dec.r₃ i₁ i₂).surface ⟨s, hs_reg, rfl⟩
    have hx_h2_int : x ∈ (dec.h₂ i₁ i₂).interiorSupport := by
      rw [dec.eq₃ i₁ i₂]
      exact Tower.stageInterior_subset (dec.h₃ i₁ i₂) (Or.inl hx_intImg)
    have hx_h1_int : x ∈ (dec.h₁ i₁).interiorSupport := by
      rw [dec.eq₂ i₁]; exact uniDual_child_int_sub_parent_int ha₂ i₂ hx_h2_int
    have hx_W : x ∈ T6.W := hr3_W hx_intImg.1
    rcases hyK with (hRest | ⟨z, hz, hzEq⟩) | ⟨z, hz, hzEq⟩
    · rcases hRest with (hL | hcol) | ⟨z, hz, hzEq⟩
      · exact Set.disjoint_left.mp hColL (Or.inr hL) ⟨x, hx_h1_int.1, hEq⟩
      · exact Set.disjoint_left.mp hColL (Or.inl hcol) ⟨x, hx_h1_int.1, hEq⟩
      · have hzW : z ∈ T6.W := by
          rcases hz with ((hr1 | hh1) | hh2) | hh3
          · exact ((Tower.stage dec.h₁).trans hs₁) hr1
          · rcases mem_iUnion₂.mp hh1 with ⟨i₁', _, hmem⟩
            exact ((Tower.child_subset dec.h₁ i₁').trans hs₁) hmem
          · rcases mem_iUnion₂.mp hh2 with ⟨i₂', _, hmem⟩
            exact ((Tower.child_subset (dec.h₂ i₁) i₂').trans hs₂) hmem
          · rcases mem_iUnion.mp hh3 with ⟨i₃, hmem⟩
            exact ((Tower.child_subset (dec.h₃ i₁ i₂) i₃).trans hs₃) hmem
        have hzx : z = x := T6.injective hzW hx_W (hzEq.trans hEq.symm)
        rw [hzx] at hz
        rcases hz with ((hr1 | hh1) | hh2) | hh3
        · exact Set.disjoint_left.mp (ha₁.interior_disjoint i₁) hx_h1_int hr1
        · rcases mem_iUnion₂.mp hh1 with ⟨i₁', hi₁', hmem⟩
          exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint hi₁'.symm) hx_h1_int hmem
        · rcases mem_iUnion₂.mp hh2 with ⟨i₂', ⟨hi₂', _⟩, hmem⟩
          exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint hi₂'.symm) hx_h2_int hmem
        · rcases mem_iUnion.mp hh3 with ⟨i₃, hmem⟩
          have hr : x ∈ (dec.r₃ i₁ i₂).support := subset_union_left hx_intImg.1
          have hcont : x ∈ (dec.h₃ i₁ i₂ i₃).attachingBoundary.support :=
            ha₃.contact i₃ ▸ ⟨hr, hmem⟩
          rw [(ha₃.entry i₃).framedCircle_image_eq, FramedCircle.image_eq_range_circle] at hcont
          rcases hcont with ⟨u, hu⟩
          rw [TowerStage.outletCircle, FramedSurface.circle_outgoingBoundary] at hu
          have hax := (dec.r₃ i₁ i₂).surface.sites.generatingCircle_axisCircles i₃.1.1.2 i₃.1.2 u
          have hs' := ((dec.r₃ i₁ i₂).surface.sites.axisCircles_subset_interior hax).1
          have hsEq := (dec.r₃ i₁ i₂).surface.embeddingOn_parametrization.injOn hs' hs_reg.1.1 hu
          exact hs_reg.2 (hsEq ▸ hax)
    · have hzx : z = x := T6.injective (hh2d_W hz) hx_W (hzEq.trans hEq.symm)
      exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint hi₂_ne.symm) hx_h2_int (hzx ▸ hz)
    · have hzx : z = x := T6.injective (hr2_W hz) hx_W (hzEq.trans hEq.symm)
      exact Set.disjoint_left.mp (ha₂.interior_disjoint i₂) hx_h2_int ((dec.r₂ i₁).body (hzx ▸ hz))

/-- Every Stage-6 terminal boundary circle `terminalBoundary u` of `T6.tower` lies inside
`(dec.h₃ σ.1.1 σ.1.2.1 σ.1.2.2.1).interiorSupport` (hence is disjoint from Stages 1, 2, and 3,
and from any Stage-2 child with a different `(j₁, j₂)`!). -/
private lemma uniDual_terminalBoundary_disj_r2_r3_h2d
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (u : T6.tower.Terminal) :
    let i₂d := p1bStep3_dualStage2Outlet dec i₂
    let B₆d := ⋃ (i₃ : (dec.r₃ i₁ i₂d).Outlet) (i₄ : (dec.r₄ i₁ i₂d i₃).Outlet)
      (i₅ : (dec.r₅ i₁ i₂d i₃ i₄).Outlet) (o : (dec.r₆ i₁ i₂d i₃ i₄ i₅).Outlet),
      ((dec.r₆ i₁ i₂d i₃ i₄ i₅).outletCircle o).support
    Disjoint (T6.tower.terminalBoundary u).support (dec.r₂ i₁).surface.image ∧
    Disjoint (T6.tower.terminalBoundary u).support (dec.r₃ i₁ i₂).surface.image ∧
    Disjoint (T6.tower.terminalBoundary u).support ((dec.h₂ i₁ i₂d).support \ B₆d) := by
  intro i₂d B₆d
  have hu_eq : u = dec.terminalToSigma.symm (dec.terminalToSigma u) :=
    (dec.terminalToSigma.symm_apply_apply u).symm
  rcases hσ : dec.terminalToSigma u with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩
  have hu_symm : u = dec.terminalToSigma.symm ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩ := by rw [← hσ]; exact hu_eq
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂_a : (Tower.attach (dec.r₂ a₁) (dec.h₂ a₁)).Admissible := dec.eq₂ a₁ ▸ ha₁.sub a₁
  have ha₃_a : (Tower.attach (dec.r₃ a₁ a₂) (dec.h₃ a₁ a₂)).Admissible := dec.eq₃ a₁ a₂ ▸ ha₂_a.sub a₂
  have ha₄_a : (Tower.attach (dec.r₄ a₁ a₂ a₃) (dec.h₄ a₁ a₂ a₃)).Admissible := dec.eq₄ a₁ a₂ a₃ ▸ ha₃_a.sub a₃
  have ha₅_a : (Tower.attach (dec.r₅ a₁ a₂ a₃ a₄) (dec.h₅ a₁ a₂ a₃ a₄)).Admissible := dec.eq₅ a₁ a₂ a₃ a₄ ▸ ha₄_a.sub a₄
  have ha₆_a : (Tower.attach (dec.r₆ a₁ a₂ a₃ a₄ a₅) (dec.h₆ a₁ a₂ a₃ a₄ a₅)).Admissible :=
    dec.eq₆ a₁ a₂ a₃ a₄ a₅ ▸ ha₅_a.sub a₅
  have hsupp_eq : (T6.tower.terminalBoundary u).support =
      ((dec.r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).support := by
    rw [hu_symm, dec.terminalBoundary_symm ⟨a₁, a₂, a₃, a₄, a₅⟩ ao]
    exact (ha₆_a.entry ao).framedCircle_image_eq
  have hsub_h5 : ((dec.r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).support ⊆ (dec.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport := by
    rw [dec.eq₆ a₁ a₂ a₃ a₄ a₅]
    intro x hx
    exact Tower.stageInterior_subset _ (Or.inl ((dec.r₆ a₁ a₂ a₃ a₄ a₅).surface.outgoingBoundary_subset_interior ao.1 hx))
  have hsub_h4 : (dec.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport ⊆ (dec.h₄ a₁ a₂ a₃ a₄).interiorSupport := by
    rw [dec.eq₅ a₁ a₂ a₃ a₄]; exact uniDual_child_int_sub_parent_int ha₅_a a₅
  have hsub_h3 : (dec.h₄ a₁ a₂ a₃ a₄).interiorSupport ⊆ (dec.h₃ a₁ a₂ a₃).interiorSupport := by
    rw [dec.eq₄ a₁ a₂ a₃]; exact uniDual_child_int_sub_parent_int ha₄_a a₄
  have hsub_h2 : (dec.h₃ a₁ a₂ a₃).interiorSupport ⊆ (dec.h₂ a₁ a₂).interiorSupport := by
    rw [dec.eq₃ a₁ a₂]; exact uniDual_child_int_sub_parent_int ha₃_a a₃
  have hsub_h1 : (dec.h₂ a₁ a₂).interiorSupport ⊆ (dec.h₁ a₁).interiorSupport := by
    rw [dec.eq₂ a₁]; exact uniDual_child_int_sub_parent_int ha₂_a a₂
  have hB_h3 : (T6.tower.terminalBoundary u).support ⊆ (dec.h₃ a₁ a₂ a₃).interiorSupport :=
    hsupp_eq ▸ hsub_h5.trans (hsub_h4.trans hsub_h3)
  have hB_h2 : (T6.tower.terminalBoundary u).support ⊆ (dec.h₂ a₁ a₂).interiorSupport := hB_h3.trans hsub_h2
  have hB_h1 : (T6.tower.terminalBoundary u).support ⊆ (dec.h₁ a₁).interiorSupport := hB_h2.trans hsub_h1
  refine ⟨?_, ?_, ?_⟩
  · by_cases h1 : a₁ = i₁
    · subst h1
      exact (ha₂_a.interior_disjoint a₂).mono hB_h2 (dec.r₂ a₁).body
    · have hr2_h1 : (dec.r₂ i₁).surface.image ⊆ (dec.h₁ i₁).support := by
        rw [dec.eq₂ i₁]; exact (dec.r₂ i₁).body.trans (Tower.stage _)
      exact (ha₁.sibling_interior_disjoint h1).mono hB_h1 hr2_h1
  · by_cases h1 : a₁ = i₁
    · subst h1
      by_cases h2 : a₂ = i₂
      · subst h2
        exact (ha₃_a.interior_disjoint a₃).mono hB_h3 (dec.r₃ a₁ a₂).body
      · have hr3_h2 : (dec.r₃ a₁ i₂).surface.image ⊆ (dec.h₂ a₁ i₂).support := by
          rw [dec.eq₃ a₁ i₂]; exact (dec.r₃ a₁ i₂).body.trans (Tower.stage _)
        exact (ha₂_a.sibling_interior_disjoint h2).mono hB_h2 hr3_h2
    · have hr3_h1 : (dec.r₃ i₁ i₂).surface.image ⊆ (dec.h₁ i₁).support := by
        rw [dec.eq₂ i₁]; refine ((dec.r₃ i₁ i₂).body.trans ?_).trans (Tower.child_subset _ i₂)
        rw [dec.eq₃ i₁ i₂]; exact Tower.stage _
      exact (ha₁.sibling_interior_disjoint h1).mono hB_h1 hr3_h1
  · by_cases h1 : a₁ = i₁
    · subst h1
      by_cases h2 : a₂ = i₂d
      · subst h2
        rw [Set.disjoint_left]; intro x hx ⟨_, hnB⟩
        apply hnB
        rw [hsupp_eq] at hx
        exact mem_iUnion.mpr ⟨a₃, mem_iUnion.mpr ⟨a₄, mem_iUnion.mpr ⟨a₅, mem_iUnion.mpr ⟨ao, hx⟩⟩⟩⟩
      · exact (ha₂_a.sibling_interior_disjoint h2).mono hB_h2 sdiff_subset
    · have hh2d_h1 : (dec.h₂ i₁ i₂d).support ⊆ (dec.h₁ i₁).support := by
        rw [dec.eq₂ i₁]; exact Tower.child_subset _ i₂d
      exact (ha₁.sibling_interior_disjoint h1).mono hB_h1 (sdiff_subset.trans hh2d_h1)

private lemma uniDual_foreign_disj_T6W
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) {l m : OG.κ} (hml : m ≠ l) :
    Disjoint (C1.T6 m).baseCarrier ((C1.T6 l).Φ '' (C1.T6 l).W) := by
  rw [Set.disjoint_left]; intro y hym hyW
  rcases hym with (⟨z, hz, rfl⟩ | hcol)
  · exact Set.disjoint_left.mp (H5.U_pw hml)
      ((C1.T6 m).image_sub ⟨z, (C1.T6 m).base_sub hz, rfl⟩) ((C1.T6 l).image_sub hyW)
  · have hxS1 : y ∈ (D.G_W m).stage1.toThickened.thickening := (C1.T6 m).collar_sub_stage1 hcol
    by_cases hxb : y ∈ range (OG.b_W m).map
    · obtain ⟨p, rfl⟩ := hxb
      refine H5.U_sub_ext l ((C1.T6 l).image_sub hyW) (Or.inr (mem_iUnion.mpr ⟨m, ?_⟩))
      let q : outerCollarAnnulus :=
        ⟨(⟨(1 / 2 : ℝ) • (p.1.1 : Euc2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
            mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2), by
          change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc2)‖
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
          norm_num⟩
      exact ⟨q, by
        change (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc2)‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
        norm_num, (OG.outerCollar m).seam_eq p⟩
    · have hcar : y ∈ SmoothModelGrope4D.carrier (h := 5) (H5.G5 m) :=
        Or.inl (Or.inl (Or.inl (by rw [H5.stage1_eq m]; exact hxS1)))
      exact Set.disjoint_left.mp (H5.U_pw hml) (H5.carrier_sdiff_sub m ⟨hcar, hxb⟩) ((C1.T6 l).image_sub hyW)

end ClosedBaseOffR3

/-! ## Section 2 — Parametric, Mode-I (Untwisted), and Mode-II (Unconditional) Clearing Engines -/

section Stage3ClearEngines

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 1600000 in
/-- **Master Stage-3 Dual-Sphere Clearing Engine (Parametric over `UniDualStage6AvoidSpec`)**:
Combines `p1bStep3_pushOff_and_pushDown_to_stage3` (`Sub1BCClose_03B`),
`p1bStep3_sub1E_stage3_clear_hits_balanced` (`Sub1E_03D2`), and
`p1bStep3_uniDual_stage2_dualFactory_of_stage6Spec` (`UniDual_02`) to close ALL 12 postconditions
of `P1BStep3ClearCapOffSideCapEngine`! -/
theorem p1bStep3_uniDual_clearCapOffSideCap_of_stage6Spec
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (dec : ∀ m, SixLevelTowerDecomp (C1.T6 m).tower)
    {k : OG.κ} {t : (C1.T6 k).tower.Terminal}
    (C : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t))
    (hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.disc.core p.1 = C.disc.disc.core p.2}.Finite)
    (hC_open_own : ∀ u : Euc2, ‖u‖ < 1 →
      C.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 k).baseCarrier)
    (hC_foreign : ∀ m, m ≠ k → Disjoint (range C.disc.disc.core) (C1.T6 m).baseCarrier)
    (hC_obs : Disjoint (range C.disc.disc.core) OG.obstacleWExt)
    {l : OG.κ} {s : (C1.T6 l).tower.Terminal}
    (G : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 l).tower.terminalBoundary s) (C1.T6 l).Φ ((C1.T6 l).D_o s) ((C1.T6 l).U_mod s))
    (hne : (⟨k, t⟩ : Σ m, (C1.T6 m).tower.Terminal) ≠ ⟨l, s⟩)
    (hG_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ G.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite)
    (hG_open_own : ∀ u : Euc2, ‖u‖ < 1 →
      G.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 l).baseCarrier)
    (hG_foreign : ∀ m, m ≠ l → Disjoint (range G.disc.disc.core) (C1.T6 m).baseCarrier)
    (hG_obs : Disjoint (range G.disc.disc.core) OG.obstacleWExt)
    (hCG_fin : {p : ClosedD2 × ClosedD2 | C.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite)
    (hCG_transv : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
      manifoldTransverseSign4D P.orient
        (discCoreMap4D C.disc.disc) (discCoreMap4D G.disc.disc) x.1 y.1 ≠ 0)
    (hCG_simple_C : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ∀ v : ClosedD2, C.disc.disc.core v = C.disc.disc.core x → v = x)
    (hCG_simple_G : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ∀ w : ClosedD2, G.disc.disc.core w = G.disc.disc.core y → w = y)
    {Ω_room K_prot X_keep : Set M}
    (hΩ_open : IsOpen Ω_room)
    (hG_Ω : range G.disc.disc.core ⊆ Ω_room)
    (hU_Ω : H5.U l ⊆ Ω_room)
    (hK_cl : IsClosed K_prot)
    (hK_base : Disjoint K_prot ((C1.T6 l).baseCarrier \
      (C1.T6 l).Φ '' (⋃ (u : (C1.T6 l).tower.Terminal) (_ : u ≠ s),
        ((C1.T6 l).tower.terminalBoundary u).support)))
    (hK_G_fin : {u : ClosedD2 | G.disc.disc.core u ∈ K_prot}.Finite)
    (hK_disj_CG : Disjoint (range C.disc.disc.core ∩ range G.disc.disc.core) K_prot)
    (hX_fin : X_keep.Finite)
    (hX_disj_G : Disjoint X_keep (range G.disc.disc.core))
    (hX_disj_base : Disjoint X_keep (C1.T6 l).baseCarrier)
    (hS6 : ∀ (C_mid : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t)),
      let i₁ := ((dec l).terminalToSigma s).1.1
      let i₂ := ((dec l).terminalToSigma s).1.2.1
      let i₂d := p1bStep3_dualStage2Outlet (dec l) i₂
      let K_ext := uniDual_baseRest (C1.T6 l) (dec l) i₁ i₂ ∪
        (K_prot ∪ range G.disc.disc.core ∪ X_keep)
      P1BStep3RealNormalNearStage6 (C1.T6 l) (dec l) i₁ i₂d (range C_mid.disc.disc.core) →
      Disjoint ((C1.T6 l).Φ '' (((dec l).h₂ i₁ i₂d).support \
        ⋃ (i₃ : ((dec l).r₃ i₁ i₂d).Outlet) (i₄ : ((dec l).r₄ i₁ i₂d i₃).Outlet)
          (i₅ : ((dec l).r₅ i₁ i₂d i₃ i₄).Outlet) (o : ((dec l).r₆ i₁ i₂d i₃ i₄ i₅).Outlet),
          (((dec l).r₆ i₁ i₂d i₃ i₄ i₅).outletCircle o).support)) (range C_mid.disc.disc.core) →
      ∀ (i₃ : ((dec l).r₃ i₁ i₂d).Outlet) (i₄ : ((dec l).r₄ i₁ i₂d i₃).Outlet)
        (i₅ : ((dec l).r₅ i₁ i₂d i₃ i₄).Outlet) (U₅ : Set complexTwoSpace),
        IsOpen U₅ → U₅ ⊆ (C1.T6 l).W →
        ((dec l).r₆ i₁ i₂d i₃ i₄ i₅).interiorSupport ⊆ U₅ →
        Disjoint U₅ ((dec l).r₆ i₁ i₂d i₃ i₄ i₅).surface.attachingBoundary.support →
        UniDualStage6AvoidSpec (K := OG.obstacleWExt)
          ((dec l).r₆ i₁ i₂d i₃ i₄ i₅) ((dec l).h₆ i₁ i₂d i₃ i₄ i₅)
          (C1.T6 l).W U₅ (C1.T6 l).Φ (K_ext ∪ range C_mid.disc.disc.core)) :
    ∃ (C' : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t))
      (O_X : Set M),
      Disjoint (range C'.disc.disc.core) (range G.disc.disc.core) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.disc.core p.1 = C'.disc.disc.core p.2}.Finite ∧
      (∀ u : Euc2, ‖u‖ < 1 → C'.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 k).baseCarrier) ∧
      (∀ m, m ≠ k → Disjoint (range C'.disc.disc.core) (C1.T6 m).baseCarrier) ∧
      Disjoint (range C'.disc.disc.core) OG.obstacleWExt ∧
      range C'.disc.disc.core ⊆
        range C.disc.disc.core ∪
          (Ω_room \ (K_prot ∪ (⋃ m : OG.κ, (C1.T6 m).baseCarrier) ∪ OG.obstacleWExt)) ∧
      range C'.disc.disc.core ∩ K_prot = range C.disc.disc.core ∩ K_prot ∧
      (∀ u : ClosedD2, C'.disc.disc.core u ∈ K_prot → C'.disc.disc.core u = C.disc.disc.core u) ∧
      IsOpen O_X ∧ X_keep ⊆ O_X ∧
      (∀ u : ClosedD2, (C.disc.disc.core u ∈ O_X ∨ C'.disc.disc.core u ∈ O_X) →
        C'.disc.disc.core u = C.disc.disc.core u) ∧
      (∀ u : ClosedD2, C.disc.disc.core u ∈ O_X →
        discCoreMap4D C'.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc.disc) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  let T6 := C1.T6 l
  let decL := dec l
  let i₁ := (decL.terminalToSigma s).1.1
  let i₂ := (decL.terminalToSigma s).1.2.1
  let i₂d := p1bStep3_dualStage2Outlet decL i₂
  let r₃ := decL.r₃ i₁ i₂
  let r₂ := decL.r₂ i₁
  let B₆d : Set complexTwoSpace :=
    ⋃ (i₃ : (decL.r₃ i₁ i₂d).Outlet) (i₄ : (decL.r₄ i₁ i₂d i₃).Outlet)
      (i₅ : (decL.r₅ i₁ i₂d i₃ i₄).Outlet) (o : (decL.r₆ i₁ i₂d i₃ i₄ i₅).Outlet),
      ((decL.r₆ i₁ i₂d i₃ i₄ i₅).outletCircle o).support
  -- Step 1: Push `C` off `G` and recursively down `r₆ → r₅ → r₄ → r₃` via `Sub1BCClose_03B`.
  obtain ⟨C₂, O_X1, hC₂_disj_G, hC₂_fin, hC₂_good, hC₂_open_own, hC₂_foreign, hC₂_obs,
      hC₂_rng, hC₂_Kinter, hC₂_Kpt, hOX1_o, hX_OX1, hC₂_OX1_pt, hC₂_OX1_germ, _⟩ :=
    p1bStep3_pushOff_and_pushDown_to_stage3 C1 hCol dec C hC_fin hC_open_own hC_foreign hC_obs
      G hne hG_fin hG_open_own hG_foreign hG_obs hCG_fin hCG_transv hCG_simple_C hCG_simple_G
      hΩ_open hG_Ω hU_Ω hK_cl hK_base hK_G_fin hK_disj_CG hX_fin hX_disj_G hX_disj_base
  -- Step 2: Assemble closed `K_other` covering foreign `baseCarrier`, closed `baseCarrier` off `r₃`, `K_prot`, `G`, and `X_keep`.
  let K_for_l : Set M := ⋃ m : {m : OG.κ // m ≠ l}, (C1.T6 m.1).baseCarrier
  have hKfor_cl : IsClosed K_for_l := by
    have hlf : LocallyFinite (fun m : {m : OG.κ // m ≠ l} => (C1.T6 m.1).baseCarrier) :=
      (p1bStep3_t6_baseCarrier_locallyFinite C1.T6).comp_injective Subtype.val_injective
    refine hlf.isClosed_iUnion fun m => ?_
    have hc1 : IsCompact ((C1.T6 m.1).Φ '' ((C1.T6 m.1).tower.support ∪ (C1.T6 m.1).L)) :=
      ((C1.T6 m.1).tower.compact_support.union (C1.T6 m.1).compactL).image_of_continuousOn
        ((C1.T6 m.1).smooth.continuousOn.mono (C1.T6 m.1).base_sub)
    exact (hc1.union (isCompact_range (C1.T6 m.1).collar.isEmbedding.continuous)).isClosed
  obtain ⟨hKrest_cl, hKrest_tor, hKrest_h2d, _⟩ := uniDual_baseRest_props T6 decL i₁ i₂ (hCol l decL i₁)
  obtain ⟨hKbl_cl, hBase_sdiff_Kbl, hKbl_sub_base, hKbl_disj_reg⟩ :=
    uniDual_closedBaseOffR3_props T6 decL i₁ i₂ (hCol l decL i₁)
  let K_P : Set M := K_prot ∪ range G.disc.disc.core ∪ X_keep
  have hKP_cl : IsClosed K_P :=
    (hK_cl.union (isCompact_range G.disc.disc.core.continuous).isClosed).union hX_fin.isClosed
  let K_other : Set M := K_for_l ∪ uniDual_closedBaseOffR3 T6 decL i₁ i₂ ∪ K_P
  have hKother_cl : IsClosed K_other := (hKfor_cl.union hKbl_cl).union hKP_cl
  -- Geometric inclusion helpers inside `T6.W`:
  have ha₁ : (Tower.attach decL.r₁ decL.h₁).Admissible := decL.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach r₂ (decL.h₂ i₁)).Admissible := decL.eq₂ i₁ ▸ ha₁.sub i₁
  have hs₁ : (Tower.attach decL.r₁ decL.h₁).support ⊆ T6.W := decL.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach r₂ (decL.h₂ i₁)).support ⊆ T6.W := decL.eq₂ i₁ ▸ (Tower.child_subset decL.h₁ i₁).trans hs₁
  have hr2_sub_T : r₂.surface.image ⊆ T6.tower.support := by
    intro x hx; rw [decL.eq₁]; refine Tower.child_subset decL.h₁ i₁ ?_
    rw [decL.eq₂ i₁]; exact Tower.stage _ (r₂.body hx)
  have hr3_sub_T : r₃.surface.image ⊆ T6.tower.support := by
    intro x hx; rw [decL.eq₁]; refine Tower.child_subset decL.h₁ i₁ ?_
    rw [decL.eq₂ i₁]; refine Tower.child_subset (decL.h₂ i₁) i₂ ?_
    rw [decL.eq₃ i₁ i₂]; exact Tower.stage _ (r₃.body hx)
  have hh2d_sub_T : (decL.h₂ i₁ i₂d).support ⊆ T6.tower.support := by
    intro x hx; rw [decL.eq₁]; refine Tower.child_subset decL.h₁ i₁ ?_
    rw [decL.eq₂ i₁]; exact Tower.child_subset (decL.h₂ i₁) i₂d hx
  have hr2_W : r₂.surface.image ⊆ T6.W := hr2_sub_T.trans (subset_union_left.trans T6.base_sub)
  have hr3_W : r₃.surface.image ⊆ T6.W := hr3_sub_T.trans (subset_union_left.trans T6.base_sub)
  have hh2d_W : (decL.h₂ i₁ i₂d).support ⊆ T6.W := hh2d_sub_T.trans (subset_union_left.trans T6.base_sub)
  -- `K_P` avoids `r₂.surface.image`, `r₃.surface.image`, and `(decL.h₂ i₁ i₂d).support \ B₆d`:
  have hKP_disj_r2 : Disjoint K_P (T6.Φ '' r₂.surface.image) := by
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_)
      (hX_disj_base.mono_right fun _ ⟨x, hx, hEq⟩ => Or.inl ⟨x, Or.inl (hr2_sub_T hx), hEq⟩)
    · refine hK_base.mono_right ?_
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨Or.inl ⟨x, Or.inl (hr2_sub_T hx), rfl⟩, fun ⟨z, hz, hzEq⟩ => ?_⟩
      rcases mem_iUnion₂.mp hz with ⟨u, _, hu⟩
      have hzx := T6.injective (T6.base_sub (Or.inl (T6.tower.outlet_subset u hu))) (hr2_W hx) hzEq
      exact Set.disjoint_left.mp (uniDual_terminalBoundary_disj_r2_r3_h2d T6 decL i₁ i₂ u).1 hu (hzx ▸ hx)
    · rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨x, hx, hEq⟩
      by_cases hu1 : ‖(u : Euc2)‖ < 1
      · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact hG_open_own u.1 hu1 (hcore ▸ hEq ▸ Or.inl ⟨x, Or.inl (hr2_sub_T hx), rfl⟩)
      · have h1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
        have hB : G.disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary s).support :=
          p1bStep3_outletDisk_core_bdy_eq G ▸ ⟨u, h1, rfl⟩
        rcases hB with ⟨z, hz, hzEq⟩
        have hzx := T6.injective (T6.base_sub (Or.inl (T6.tower.outlet_subset s hz))) (hr2_W hx) (hzEq.trans hEq.symm)
        exact Set.disjoint_left.mp (uniDual_terminalBoundary_disj_r2_r3_h2d T6 decL i₁ i₂ s).1 hz (hzx ▸ hx)
  have hKP_disj_r3 : Disjoint K_P (T6.Φ '' r₃.surface.image) := by
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_)
      (hX_disj_base.mono_right fun _ ⟨x, hx, hEq⟩ => Or.inl ⟨x, Or.inl (hr3_sub_T hx), hEq⟩)
    · refine hK_base.mono_right ?_
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨Or.inl ⟨x, Or.inl (hr3_sub_T hx), rfl⟩, fun ⟨z, hz, hzEq⟩ => ?_⟩
      rcases mem_iUnion₂.mp hz with ⟨u, _, hu⟩
      have hzx := T6.injective (T6.base_sub (Or.inl (T6.tower.outlet_subset u hu))) (hr3_W hx) hzEq
      exact Set.disjoint_left.mp (uniDual_terminalBoundary_disj_r2_r3_h2d T6 decL i₁ i₂ u).2.1 hu (hzx ▸ hx)
    · rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨x, hx, hEq⟩
      by_cases hu1 : ‖(u : Euc2)‖ < 1
      · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact hG_open_own u.1 hu1 (hcore ▸ hEq ▸ Or.inl ⟨x, Or.inl (hr3_sub_T hx), rfl⟩)
      · have h1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
        have hB : G.disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary s).support :=
          p1bStep3_outletDisk_core_bdy_eq G ▸ ⟨u, h1, rfl⟩
        rcases hB with ⟨z, hz, hzEq⟩
        have hzx := T6.injective (T6.base_sub (Or.inl (T6.tower.outlet_subset s hz))) (hr3_W hx) (hzEq.trans hEq.symm)
        exact Set.disjoint_left.mp (uniDual_terminalBoundary_disj_r2_r3_h2d T6 decL i₁ i₂ s).2.1 hz (hzx ▸ hx)
  have hKP_disj_h2d_rest : Disjoint (T6.Φ '' ((decL.h₂ i₁ i₂d).support \ B₆d)) K_P := by
    refine Disjoint.union_right (Disjoint.union_right ?_ ?_)
      (hX_disj_base.symm.mono_left fun _ ⟨x, hx, hEq⟩ => Or.inl ⟨x, Or.inl (hh2d_sub_T hx.1), hEq⟩)
    · refine hK_base.symm.mono_left ?_
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨Or.inl ⟨x, Or.inl (hh2d_sub_T hx.1), rfl⟩, fun ⟨z, hz, hzEq⟩ => ?_⟩
      rcases mem_iUnion₂.mp hz with ⟨u, _, hu⟩
      have hzx := T6.injective (T6.base_sub (Or.inl (T6.tower.outlet_subset u hu))) (hh2d_W hx.1) hzEq
      exact Set.disjoint_left.mp (uniDual_terminalBoundary_disj_r2_r3_h2d T6 decL i₁ i₂ u).2.2 hu (hzx ▸ hx)
    · rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨u, hEq⟩
      by_cases hu1 : ‖(u : Euc2)‖ < 1
      · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact hG_open_own u.1 hu1 (hcore ▸ hEq ▸ Or.inl ⟨x, Or.inl (hh2d_sub_T hx.1), rfl⟩)
      · have h1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
        have hB : G.disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary s).support :=
          p1bStep3_outletDisk_core_bdy_eq G ▸ ⟨u, h1, rfl⟩
        rcases hB with ⟨z, hz, hzEq⟩
        have hzx := T6.injective (T6.base_sub (Or.inl (T6.tower.outlet_subset s hz))) (hh2d_W hx.1) (hzEq.trans hEq)
        exact Set.disjoint_left.mp (uniDual_terminalBoundary_disj_r2_r3_h2d T6 decL i₁ i₂ s).2.2 hz (hzx ▸ hx)
  have hKother_disj_reg : Disjoint K_other (T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior)) := by
    have hreg_sub_r3 : T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior) ⊆ T6.Φ '' r₃.surface.image :=
      image_mono (image_mono (by exact fun s hs => hs.1.1))
    refine Disjoint.union_left (Disjoint.union_left ?_ hKbl_disj_reg) (hKP_disj_r3.mono_right hreg_sub_r3)
    refine disjoint_iUnion_left.mpr fun m =>
      (p1bStep3_t6_baseCarrier_pairwise_disjoint C1.T6 m.2).mono_right
        (hreg_sub_r3.trans fun _ ⟨x, hx, hEq⟩ => Or.inl ⟨x, Or.inl (hr3_sub_T hx), hEq⟩)
  -- Step 3: Clear ALL `r₃` hits using `p1bStep3_sub1E_stage3_clear_hits_balanced` + `UniDual_02`!
  obtain ⟨C', O_X2, hC'_disj_r3, hC'_fin, hC'_obs, hC'_rng, hC'_Kinter, hC'_Kpt,
      hOX2_o, hX_OX2, hC'_OX2_pt, hC'_OX2_germ⟩ :=
    p1bStep3_sub1E_stage3_clear_hits_balanced T6 decL i₁ i₂ C₂ hC₂_fin hC₂_good hKother_cl
      hKother_disj_reg hX_fin (subset_union_right.trans subset_union_right) fun C_mid N hMid hGood_mid => by
        obtain ⟨Φ_mid, _, hΦm_K, hCmid_core⟩ := hMid
        have hCmid_cl : IsClosed (range C_mid.disc.disc.core) :=
          (isCompact_range C_mid.disc.disc.core.continuous).isClosed
        -- Since `Φ_mid` fixes `K_other ⊇ K_for_l ∪ uniDual_closedBaseOffR3`, `C_mid` inherits `open_own` & `foreign` off `r₃`!
        have hCmid_open_own : ∀ u : Euc2, ‖u‖ < 1 →
            C_mid.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉
              (C1.T6 k).baseCarrier \ T6.Φ '' r₃.surface.image := by
          intro u hu hmem
          let uC : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu.le⟩
          have hcoreM : C_mid.disc.disc.core uC = C_mid.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) :=
            (C_mid.disc.disc.extMap_eq (uC, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
          have hcore2 : C₂.disc.disc.core uC = C₂.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) :=
            (C₂.disc.disc.extMap_eq (uC, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
          have hmemK : C_mid.disc.disc.core uC ∈ K_other := by
            rw [hcoreM]
            by_cases hkl : k = l
            · subst hkl; exact Or.inl (Or.inr (hBase_sdiff_Kbl hmem))
            · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨k, hkl⟩, hmem.1⟩))
          have hEq : C₂.disc.disc.core uC = C_mid.disc.disc.core uC :=
            Φ_mid.injective ((hCmid_core uC).symm.trans (hΦm_K _ hmemK).symm)
          exact hC₂_open_own u hu (hcore2 ▸ hEq ▸ hcoreM ▸ hmem)
        have hCmid_foreign : ∀ m, m ≠ k → Disjoint (range C_mid.disc.disc.core)
            ((C1.T6 m).baseCarrier \ T6.Φ '' r₃.surface.image) := by
          intro m hmk; rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hmem
          have hmemK : C_mid.disc.disc.core u ∈ K_other := by
            by_cases hml : m = l
            · subst hml; exact Or.inl (Or.inr (hBase_sdiff_Kbl hmem))
            · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨m, hml⟩, hmem.1⟩))
          have hEq : C₂.disc.disc.core u = C_mid.disc.disc.core u :=
            Φ_mid.injective ((hCmid_core u).symm.trans (hΦm_K _ hmemK).symm)
          exact Set.disjoint_left.mp (hC₂_foreign m hmk) (mem_range_self u) (hEq ▸ hmem)
        have hCmid_real : P1BStep3RealNormalNearStage6 T6 decL i₁ i₂d (range C_mid.disc.disc.core) :=
          p1bStep3_cap_off_r3_realNormalNearStage6_dual dec i₁ i₂ C_mid hCmid_open_own hCmid_foreign
        have hCmid_disj_r2 : Disjoint (range C_mid.disc.disc.core) (T6.Φ '' r₂.surface.image) := by
          rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨x, hx, hEq⟩
          have hnr3 : C_mid.disc.disc.core u ∉ T6.Φ '' r₃.surface.image := by
            intro hr3
            obtain ⟨_, _, s_r, hs_reg, hsr_eq, _⟩ := hGood_mid.2 u hr3
            exact Set.disjoint_left.mp hKbl_disj_reg (Or.inr ⟨x, hx, hEq⟩)
              ⟨r₃.surface.parametrization s_r, ⟨s_r, hs_reg, rfl⟩, hsr_eq⟩
          have hBase_sdiff : C_mid.disc.disc.core u ∈ T6.baseCarrier \ T6.Φ '' r₃.surface.image :=
            ⟨Or.inl ⟨x, Or.inl (hr2_sub_T hx), hEq⟩, hnr3⟩
          by_cases hkl : k = l
          · subst hkl
            by_cases hu1 : ‖(u : Euc2)‖ < 1
            · have hcore : C_mid.disc.disc.core u = C_mid.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
                (C_mid.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
              exact hCmid_open_own u.1 hu1 (hcore ▸ hBase_sdiff)
            · have h1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
              have hB : C_mid.disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary t).support :=
                p1bStep3_outletDisk_core_bdy_eq C_mid ▸ ⟨u, h1, rfl⟩
              rcases hB with ⟨z, hz, hzEq⟩
              have hzx := T6.injective (T6.base_sub (Or.inl (T6.tower.outlet_subset t hz))) (hr2_W hx) (hzEq.trans hEq.symm)
              exact Set.disjoint_left.mp (uniDual_terminalBoundary_disj_r2_r3_h2d T6 decL i₁ i₂ t).1 hz (hzx ▸ hx)
          · exact Set.disjoint_left.mp (hCmid_foreign l (Ne.symm hkl)) (mem_range_self u) hBase_sdiff
        have hCmid_disj_h2d_rest : Disjoint (T6.Φ '' ((decL.h₂ i₁ i₂d).support \ B₆d)) (range C_mid.disc.disc.core) := by
          rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨u, hEq⟩
          have hnr3 : C_mid.disc.disc.core u ∉ T6.Φ '' r₃.surface.image := by
            intro hr3
            obtain ⟨_, _, s_r, hs_reg, hsr_eq, _⟩ := hGood_mid.2 u hr3
            exact Set.disjoint_left.mp hKbl_disj_reg (Or.inl (Or.inr ⟨x, hx.1, hEq.symm⟩))
              ⟨r₃.surface.parametrization s_r, ⟨s_r, hs_reg, rfl⟩, hsr_eq⟩
          have hBase_sdiff : C_mid.disc.disc.core u ∈ T6.baseCarrier \ T6.Φ '' r₃.surface.image :=
            ⟨Or.inl ⟨x, Or.inl (hh2d_sub_T hx.1), hEq.symm⟩, hnr3⟩
          by_cases hkl : k = l
          · subst hkl
            by_cases hu1 : ‖(u : Euc2)‖ < 1
            · have hcore : C_mid.disc.disc.core u = C_mid.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
                (C_mid.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
              exact hCmid_open_own u.1 hu1 (hcore ▸ hBase_sdiff)
            · have h1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
              have hB : C_mid.disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary t).support :=
                p1bStep3_outletDisk_core_bdy_eq C_mid ▸ ⟨u, h1, rfl⟩
              rcases hB with ⟨z, hz, hzEq⟩
              have hzx := T6.injective (T6.base_sub (Or.inl (T6.tower.outlet_subset t hz))) (hh2d_W hx.1) (hzEq.trans hEq)
              exact Set.disjoint_left.mp (uniDual_terminalBoundary_disj_r2_r3_h2d T6 decL i₁ i₂ t).2.2 hz (hzx ▸ hx)
          · exact Set.disjoint_left.mp (hCmid_foreign l (Ne.symm hkl)) (mem_range_self u) hBase_sdiff
        have hTor_sub_r2 : T6.Φ '' (r₂.surface.chart ''
            ((r₂.surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))) ⊆
            T6.Φ '' r₂.surface.image := by
          rintro _ ⟨_, ⟨⟨s, w⟩, ⟨⟨pt, hpt, rfl⟩, hw⟩, rfl⟩, rfl⟩
          have hw0 : w = 0 := hw; subst hw0
          exact ⟨r₂.surface.parametrization (r₂.surface.sites.torusInclusion i₂.1.1.1 pt),
            ⟨_, r₂.surface.sites.torus_mem_surface i₂.1.1.2 pt hpt, rfl⟩, rfl⟩
        let K_ext := uniDual_baseRest T6 decL i₁ i₂ ∪ K_P
        have hKext_cl : IsClosed K_ext := hKrest_cl.union hKP_cl
        have hK_tor : Disjoint (K_ext ∪ range C_mid.disc.disc.core)
            (T6.Φ '' (r₂.surface.chart ''
              ((r₂.surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ)))) :=
          Disjoint.union_left (Disjoint.union_left hKrest_tor (hKP_disj_r2.mono_right hTor_sub_r2))
            (hCmid_disj_r2.mono_right hTor_sub_r2)
        have hK_h2d_rest : Disjoint (T6.Φ '' ((decL.h₂ i₁ i₂d).support \ B₆d))
            (K_ext ∪ range C_mid.disc.disc.core) :=
          Disjoint.union_right
            (Disjoint.union_right (hKrest_h2d.symm.mono_left (image_mono sdiff_subset)) hKP_disj_h2d_rest)
            hCmid_disj_h2d_rest
        obtain ⟨DS⟩ := p1bStep3_uniDual_stage2_dualFactory_of_stage6Spec T6 decL i₁ i₂
          hKext_cl hCmid_cl hK_tor hK_h2d_rest
          (hS6 C_mid hCmid_real hCmid_disj_h2d_rest) N
        refine ⟨DS.mono_Kother ?_⟩
        rintro y ⟨hyK, hyW⟩
        rcases hyK with (hFor | hBl) | hP
        · rcases mem_iUnion.mp hFor with ⟨⟨m, hml⟩, hym⟩
          exact (Set.disjoint_left.mp (uniDual_foreign_disj_T6W C1 hml) hym hyW).elim
        · rcases hBl with (h1 | h2) | h3
          · exact Or.inl (Or.inl (Or.inl h1))
          · exact Or.inl (Or.inr h2)
          · exact Or.inr h3
        · exact Or.inl (Or.inl (Or.inr hP))
  -- Step 4: Combine `(C₂, O_X1)` and `(C', O_X2)` into ALL 12 postconditions of `P1BStep3ClearCapOffSideCapEngine`!
  have hG_sub_Kother : range G.disc.disc.core ⊆ K_other :=
    (subset_union_right.trans subset_union_left).trans subset_union_right
  have hKprot_sub_Kother : K_prot ⊆ K_other :=
    (subset_union_left.trans subset_union_left).trans subset_union_right
  have hC'_disj_G : Disjoint (range C'.disc.disc.core) (range G.disc.disc.core) := by
    rw [Set.disjoint_left]; intro y hyC' hyG
    have hyC2 : y ∈ range C₂.disc.disc.core :=
      (hC'_Kinter.subset ⟨hyC', hG_sub_Kother hyG⟩).1
    exact Set.disjoint_left.mp hC₂_disj_G hyC2 hyG
  have hC'_open_own : ∀ u : Euc2, ‖u‖ < 1 →
      C'.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 k).baseCarrier := by
    intro u hu hmem
    let uC : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu.le⟩
    have hcore' : C'.disc.disc.core uC = C'.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) :=
      (C'.disc.disc.extMap_eq (uC, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    have hcore2 : C₂.disc.disc.core uC = C₂.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) :=
      (C₂.disc.disc.extMap_eq (uC, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    have hnr3 : C'.disc.disc.core uC ∉ T6.Φ '' r₃.surface.image := fun hr3 =>
      Set.disjoint_left.mp hC'_disj_r3 (mem_range_self uC) hr3
    have hmemK : C'.disc.disc.core uC ∈ K_other := by
      by_cases hkl : k = l
      · subst hkl; exact Or.inl (Or.inr (hBase_sdiff_Kbl ⟨hcore' ▸ hmem, hnr3⟩))
      · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨k, hkl⟩, hcore' ▸ hmem⟩))
    have hEq := hC'_Kpt uC (Or.inr hmemK)
    exact hC₂_open_own u hu ⟨hcore2 ▸ hEq ▸ hcore' ▸ hmem, hcore2 ▸ hEq ▸ hnr3⟩
  have hC'_foreign : ∀ m, m ≠ k → Disjoint (range C'.disc.disc.core) (C1.T6 m).baseCarrier := by
    intro m hmk; rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hmem
    have hnr3 : C'.disc.disc.core u ∉ T6.Φ '' r₃.surface.image := fun hr3 =>
      Set.disjoint_left.mp hC'_disj_r3 (mem_range_self u) hr3
    have hmemK : C'.disc.disc.core u ∈ K_other := by
      by_cases hml : m = l
      · subst hml; exact Or.inl (Or.inr (hBase_sdiff_Kbl ⟨hmem, hnr3⟩))
      · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨m, hml⟩, hmem⟩))
    have hEq := hC'_Kpt u (Or.inr hmemK)
    exact Set.disjoint_left.mp (hC₂_foreign m hmk) (mem_range_self u) ⟨hEq ▸ hmem, hEq ▸ hnr3⟩
  have hC'_rng_tot : range C'.disc.disc.core ⊆
      range C.disc.disc.core ∪
        (Ω_room \ (K_prot ∪ (⋃ m : OG.κ, (C1.T6 m).baseCarrier) ∪ OG.obstacleWExt)) := by
    intro y hyC'
    by_cases hyC : y ∈ range C.disc.disc.core
    · exact Or.inl hyC
    · right
      rcases hC'_rng hyC' with hyC2 | ⟨hyW, hyNot⟩
      · rcases hC₂_rng hyC2 with hyC'0 | ⟨hyΩ, hyBad⟩
        · exact (hyC hyC'0).elim
        · refine ⟨hyΩ, ?_⟩
          rintro ((hKp | hB) | hObs)
          · exact hyBad (Or.inl (Or.inl hKp))
          · exact hyBad (Or.inl (Or.inr ⟨hB, fun hr3 => Set.disjoint_left.mp hC'_disj_r3 hyC' hr3⟩))
          · exact hyBad (Or.inr hObs)
      · refine ⟨hU_Ω (T6.image_sub hyW), ?_⟩
        rintro ((hKp | hB) | hObs)
        · exact hyNot (Or.inl (hKprot_sub_Kother hKp))
        · rcases mem_iUnion.mp hB with ⟨m, hym⟩
          by_cases hml : m = l
          · subst hml
            exact hyNot (Or.inl (Or.inl (Or.inr (hBase_sdiff_Kbl ⟨hym, fun hr3 => hyNot (Or.inr hr3)⟩))))
          · exact hyNot (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨m, hml⟩, hym⟩))))
        · exact Set.disjoint_left.mp hC'_obs hyC' hObs
  have hC'_Kprot_inter : range C'.disc.disc.core ∩ K_prot = range C.disc.disc.core ∩ K_prot := by
    rw [← hC₂_Kinter]; ext y; constructor
    · rintro ⟨hy1, hyK⟩; exact ⟨(hC'_Kinter.subset ⟨hy1, hKprot_sub_Kother hyK⟩).1, hyK⟩
    · rintro ⟨hy2, hyK⟩; exact ⟨(hC'_Kinter.symm.subset ⟨hy2, hKprot_sub_Kother hyK⟩).1, hyK⟩
  have hC'_Kprot_pt : ∀ u : ClosedD2, C'.disc.disc.core u ∈ K_prot → C'.disc.disc.core u = C.disc.disc.core u := by
    intro u hu
    have h1 := hC'_Kpt u (Or.inr (hKprot_sub_Kother hu))
    exact h1.trans (hC₂_Kpt u (h1 ▸ hu))
  refine ⟨C', O_X1 ∩ O_X2, hC'_disj_G, hC'_fin, hC'_open_own, hC'_foreign, hC'_obs,
    hC'_rng_tot, hC'_Kprot_inter, hC'_Kprot_pt,
    hOX1_o.inter hOX2_o, subset_inter hX_OX1 hX_OX2, ?_, ?_⟩
  · intro u hu
    rcases hu with hC | hC'
    · have h1 := hC₂_OX1_pt u (Or.inl hC.1)
      exact (hC'_OX2_pt u (Or.inl (h1.symm ▸ hC.2))).trans h1
    · have h1 := hC'_OX2_pt u (Or.inr hC'.2)
      exact h1.trans (hC₂_OX1_pt u (Or.inr (h1 ▸ hC'.1)))
  · intro u hu
    have h1 := hC₂_OX1_pt u (Or.inl hu.1)
    exact (hC'_OX2_germ u (h1.symm ▸ hu.2)).trans (hC₂_OX1_germ u hu.1)

/-- **Sharp Untwisted Stage-6 Mode-I Clearing Engine (`p1bStep3_uniDual_clearCapOffSideCap_modeI_untwisted`)**:
Instantiates `p1bStep3_uniDual_clearCapOffSideCap_of_stage6Spec` with `UniDual_01`
(`p1bStep3_uniDual_stage6_modeI_embedded_coreAvoid`), closing all 12 postconditions of
`P1BStep3ClearCapOffSideCapEngine` whenever the Stage-6 `.first` caps on the dual Stage-2 branch
`(dec l).h₂ i₁ i₂d` are untwisted (`outletRotation (p, .first) = 1`)! -/
theorem p1bStep3_uniDual_clearCapOffSideCap_modeI_untwisted
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (dec : ∀ m, SixLevelTowerDecomp (C1.T6 m).tower)
    {k : OG.κ} {t : (C1.T6 k).tower.Terminal}
    (C : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t))
    (hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.disc.core p.1 = C.disc.disc.core p.2}.Finite)
    (hC_open_own : ∀ u : Euc2, ‖u‖ < 1 →
      C.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 k).baseCarrier)
    (hC_foreign : ∀ m, m ≠ k → Disjoint (range C.disc.disc.core) (C1.T6 m).baseCarrier)
    (hC_obs : Disjoint (range C.disc.disc.core) OG.obstacleWExt)
    {l : OG.κ} {s : (C1.T6 l).tower.Terminal}
    (G : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 l).tower.terminalBoundary s) (C1.T6 l).Φ ((C1.T6 l).D_o s) ((C1.T6 l).U_mod s))
    (hne : (⟨k, t⟩ : Σ m, (C1.T6 m).tower.Terminal) ≠ ⟨l, s⟩)
    (hG_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ G.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite)
    (hG_open_own : ∀ u : Euc2, ‖u‖ < 1 →
      G.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 l).baseCarrier)
    (hG_foreign : ∀ m, m ≠ l → Disjoint (range G.disc.disc.core) (C1.T6 m).baseCarrier)
    (hG_obs : Disjoint (range G.disc.disc.core) OG.obstacleWExt)
    (hCG_fin : {p : ClosedD2 × ClosedD2 | C.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite)
    (hCG_transv : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
      manifoldTransverseSign4D P.orient
        (discCoreMap4D C.disc.disc) (discCoreMap4D G.disc.disc) x.1 y.1 ≠ 0)
    (hCG_simple_C : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ∀ v : ClosedD2, C.disc.disc.core v = C.disc.disc.core x → v = x)
    (hCG_simple_G : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ∀ w : ClosedD2, G.disc.disc.core w = G.disc.disc.core y → w = y)
    {Ω_room K_prot X_keep : Set M}
    (hΩ_open : IsOpen Ω_room)
    (hG_Ω : range G.disc.disc.core ⊆ Ω_room)
    (hU_Ω : H5.U l ⊆ Ω_room)
    (hK_cl : IsClosed K_prot)
    (hK_base : Disjoint K_prot ((C1.T6 l).baseCarrier \
      (C1.T6 l).Φ '' (⋃ (u : (C1.T6 l).tower.Terminal) (_ : u ≠ s),
        ((C1.T6 l).tower.terminalBoundary u).support)))
    (hK_real : P1BStep3RealNormalNearStage6 (C1.T6 l) (dec l)
      ((dec l).terminalToSigma s).1.1
      (p1bStep3_dualStage2Outlet (dec l) ((dec l).terminalToSigma s).1.2.1) K_prot)
    (hK_G_fin : {u : ClosedD2 | G.disc.disc.core u ∈ K_prot}.Finite)
    (hK_disj_CG : Disjoint (range C.disc.disc.core ∩ range G.disc.disc.core) K_prot)
    (hX_fin : X_keep.Finite)
    (hX_disj_G : Disjoint X_keep (range G.disc.disc.core))
    (hX_disj_base : Disjoint X_keep (C1.T6 l).baseCarrier)
    (hFirstUntwisted :
      let i₁ := ((dec l).terminalToSigma s).1.1
      let i₂d := p1bStep3_dualStage2Outlet (dec l) ((dec l).terminalToSigma s).1.2.1
      ∀ (i₃ : ((dec l).r₃ i₁ i₂d).Outlet) (i₄ : ((dec l).r₄ i₁ i₂d i₃).Outlet)
        (i₅ : ((dec l).r₅ i₁ i₂d i₃ i₄).Outlet)
        (p : ((dec l).r₆ i₁ i₂d i₃ i₄ i₅).surface.sites.sites),
        ((dec l).r₆ i₁ i₂d i₃ i₄ i₅).surface.outletRotation (p, .first) = 1) :
    ∃ (C' : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t))
      (O_X : Set M),
      Disjoint (range C'.disc.disc.core) (range G.disc.disc.core) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.disc.core p.1 = C'.disc.disc.core p.2}.Finite ∧
      (∀ u : Euc2, ‖u‖ < 1 → C'.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 k).baseCarrier) ∧
      (∀ m, m ≠ k → Disjoint (range C'.disc.disc.core) (C1.T6 m).baseCarrier) ∧
      Disjoint (range C'.disc.disc.core) OG.obstacleWExt ∧
      range C'.disc.disc.core ⊆
        range C.disc.disc.core ∪
          (Ω_room \ (K_prot ∪ (⋃ m : OG.κ, (C1.T6 m).baseCarrier) ∪ OG.obstacleWExt)) ∧
      range C'.disc.disc.core ∩ K_prot = range C.disc.disc.core ∩ K_prot ∧
      (∀ u : ClosedD2, C'.disc.disc.core u ∈ K_prot → C'.disc.disc.core u = C.disc.disc.core u) ∧
      IsOpen O_X ∧ X_keep ⊆ O_X ∧
      (∀ u : ClosedD2, (C.disc.disc.core u ∈ O_X ∨ C'.disc.disc.core u ∈ O_X) →
        C'.disc.disc.core u = C.disc.disc.core u) ∧
      (∀ u : ClosedD2, C.disc.disc.core u ∈ O_X →
        discCoreMap4D C'.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc.disc) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let T6 := C1.T6 l
  let decL := dec l
  let i₁ := (decL.terminalToSigma s).1.1
  let i₂ := (decL.terminalToSigma s).1.2.1
  let i₂d := p1bStep3_dualStage2Outlet decL i₂
  let K_rest := uniDual_baseRest T6 decL i₁ i₂
  obtain ⟨hKrest_cl, _, hKrest_h2d, _⟩ := uniDual_baseRest_props T6 decL i₁ i₂ (hCol l decL i₁)
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext l (T6.image_sub hx)
  have ha₁ : (Tower.attach decL.r₁ decL.h₁).Admissible := decL.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (decL.r₂ i₁) (decL.h₂ i₁)).Admissible := decL.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (decL.r₃ i₁ i₂d) (decL.h₃ i₁ i₂d)).Admissible := decL.eq₃ i₁ i₂d ▸ ha₂.sub i₂d
  have hh2d_sub_T : (decL.h₂ i₁ i₂d).support ⊆ T6.tower.support := by
    intro x hx; rw [decL.eq₁]; refine Tower.child_subset decL.h₁ i₁ ?_
    rw [decL.eq₂ i₁]; exact Tower.child_subset (decL.h₂ i₁) i₂d hx
  have hh2d_W : (decL.h₂ i₁ i₂d).support ⊆ T6.W := hh2d_sub_T.trans (subset_union_left.trans T6.base_sub)
  have hG_cl : IsClosed (range G.disc.disc.core) := (isCompact_range G.disc.disc.core.continuous).isClosed
  have hG_disj_h2d : Disjoint (range G.disc.disc.core) (T6.Φ '' (decL.h₂ i₁ i₂d).support) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨x, hx, hEq⟩
    by_cases hu1 : ‖(u : Euc2)‖ < 1
    · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact hG_open_own u.1 hu1 (hcore ▸ hEq ▸ Or.inl ⟨x, Or.inl (hh2d_sub_T hx), rfl⟩)
    · have h1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
      have hB : G.disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary s).support :=
        p1bStep3_outletDisk_core_bdy_eq G ▸ ⟨u, h1, rfl⟩
      rcases hB with ⟨z, hz, hzEq⟩
      have hzx := T6.injective (T6.base_sub (Or.inl (T6.tower.outlet_subset s hz))) (hh2d_W hx) (hzEq.trans hEq.symm)
      -- `s` lies under `(i₁, i₂)`, so `terminalBoundary s ⊆ (decL.h₂ i₁ i₂).interiorSupport`, disjoint from `h₂ i₁ i₂d`!
      let a₃ := (decL.terminalToSigma s).1.2.2.1
      let a₄ := (decL.terminalToSigma s).1.2.2.2.1
      let a₅ := (decL.terminalToSigma s).1.2.2.2.2
      let ao := (decL.terminalToSigma s).2
      have hs_symm : s = decL.terminalToSigma.symm ⟨⟨i₁, i₂, a₃, a₄, a₅⟩, ao⟩ :=
        (decL.terminalToSigma.symm_apply_apply s).symm
      have ha₃_s : (Tower.attach (decL.r₃ i₁ i₂) (decL.h₃ i₁ i₂)).Admissible := decL.eq₃ i₁ i₂ ▸ ha₂.sub i₂
      have ha₄_s : (Tower.attach (decL.r₄ i₁ i₂ a₃) (decL.h₄ i₁ i₂ a₃)).Admissible := decL.eq₄ i₁ i₂ a₃ ▸ ha₃_s.sub a₃
      have ha₅_s : (Tower.attach (decL.r₅ i₁ i₂ a₃ a₄) (decL.h₅ i₁ i₂ a₃ a₄)).Admissible := decL.eq₅ i₁ i₂ a₃ a₄ ▸ ha₄_s.sub a₄
      have ha₆_s : (Tower.attach (decL.r₆ i₁ i₂ a₃ a₄ a₅) (decL.h₆ i₁ i₂ a₃ a₄ a₅)).Admissible :=
        decL.eq₆ i₁ i₂ a₃ a₄ a₅ ▸ ha₅_s.sub a₅
      have hz_h2 : z ∈ (decL.h₂ i₁ i₂).interiorSupport := by
        rw [hs_symm, decL.terminalBoundary_symm ⟨i₁, i₂, a₃, a₄, a₅⟩ ao, (ha₆_s.entry ao).framedCircle_image_eq] at hz
        have h5 : z ∈ (decL.h₅ i₁ i₂ a₃ a₄ a₅).interiorSupport := by
          rw [decL.eq₆ i₁ i₂ a₃ a₄ a₅]
          exact Tower.stageInterior_subset _ (Or.inl ((decL.r₆ i₁ i₂ a₃ a₄ a₅).surface.outgoingBoundary_subset_interior ao.1 hz))
        have h4 : z ∈ (decL.h₄ i₁ i₂ a₃ a₄).interiorSupport := by
          rw [decL.eq₅ i₁ i₂ a₃ a₄]; exact uniDual_child_int_sub_parent_int ha₅_s a₅ h5
        have h3 : z ∈ (decL.h₃ i₁ i₂ a₃).interiorSupport := by
          rw [decL.eq₄ i₁ i₂ a₃]; exact uniDual_child_int_sub_parent_int ha₄_s a₄ h4
        rw [decL.eq₃ i₁ i₂]; exact uniDual_child_int_sub_parent_int ha₃_s a₃ h3
      exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint (p1bStep3_dualStage2Outlet_ne decL i₂).symm) hz_h2 (hzx ▸ hx)
  have hReal_disj : ∀ {S : Set M}, IsClosed S → Disjoint S (T6.Φ '' (decL.h₂ i₁ i₂d).support) →
      P1BStep3RealNormalNearStage6 T6 decL i₁ i₂d S := fun {S} hS_cl hS_disj i₃ i₄ i₅ o _ _ => by
    refine ⟨T6.W ∩ T6.Φ ⁻¹' Sᶜ, T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hS_cl.isOpen_compl,
      fun x hx => ?_, fun _ hy hS => (hy.2 hS).elim⟩
    have hx_h2d : x ∈ (decL.h₂ i₁ i₂d).support := by
      rw [decL.eq₃ i₁ i₂d]
      refine Tower.child_subset _ i₃ ?_; rw [decL.eq₄ i₁ i₂d i₃]
      refine Tower.child_subset _ i₄ ?_; rw [decL.eq₅ i₁ i₂d i₃ i₄]
      refine Tower.child_subset _ i₅ ?_; rw [decL.eq₆ i₁ i₂d i₃ i₄ i₅]
      exact Tower.stage _ (subset_union_left ((decL.r₆ i₁ i₂d i₃ i₄ i₅).surface.outgoingBoundary_subset_interior o.1 hx).1)
    exact ⟨hh2d_W hx_h2d, fun hS => Set.disjoint_left.mp hS_disj hS ⟨x, hx_h2d, rfl⟩⟩
  refine p1bStep3_uniDual_clearCapOffSideCap_of_stage6Spec C1 hCol dec C hC_fin hC_open_own
    hC_foreign hC_obs G hne hG_fin hG_open_own hG_foreign hG_obs hCG_fin hCG_transv
    hCG_simple_C hCG_simple_G hΩ_open hG_Ω hU_Ω hK_cl hK_base hK_G_fin hK_disj_CG
    hX_fin hX_disj_G hX_disj_base ?_
  intro C_mid; dsimp only; intro hCmid_real hCmid_disj_h2d i₃ i₄ i₅ U₅ hU₅_o hU₅_W hU₅_int hU₅_disj
  have ha₄ : (Tower.attach (decL.r₄ i₁ i₂d i₃) (decL.h₄ i₁ i₂d i₃)).Admissible := decL.eq₄ i₁ i₂d i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach (decL.r₅ i₁ i₂d i₃ i₄) (decL.h₅ i₁ i₂d i₃ i₄)).Admissible := decL.eq₅ i₁ i₂d i₃ i₄ ▸ ha₄.sub i₄
  have hr6_sub_h2d : (decL.r₆ i₁ i₂d i₃ i₄ i₅).support ⊆ (decL.h₂ i₁ i₂d).support := by
    intro x hx
    rw [decL.eq₃ i₁ i₂d]; refine Tower.child_subset _ i₃ ?_
    rw [decL.eq₄ i₁ i₂d i₃]; refine Tower.child_subset _ i₄ ?_
    rw [decL.eq₅ i₁ i₂d i₃ i₄]; refine Tower.child_subset _ i₅ ?_
    rw [decL.eq₆ i₁ i₂d i₃ i₄ i₅]; exact Tower.stage _ hx
  have hr6_sdiff_sub_h2d_rest : (decL.r₆ i₁ i₂d i₃ i₄ i₅).support \
      (⋃ o : (decL.r₆ i₁ i₂d i₃ i₄ i₅).Outlet, ((decL.r₆ i₁ i₂d i₃ i₄ i₅).outletCircle o).support) ⊆
      (decL.h₂ i₁ i₂d).support \
        ⋃ (i₃' : (decL.r₃ i₁ i₂d).Outlet) (i₄' : (decL.r₄ i₁ i₂d i₃').Outlet)
          (i₅' : (decL.r₅ i₁ i₂d i₃' i₄').Outlet) (o' : (decL.r₆ i₁ i₂d i₃' i₄' i₅').Outlet),
          ((decL.r₆ i₁ i₂d i₃' i₄' i₅').outletCircle o').support := by
    intro x ⟨hx6, hxnB6⟩
    refine ⟨hr6_sub_h2d hx6, fun hB => ?_⟩
    rcases mem_iUnion.mp hB with ⟨i₃', hB⟩
    rcases mem_iUnion.mp hB with ⟨i₄', hB⟩
    rcases mem_iUnion.mp hB with ⟨i₅', hB⟩
    rcases mem_iUnion.mp hB with ⟨o', ho'⟩
    have ha₄' : (Tower.attach (decL.r₄ i₁ i₂d i₃') (decL.h₄ i₁ i₂d i₃')).Admissible := decL.eq₄ i₁ i₂d i₃' ▸ ha₃.sub i₃'
    have ha₅' : (Tower.attach (decL.r₅ i₁ i₂d i₃' i₄') (decL.h₅ i₁ i₂d i₃' i₄')).Admissible := decL.eq₅ i₁ i₂d i₃' i₄' ▸ ha₄'.sub i₄'
    have ho'_int6 : x ∈ (decL.h₅ i₁ i₂d i₃' i₄' i₅').interiorSupport := by
      rw [decL.eq₆ i₁ i₂d i₃' i₄' i₅']
      exact Tower.stageInterior_subset _ (Or.inl ((decL.r₆ i₁ i₂d i₃' i₄' i₅').surface.outgoingBoundary_subset_interior o'.1 ho'))
    by_cases h3 : i₃ = i₃'
    · subst h3
      by_cases h4 : i₄ = i₄'
      · subst h4
        by_cases h5 : i₅ = i₅'
        · subst h5; exact hxnB6 (mem_iUnion.mpr ⟨o', ho'⟩)
        · exact Set.disjoint_left.mp (ha₅.sibling_interior_disjoint (Ne.symm h5)) ho'_int6
            (decL.eq₆ i₁ i₂d i₃ i₄ i₅ ▸ Tower.stage _ hx6)
      · have hsub5' : (decL.h₅ i₁ i₂d i₃ i₄' i₅').interiorSupport ⊆ (decL.h₄ i₁ i₂d i₃ i₄').interiorSupport := by
          rw [decL.eq₅ i₁ i₂d i₃ i₄']; exact uniDual_child_int_sub_parent_int ha₅' i₅'
        have hx4 : x ∈ (decL.h₄ i₁ i₂d i₃ i₄).support := by
          rw [decL.eq₅ i₁ i₂d i₃ i₄]; exact Tower.child_subset _ i₅ (decL.eq₆ i₁ i₂d i₃ i₄ i₅ ▸ Tower.stage _ hx6)
        exact Set.disjoint_left.mp (ha₄.sibling_interior_disjoint (Ne.symm h4)) (hsub5' ho'_int6) hx4
    · have hsub5' : (decL.h₅ i₁ i₂d i₃' i₄' i₅').interiorSupport ⊆ (decL.h₄ i₁ i₂d i₃' i₄').interiorSupport := by
        rw [decL.eq₅ i₁ i₂d i₃' i₄']; exact uniDual_child_int_sub_parent_int ha₅' i₅'
      have hsub4' : (decL.h₄ i₁ i₂d i₃' i₄').interiorSupport ⊆ (decL.h₃ i₁ i₂d i₃').interiorSupport := by
        rw [decL.eq₄ i₁ i₂d i₃']; exact uniDual_child_int_sub_parent_int ha₄' i₄'
      have hx3 : x ∈ (decL.h₃ i₁ i₂d i₃).support := by
        rw [decL.eq₄ i₁ i₂d i₃]
        exact Tower.child_subset _ i₄ (decL.eq₅ i₁ i₂d i₃ i₄ ▸
          Tower.child_subset _ i₅ (decL.eq₆ i₁ i₂d i₃ i₄ i₅ ▸ Tower.stage _ hx6))
      exact Set.disjoint_left.mp (ha₃.sibling_interior_disjoint (Ne.symm h3)) (hsub4' (hsub5' ho'_int6)) hx3
  have hKprot_disj_r6 : Disjoint (T6.Φ '' ((decL.r₆ i₁ i₂d i₃ i₄ i₅).support \
      ⋃ o, ((decL.r₆ i₁ i₂d i₃ i₄ i₅).outletCircle o).support)) K_prot := by
    refine hK_base.symm.mono_left ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx' := hr6_sdiff_sub_h2d_rest hx
    refine ⟨Or.inl ⟨x, Or.inl (hh2d_sub_T hx'.1), rfl⟩, fun ⟨z, hz, hzEq⟩ => ?_⟩
    rcases mem_iUnion₂.mp hz with ⟨u, _, hu⟩
    have hzx := T6.injective (T6.base_sub (Or.inl (T6.tower.outlet_subset u hu))) (hh2d_W hx'.1) hzEq
    exact Set.disjoint_left.mp (uniDual_terminalBoundary_disj_r2_r3_h2d T6 decL i₁ i₂ u).2.2 hu (hzx ▸ hx')
  have hX_disj_h2d : Disjoint X_keep (T6.Φ '' (decL.h₂ i₁ i₂d).support) :=
    hX_disj_base.mono_right fun _ ⟨x, hx, hEq⟩ => Or.inl ⟨x, Or.inl (hh2d_sub_T hx), hEq⟩
  have hK_all_cl : IsClosed ((K_rest ∪ (K_prot ∪ range G.disc.disc.core ∪ X_keep)) ∪ range C_mid.disc.disc.core) :=
    (hKrest_cl.union ((hK_cl.union hG_cl).union hX_fin.isClosed)).union
      (isCompact_range C_mid.disc.disc.core.continuous).isClosed
  have hK_rest6 : Disjoint (T6.Φ '' ((decL.r₆ i₁ i₂d i₃ i₄ i₅).support \
      ⋃ o, ((decL.r₆ i₁ i₂d i₃ i₄ i₅).outletCircle o).support))
      ((K_rest ∪ (K_prot ∪ range G.disc.disc.core ∪ X_keep)) ∪ range C_mid.disc.disc.core) :=
    Disjoint.union_right
      (Disjoint.union_right (hKrest_h2d.symm.mono_left (image_mono (sdiff_subset.trans hr6_sub_h2d)))
        (Disjoint.union_right (Disjoint.union_right hKprot_disj_r6
          (hG_disj_h2d.symm.mono_left (image_mono (sdiff_subset.trans hr6_sub_h2d))))
          (hX_disj_h2d.symm.mono_left (image_mono (sdiff_subset.trans hr6_sub_h2d)))))
      (hCmid_disj_h2d.mono_left (image_mono hr6_sdiff_sub_h2d_rest))
  have hK_real_all : P1BStep3RealNormalNearStage6 T6 decL i₁ i₂d
      ((K_rest ∪ (K_prot ∪ range G.disc.disc.core ∪ X_keep)) ∪ range C_mid.disc.disc.core) :=
    p1bStep3_realNormalNearStage6_union
      (p1bStep3_realNormalNearStage6_union (hReal_disj hKrest_cl hKrest_h2d)
        (p1bStep3_realNormalNearStage6_union
          (p1bStep3_realNormalNearStage6_union hK_real (hReal_disj hG_cl hG_disj_h2d))
          (hReal_disj hX_fin.isClosed hX_disj_h2d)))
      hCmid_real
  exact p1bStep3_uniDual_stage6_modeI_embedded_coreAvoid
    (decL.r₆ i₁ i₂d i₃ i₄ i₅) (decL.h₆ i₁ i₂d i₃ i₄ i₅) (hFirstUntwisted i₃ i₄ i₅)
    T6.openW T6.smooth T6.regular T6.injective (hr6_sub_h2d.trans hh2d_W) hW_obs
    hU₅_o hU₅_W hU₅_int hU₅_disj hK_all_cl hK_rest6 (hK_real_all i₃ i₄ i₅)

/-- **Unconditional Stage-6 Mode-II Clearing Engine (`p1bStep3_uniDual_clearCapOffSideCap_modeII`)**:
100% UNCONDITIONAL for ANY Stage-6 `r₆` (arbitrary twisted `.first` caps, ANY `k ∈ ℤ`!): given
pairwise-disjoint embedded `.second`-outlet auxiliary disks `D_aux` on `(dec l).h₂ i₁ i₂d`,
closes all 12 postconditions of `P1BStep3ClearCapOffSideCapEngine`! -/
theorem p1bStep3_uniDual_clearCapOffSideCap_modeII
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (dec : ∀ m, SixLevelTowerDecomp (C1.T6 m).tower)
    {k : OG.κ} {t : (C1.T6 k).tower.Terminal}
    (C : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t))
    (hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.disc.core p.1 = C.disc.disc.core p.2}.Finite)
    (hC_open_own : ∀ u : Euc2, ‖u‖ < 1 →
      C.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 k).baseCarrier)
    (hC_foreign : ∀ m, m ≠ k → Disjoint (range C.disc.disc.core) (C1.T6 m).baseCarrier)
    (hC_obs : Disjoint (range C.disc.disc.core) OG.obstacleWExt)
    {l : OG.κ} {s : (C1.T6 l).tower.Terminal}
    (G : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 l).tower.terminalBoundary s) (C1.T6 l).Φ ((C1.T6 l).D_o s) ((C1.T6 l).U_mod s))
    (hne : (⟨k, t⟩ : Σ m, (C1.T6 m).tower.Terminal) ≠ ⟨l, s⟩)
    (hG_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ G.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite)
    (hG_open_own : ∀ u : Euc2, ‖u‖ < 1 →
      G.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 l).baseCarrier)
    (hG_foreign : ∀ m, m ≠ l → Disjoint (range G.disc.disc.core) (C1.T6 m).baseCarrier)
    (hG_obs : Disjoint (range G.disc.disc.core) OG.obstacleWExt)
    (hCG_fin : {p : ClosedD2 × ClosedD2 | C.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite)
    (hCG_transv : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
      manifoldTransverseSign4D P.orient
        (discCoreMap4D C.disc.disc) (discCoreMap4D G.disc.disc) x.1 y.1 ≠ 0)
    (hCG_simple_C : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ∀ v : ClosedD2, C.disc.disc.core v = C.disc.disc.core x → v = x)
    (hCG_simple_G : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ∀ w : ClosedD2, G.disc.disc.core w = G.disc.disc.core y → w = y)
    {Ω_room K_prot X_keep : Set M}
    (hΩ_open : IsOpen Ω_room)
    (hG_Ω : range G.disc.disc.core ⊆ Ω_room)
    (hU_Ω : H5.U l ⊆ Ω_room)
    (hK_cl : IsClosed K_prot)
    (hK_base : Disjoint K_prot ((C1.T6 l).baseCarrier \
      (C1.T6 l).Φ '' (⋃ (u : (C1.T6 l).tower.Terminal) (_ : u ≠ s),
        ((C1.T6 l).tower.terminalBoundary u).support)))
    (hK_real : P1BStep3RealNormalNearStage6 (C1.T6 l) (dec l)
      ((dec l).terminalToSigma s).1.1
      (p1bStep3_dualStage2Outlet (dec l) ((dec l).terminalToSigma s).1.2.1) K_prot)
    (hK_G_fin : {u : ClosedD2 | G.disc.disc.core u ∈ K_prot}.Finite)
    (hK_disj_CG : Disjoint (range C.disc.disc.core ∩ range G.disc.disc.core) K_prot)
    (hX_fin : X_keep.Finite)
    (hX_disj_G : Disjoint X_keep (range G.disc.disc.core))
    (hX_disj_base : Disjoint X_keep (C1.T6 l).baseCarrier)
    (hAux : ∀ (C_mid : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t)),
      let i₁ := ((dec l).terminalToSigma s).1.1
      let i₂ := ((dec l).terminalToSigma s).1.2.1
      let i₂d := p1bStep3_dualStage2Outlet (dec l) i₂
      let K_ext := uniDual_baseRest (C1.T6 l) (dec l) i₁ i₂ ∪
        (K_prot ∪ range G.disc.disc.core ∪ X_keep)
      ∀ (i₃ : ((dec l).r₃ i₁ i₂d).Outlet) (i₄ : ((dec l).r₄ i₁ i₂d i₃).Outlet)
        (i₅ : ((dec l).r₅ i₁ i₂d i₃ i₄).Outlet) (U₅ : Set complexTwoSpace),
        IsOpen U₅ → U₅ ⊆ (C1.T6 l).W →
        ((dec l).r₆ i₁ i₂d i₃ i₄ i₅).interiorSupport ⊆ U₅ →
        Disjoint U₅ ((dec l).r₆ i₁ i₂d i₃ i₄ i₅).surface.attachingBoundary.support →
        ∃ D_aux : ((dec l).r₆ i₁ i₂d i₃ i₄ i₅).Outlet → ambientSelfMap,
          (∀ o, DiffeoOn (D_aux o) (zeroSlice closedUnitDisk)) ∧
          (∀ o, SameBoundaryGerm (D_aux o) (((dec l).r₆ i₁ i₂d i₃ i₄ i₅).outletCircle o).chart) ∧
          (∀ o, D_aux o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U₅) ∧
          (∀ o, Disjoint (D_aux o '' zeroSlice (ball (0 : ℂ) 1)) ((dec l).r₆ i₁ i₂d i₃ i₄ i₅).support) ∧
          (∀ o, Disjoint ((C1.T6 l).Φ '' (D_aux o '' zeroSlice (ball (0 : ℂ) 1)))
            (K_ext ∪ range C_mid.disc.disc.core)) ∧
          Pairwise fun o₁ o₂ =>
            Disjoint (D_aux o₁ '' zeroSlice (ball (0 : ℂ) 1)) (D_aux o₂ '' zeroSlice (ball (0 : ℂ) 1))) :
    ∃ (C' : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t))
      (O_X : Set M),
      Disjoint (range C'.disc.disc.core) (range G.disc.disc.core) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.disc.core p.1 = C'.disc.disc.core p.2}.Finite ∧
      (∀ u : Euc2, ‖u‖ < 1 → C'.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 k).baseCarrier) ∧
      (∀ m, m ≠ k → Disjoint (range C'.disc.disc.core) (C1.T6 m).baseCarrier) ∧
      Disjoint (range C'.disc.disc.core) OG.obstacleWExt ∧
      range C'.disc.disc.core ⊆
        range C.disc.disc.core ∪
          (Ω_room \ (K_prot ∪ (⋃ m : OG.κ, (C1.T6 m).baseCarrier) ∪ OG.obstacleWExt)) ∧
      range C'.disc.disc.core ∩ K_prot = range C.disc.disc.core ∩ K_prot ∧
      (∀ u : ClosedD2, C'.disc.disc.core u ∈ K_prot → C'.disc.disc.core u = C.disc.disc.core u) ∧
      IsOpen O_X ∧ X_keep ⊆ O_X ∧
      (∀ u : ClosedD2, (C.disc.disc.core u ∈ O_X ∨ C'.disc.disc.core u ∈ O_X) →
        C'.disc.disc.core u = C.disc.disc.core u) ∧
      (∀ u : ClosedD2, C.disc.disc.core u ∈ O_X →
        discCoreMap4D C'.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc.disc) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let T6 := C1.T6 l
  let decL := dec l
  let i₁ := (decL.terminalToSigma s).1.1
  let i₂ := (decL.terminalToSigma s).1.2.1
  let i₂d := p1bStep3_dualStage2Outlet decL i₂
  let K_rest := uniDual_baseRest T6 decL i₁ i₂
  obtain ⟨hKrest_cl, _, hKrest_h2d, _⟩ := uniDual_baseRest_props T6 decL i₁ i₂ (hCol l decL i₁)
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext l (T6.image_sub hx)
  have ha₁ : (Tower.attach decL.r₁ decL.h₁).Admissible := decL.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (decL.r₂ i₁) (decL.h₂ i₁)).Admissible := decL.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (decL.r₃ i₁ i₂d) (decL.h₃ i₁ i₂d)).Admissible := decL.eq₃ i₁ i₂d ▸ ha₂.sub i₂d
  have hh2d_sub_T : (decL.h₂ i₁ i₂d).support ⊆ T6.tower.support := by
    intro x hx; rw [decL.eq₁]; refine Tower.child_subset decL.h₁ i₁ ?_
    rw [decL.eq₂ i₁]; exact Tower.child_subset (decL.h₂ i₁) i₂d hx
  have hh2d_W : (decL.h₂ i₁ i₂d).support ⊆ T6.W := hh2d_sub_T.trans (subset_union_left.trans T6.base_sub)
  have hG_cl : IsClosed (range G.disc.disc.core) := (isCompact_range G.disc.disc.core.continuous).isClosed
  have hG_disj_h2d : Disjoint (range G.disc.disc.core) (T6.Φ '' (decL.h₂ i₁ i₂d).support) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨x, hx, hEq⟩
    by_cases hu1 : ‖(u : Euc2)‖ < 1
    · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact hG_open_own u.1 hu1 (hcore ▸ hEq ▸ Or.inl ⟨x, Or.inl (hh2d_sub_T hx), rfl⟩)
    · have h1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
      have hB : G.disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary s).support :=
        p1bStep3_outletDisk_core_bdy_eq G ▸ ⟨u, h1, rfl⟩
      rcases hB with ⟨z, hz, hzEq⟩
      have hzx := T6.injective (T6.base_sub (Or.inl (T6.tower.outlet_subset s hz))) (hh2d_W hx) (hzEq.trans hEq.symm)
      let a₃ := (decL.terminalToSigma s).1.2.2.1
      let a₄ := (decL.terminalToSigma s).1.2.2.2.1
      let a₅ := (decL.terminalToSigma s).1.2.2.2.2
      let ao := (decL.terminalToSigma s).2
      have hs_symm : s = decL.terminalToSigma.symm ⟨⟨i₁, i₂, a₃, a₄, a₅⟩, ao⟩ :=
        (decL.terminalToSigma.symm_apply_apply s).symm
      have ha₃_s : (Tower.attach (decL.r₃ i₁ i₂) (decL.h₃ i₁ i₂)).Admissible := decL.eq₃ i₁ i₂ ▸ ha₂.sub i₂
      have ha₄_s : (Tower.attach (decL.r₄ i₁ i₂ a₃) (decL.h₄ i₁ i₂ a₃)).Admissible := decL.eq₄ i₁ i₂ a₃ ▸ ha₃_s.sub a₃
      have ha₅_s : (Tower.attach (decL.r₅ i₁ i₂ a₃ a₄) (decL.h₅ i₁ i₂ a₃ a₄)).Admissible := decL.eq₅ i₁ i₂ a₃ a₄ ▸ ha₄_s.sub a₄
      have ha₆_s : (Tower.attach (decL.r₆ i₁ i₂ a₃ a₄ a₅) (decL.h₆ i₁ i₂ a₃ a₄ a₅)).Admissible :=
        decL.eq₆ i₁ i₂ a₃ a₄ a₅ ▸ ha₅_s.sub a₅
      have hz_h2 : z ∈ (decL.h₂ i₁ i₂).interiorSupport := by
        rw [hs_symm, decL.terminalBoundary_symm ⟨i₁, i₂, a₃, a₄, a₅⟩ ao, (ha₆_s.entry ao).framedCircle_image_eq] at hz
        have h5 : z ∈ (decL.h₅ i₁ i₂ a₃ a₄ a₅).interiorSupport := by
          rw [decL.eq₆ i₁ i₂ a₃ a₄ a₅]
          exact Tower.stageInterior_subset _ (Or.inl ((decL.r₆ i₁ i₂ a₃ a₄ a₅).surface.outgoingBoundary_subset_interior ao.1 hz))
        have h4 : z ∈ (decL.h₄ i₁ i₂ a₃ a₄).interiorSupport := by
          rw [decL.eq₅ i₁ i₂ a₃ a₄]; exact uniDual_child_int_sub_parent_int ha₅_s a₅ h5
        have h3 : z ∈ (decL.h₃ i₁ i₂ a₃).interiorSupport := by
          rw [decL.eq₄ i₁ i₂ a₃]; exact uniDual_child_int_sub_parent_int ha₄_s a₄ h4
        rw [decL.eq₃ i₁ i₂]; exact uniDual_child_int_sub_parent_int ha₃_s a₃ h3
      exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint (p1bStep3_dualStage2Outlet_ne decL i₂).symm) hz_h2 (hzx ▸ hx)
  have hReal_disj : ∀ {S : Set M}, IsClosed S → Disjoint S (T6.Φ '' (decL.h₂ i₁ i₂d).support) →
      P1BStep3RealNormalNearStage6 T6 decL i₁ i₂d S := fun {S} hS_cl hS_disj i₃ i₄ i₅ o _ _ => by
    refine ⟨T6.W ∩ T6.Φ ⁻¹' Sᶜ, T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hS_cl.isOpen_compl,
      fun x hx => ?_, fun _ hy hS => (hy.2 hS).elim⟩
    have hx_h2d : x ∈ (decL.h₂ i₁ i₂d).support := by
      rw [decL.eq₃ i₁ i₂d]
      refine Tower.child_subset _ i₃ ?_; rw [decL.eq₄ i₁ i₂d i₃]
      refine Tower.child_subset _ i₄ ?_; rw [decL.eq₅ i₁ i₂d i₃ i₄]
      refine Tower.child_subset _ i₅ ?_; rw [decL.eq₆ i₁ i₂d i₃ i₄ i₅]
      exact Tower.stage _ (subset_union_left ((decL.r₆ i₁ i₂d i₃ i₄ i₅).surface.outgoingBoundary_subset_interior o.1 hx).1)
    exact ⟨hh2d_W hx_h2d, fun hS => Set.disjoint_left.mp hS_disj hS ⟨x, hx_h2d, rfl⟩⟩
  refine p1bStep3_uniDual_clearCapOffSideCap_of_stage6Spec C1 hCol dec C hC_fin hC_open_own
    hC_foreign hC_obs G hne hG_fin hG_open_own hG_foreign hG_obs hCG_fin hCG_transv
    hCG_simple_C hCG_simple_G hΩ_open hG_Ω hU_Ω hK_cl hK_base hK_G_fin hK_disj_CG
    hX_fin hX_disj_G hX_disj_base ?_
  intro C_mid; dsimp only; intro hCmid_real hCmid_disj_h2d i₃ i₄ i₅ U₅ hU₅_o hU₅_W hU₅_int hU₅_disj
  have ha₄ : (Tower.attach (decL.r₄ i₁ i₂d i₃) (decL.h₄ i₁ i₂d i₃)).Admissible := decL.eq₄ i₁ i₂d i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach (decL.r₅ i₁ i₂d i₃ i₄) (decL.h₅ i₁ i₂d i₃ i₄)).Admissible := decL.eq₅ i₁ i₂d i₃ i₄ ▸ ha₄.sub i₄
  have hr6_sub_h2d : (decL.r₆ i₁ i₂d i₃ i₄ i₅).support ⊆ (decL.h₂ i₁ i₂d).support := by
    intro x hx
    rw [decL.eq₃ i₁ i₂d]; refine Tower.child_subset _ i₃ ?_
    rw [decL.eq₄ i₁ i₂d i₃]; refine Tower.child_subset _ i₄ ?_
    rw [decL.eq₅ i₁ i₂d i₃ i₄]; refine Tower.child_subset _ i₅ ?_
    rw [decL.eq₆ i₁ i₂d i₃ i₄ i₅]; exact Tower.stage _ hx
  have hr6_sdiff_sub_h2d_rest : (decL.r₆ i₁ i₂d i₃ i₄ i₅).support \
      (⋃ o : (decL.r₆ i₁ i₂d i₃ i₄ i₅).Outlet, ((decL.r₆ i₁ i₂d i₃ i₄ i₅).outletCircle o).support) ⊆
      (decL.h₂ i₁ i₂d).support \
        ⋃ (i₃' : (decL.r₃ i₁ i₂d).Outlet) (i₄' : (decL.r₄ i₁ i₂d i₃').Outlet)
          (i₅' : (decL.r₅ i₁ i₂d i₃' i₄').Outlet) (o' : (decL.r₆ i₁ i₂d i₃' i₄' i₅').Outlet),
          ((decL.r₆ i₁ i₂d i₃' i₄' i₅').outletCircle o').support := by
    intro x ⟨hx6, hxnB6⟩
    refine ⟨hr6_sub_h2d hx6, fun hB => ?_⟩
    rcases mem_iUnion.mp hB with ⟨i₃', hB⟩
    rcases mem_iUnion.mp hB with ⟨i₄', hB⟩
    rcases mem_iUnion.mp hB with ⟨i₅', hB⟩
    rcases mem_iUnion.mp hB with ⟨o', ho'⟩
    have ha₄' : (Tower.attach (decL.r₄ i₁ i₂d i₃') (decL.h₄ i₁ i₂d i₃')).Admissible := decL.eq₄ i₁ i₂d i₃' ▸ ha₃.sub i₃'
    have ha₅' : (Tower.attach (decL.r₅ i₁ i₂d i₃' i₄') (decL.h₅ i₁ i₂d i₃' i₄')).Admissible := decL.eq₅ i₁ i₂d i₃' i₄' ▸ ha₄'.sub i₄'
    have ho'_int6 : x ∈ (decL.h₅ i₁ i₂d i₃' i₄' i₅').interiorSupport := by
      rw [decL.eq₆ i₁ i₂d i₃' i₄' i₅']
      exact Tower.stageInterior_subset _ (Or.inl ((decL.r₆ i₁ i₂d i₃' i₄' i₅').surface.outgoingBoundary_subset_interior o'.1 ho'))
    by_cases h3 : i₃ = i₃'
    · subst h3
      by_cases h4 : i₄ = i₄'
      · subst h4
        by_cases h5 : i₅ = i₅'
        · subst h5; exact hxnB6 (mem_iUnion.mpr ⟨o', ho'⟩)
        · exact Set.disjoint_left.mp (ha₅.sibling_interior_disjoint (Ne.symm h5)) ho'_int6
            (decL.eq₆ i₁ i₂d i₃ i₄ i₅ ▸ Tower.stage _ hx6)
      · have hsub5' : (decL.h₅ i₁ i₂d i₃ i₄' i₅').interiorSupport ⊆ (decL.h₄ i₁ i₂d i₃ i₄').interiorSupport := by
          rw [decL.eq₅ i₁ i₂d i₃ i₄']; exact uniDual_child_int_sub_parent_int ha₅' i₅'
        have hx4 : x ∈ (decL.h₄ i₁ i₂d i₃ i₄).support := by
          rw [decL.eq₅ i₁ i₂d i₃ i₄]; exact Tower.child_subset _ i₅ (decL.eq₆ i₁ i₂d i₃ i₄ i₅ ▸ Tower.stage _ hx6)
        exact Set.disjoint_left.mp (ha₄.sibling_interior_disjoint (Ne.symm h4)) (hsub5' ho'_int6) hx4
    · have hsub5' : (decL.h₅ i₁ i₂d i₃' i₄' i₅').interiorSupport ⊆ (decL.h₄ i₁ i₂d i₃' i₄').interiorSupport := by
        rw [decL.eq₅ i₁ i₂d i₃' i₄']; exact uniDual_child_int_sub_parent_int ha₅' i₅'
      have hsub4' : (decL.h₄ i₁ i₂d i₃' i₄').interiorSupport ⊆ (decL.h₃ i₁ i₂d i₃').interiorSupport := by
        rw [decL.eq₄ i₁ i₂d i₃']; exact uniDual_child_int_sub_parent_int ha₄' i₄'
      have hx3 : x ∈ (decL.h₃ i₁ i₂d i₃).support := by
        rw [decL.eq₄ i₁ i₂d i₃]
        exact Tower.child_subset _ i₄ (decL.eq₅ i₁ i₂d i₃ i₄ ▸
          Tower.child_subset _ i₅ (decL.eq₆ i₁ i₂d i₃ i₄ i₅ ▸ Tower.stage _ hx6))
      exact Set.disjoint_left.mp (ha₃.sibling_interior_disjoint (Ne.symm h3)) (hsub4' (hsub5' ho'_int6)) hx3
  have hKprot_disj_r6 : Disjoint (T6.Φ '' ((decL.r₆ i₁ i₂d i₃ i₄ i₅).support \
      ⋃ o, ((decL.r₆ i₁ i₂d i₃ i₄ i₅).outletCircle o).support)) K_prot := by
    refine hK_base.symm.mono_left ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx' := hr6_sdiff_sub_h2d_rest hx
    refine ⟨Or.inl ⟨x, Or.inl (hh2d_sub_T hx'.1), rfl⟩, fun ⟨z, hz, hzEq⟩ => ?_⟩
    rcases mem_iUnion₂.mp hz with ⟨u, _, hu⟩
    have hzx := T6.injective (T6.base_sub (Or.inl (T6.tower.outlet_subset u hu))) (hh2d_W hx'.1) hzEq
    exact Set.disjoint_left.mp (uniDual_terminalBoundary_disj_r2_r3_h2d T6 decL i₁ i₂ u).2.2 hu (hzx ▸ hx')
  have hX_disj_h2d : Disjoint X_keep (T6.Φ '' (decL.h₂ i₁ i₂d).support) :=
    hX_disj_base.mono_right fun _ ⟨x, hx, hEq⟩ => Or.inl ⟨x, Or.inl (hh2d_sub_T hx), hEq⟩
  have hK_all_cl : IsClosed ((K_rest ∪ (K_prot ∪ range G.disc.disc.core ∪ X_keep)) ∪ range C_mid.disc.disc.core) :=
    (hKrest_cl.union ((hK_cl.union hG_cl).union hX_fin.isClosed)).union
      (isCompact_range C_mid.disc.disc.core.continuous).isClosed
  have hK_rest6 : Disjoint (T6.Φ '' ((decL.r₆ i₁ i₂d i₃ i₄ i₅).support \
      ⋃ o, ((decL.r₆ i₁ i₂d i₃ i₄ i₅).outletCircle o).support))
      ((K_rest ∪ (K_prot ∪ range G.disc.disc.core ∪ X_keep)) ∪ range C_mid.disc.disc.core) :=
    Disjoint.union_right
      (Disjoint.union_right (hKrest_h2d.symm.mono_left (image_mono (sdiff_subset.trans hr6_sub_h2d)))
        (Disjoint.union_right (Disjoint.union_right hKprot_disj_r6
          (hG_disj_h2d.symm.mono_left (image_mono (sdiff_subset.trans hr6_sub_h2d))))
          (hX_disj_h2d.symm.mono_left (image_mono (sdiff_subset.trans hr6_sub_h2d)))))
      (hCmid_disj_h2d.mono_left (image_mono hr6_sdiff_sub_h2d_rest))
  have hK_real_all : P1BStep3RealNormalNearStage6 T6 decL i₁ i₂d
      ((K_rest ∪ (K_prot ∪ range G.disc.disc.core ∪ X_keep)) ∪ range C_mid.disc.disc.core) :=
    p1bStep3_realNormalNearStage6_union
      (p1bStep3_realNormalNearStage6_union (hReal_disj hKrest_cl hKrest_h2d)
        (p1bStep3_realNormalNearStage6_union
          (p1bStep3_realNormalNearStage6_union hK_real (hReal_disj hG_cl hG_disj_h2d))
          (hReal_disj hX_fin.isClosed hX_disj_h2d)))
      hCmid_real
  obtain ⟨D_aux, hD_dif, hD_germ, hD_U5, hD_r6, hD_K, hD_pw⟩ :=
    hAux C_mid i₃ i₄ i₅ U₅ hU₅_o hU₅_W hU₅_int hU₅_disj
  exact p1bStep3_uniDual_stage6_modeII_embedded_coreAvoid
    (decL.r₆ i₁ i₂d i₃ i₄ i₅) (decL.h₆ i₁ i₂d i₃ i₄ i₅)
    T6.openW T6.smooth T6.regular T6.injective (hr6_sub_h2d.trans hh2d_W) hW_obs
    hU₅_o hU₅_W hU₅_int hU₅_disj hK_all_cl hK_rest6 (hK_real_all i₃ i₄ i₅)
    D_aux hD_dif hD_germ hD_U5 hD_r6 hD_K hD_pw

end Stage3ClearEngines

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.uniDual_closedBaseOffR3_props
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_clearCapOffSideCap_of_stage6Spec
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_clearCapOffSideCap_modeI_untwisted
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_clearCapOffSideCap_modeII
