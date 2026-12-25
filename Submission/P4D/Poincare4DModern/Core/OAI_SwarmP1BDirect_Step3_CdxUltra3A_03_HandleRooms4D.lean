import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_02_HandleCore4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_04A_Prop181Step0_CleanRooms4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03A_Stage3ClearEngine4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private uniDual_03B1_dualCore_pre_sub_h1_int
  uniDual_03B1_dualCore_pre_disj_same_r2 from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03B1_DualCoreRooms4D
open private s2p1_term_sub_h2_int s2p1_term_sub_h1_int from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S2P1_02_TopDownAssembly4D
open private uniDual_terminalBoundary_disj_r2_r3_h2d from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03A_Stage3ClearEngine4D

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}

lemma cdxUltra3A_dual_isMinus {T : Tower} (dec : SixLevelTowerDecomp T)
    {i₁ : dec.r₁.Outlet} (i₂ : (dec.r₂ i₁).Outlet) (hp : dec.isPlus2 i₂ = true) :
    dec.isPlus2 (p1bStep3_dualStage2Outlet dec i₂) = false := by
  dsimp only [SixLevelTowerDecomp.isPlus2, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor] at hp ⊢
  cases h : i₂.1.2 <;> simp [h] at hp ⊢

lemma cdxUltra3A_h2_sub_tower {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    (dec.h₂ i₁ i₂).support ⊆ T.support :=
  ((congrArg Tower.support (dec.eq₂ i₁)).symm ▸ Tower.child_subset (dec.h₂ i₁) i₂).trans
    ((congrArg Tower.support dec.eq₁).symm ▸ Tower.child_subset dec.h₁ i₁)

def cdxUltra3A_plusSubtree (S0 : P1BStep3Stage0Data C1) (h : CdxUltra3AHandleIdx S0) : Set M :=
  (C1.T6 h.1).Φ '' ((S0.dec h.1).h₂ h.2.1 h.2.2.1).support

lemma cdxUltra3A_plusSubtree_chart (h : CdxUltra3AHandleIdx S0) :
    cdxUltra3A_plusSubtree S0 h ⊆ (C1.T6 h.1).Φ '' (C1.T6 h.1).W :=
  image_mono ((cdxUltra3A_h2_sub_tower (S0.dec h.1) h.2.1 h.2.2.1).trans
    (subset_union_left.trans (C1.T6 h.1).base_sub))

lemma cdxUltra3A_plusSubtree_compact (h : CdxUltra3AHandleIdx S0) :
    IsCompact (cdxUltra3A_plusSubtree S0 h) :=
  ((S0.dec h.1).h₂ h.2.1 h.2.2.1).compact_support.image_of_continuousOn
    ((C1.T6 h.1).smooth.continuousOn.mono
      ((cdxUltra3A_h2_sub_tower (S0.dec h.1) h.2.1 h.2.2.1).trans
        (subset_union_left.trans (C1.T6 h.1).base_sub)))

theorem cdxUltra3A_handleCore_other_plus
    (h₁ h₂ : CdxUltra3AHandleIdx S0) (hne : h₁ ≠ h₂) :
    Disjoint (cdxUltra3A_handleCore S0 h₁) (cdxUltra3A_plusSubtree S0 h₂) := by
  by_cases hl : h₁.1 = h₂.1
  · rcases h₁ with ⟨l₁, i₁, i₂⟩; rcases h₂ with ⟨l₂, j₁, j₂⟩
    dsimp only at hl; subst hl
    let dec := S0.dec l₁
    let T6 := C1.T6 l₁
    let j₂d := p1bStep3_dualStage2Outlet dec j₂.1
    have hSub : (dec.h₂ j₁ j₂.1).support ⊆ cdxUltra3A_handleModel dec j₁ j₂d := by
      unfold cdxUltra3A_handleModel
      rw [p1bStep3_uniDual_dualStage2Outlet_invol]
      exact subset_union_right.trans subset_union_left
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    have hxEq : x₁ = x₂ := T6.injective
      ((cdxUltra3A_handleModel_sub_tower (S0 := S0) l₁ i₁ i₂.1).trans
        (subset_union_left.trans T6.base_sub) hx₁)
      ((cdxUltra3A_h2_sub_tower dec j₁ j₂.1).trans
        (subset_union_left.trans T6.base_sub) hx₂) hEq.symm
    subst hxEq
    by_cases hi1 : i₁ = j₁
    · subst hi1
      have hi2_ne : i₂.1 ≠ j₂.1 := fun he => hne (by congr 1; congr 1; exact Subtype.ext he)
      have hfac : i₂.1.1.2 = j₂.1.1.2 := by
        have h1 := i₂.2; have h2 := j₂.2
        dsimp only [SixLevelTowerDecomp.isPlus2] at h1 h2
        cases hf1 : i₂.1.1.2 <;> cases hf2 : j₂.1.1.2 <;> simp [hf1, hf2] at h1 h2 ⊢
      have hp_ne : i₂.1.1.1 ≠ j₂d.1.1 := fun hp => hi2_ne (Subtype.ext (Prod.ext hp hfac))
      exact Set.disjoint_left.mp (uniDual_03B1_dualCore_pre_disj_same_r2 T6 dec i₁ hp_ne) hx₁ (hSub hx₂)
    · have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
      exact Set.disjoint_left.mp (ha₁.2.2.2 hi1)
        (uniDual_03B1_dualCore_pre_sub_h1_int T6 dec i₁ i₂.1 hx₁)
        (uniDual_03B1_dualCore_pre_sub_h1_int T6 dec j₁ j₂d (hSub hx₂))
  · exact (H5.U_pw hl).mono ((cdxUltra3A_handleCore_chart h₁).trans (C1.T6 h₁.1).image_sub)
      ((cdxUltra3A_plusSubtree_chart h₂).trans (C1.T6 h₂.1).image_sub)

private lemma cdxUltra3A_torus_sub_r2 {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    cdxUltra3A_torusModel dec i₁ i₂ ⊆ (dec.r₂ i₁).surface.image := by
  rintro _ ⟨⟨s, w⟩, ⟨⟨t, ht, rfl⟩, hw⟩, rfl⟩
  have hw0 : w = 0 := hw
  subst hw0
  exact ⟨_, (dec.r₂ i₁).surface.sites.torus_mem_surface i₂.1.1.2 t ht, rfl⟩

theorem cdxUltra3A_handleModel_disj_plusTerm
    (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) (i₂ : ((S0.dec k).r₂ i₁).Outlet)
    (hp : (S0.dec k).isPlus2 i₂ = true)
    (t : (C1.T6 k).tower.Terminal) (ht : (S0.dec k).isPlusTerminal t = true) :
    Disjoint (cdxUltra3A_handleModel (S0.dec k) i₁ i₂) ((C1.T6 k).tower.terminalBoundary t).support := by
  let T6 := C1.T6 k
  let dec := S0.dec k
  let s := dec.terminalToSigma t
  let i₂d := p1bStep3_dualStage2Outlet dec i₂
  have hterm := uniDual_terminalBoundary_disj_r2_r3_h2d T6 dec i₁ i₂ t
  refine Disjoint.union_left (Disjoint.union_left hterm.2.1.symm ?_)
    (hterm.1.symm.mono_left (cdxUltra3A_torus_sub_r2 dec i₁ i₂))
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  by_cases h1 : s.1.1 = i₁
  · have h2 : s.1.2.1 ≠ h1.symm ▸ i₂d := by
      intro he
      have hpl : dec.isPlus2 s.1.2.1 = true := ht
      have hm := cdxUltra3A_dual_isMinus dec i₂ hp
      have : dec.isPlus2 (h1.symm ▸ i₂d) = false := by cases h1; exact hm
      rw [he, this] at hpl
      contradiction
    cases h1
    have ha₂ : (Tower.attach (dec.r₂ s.1.1) (dec.h₂ s.1.1)).Admissible := dec.eq₂ s.1.1 ▸ ha₁.sub s.1.1
    exact (ha₂.sibling_interior_disjoint h2).symm.mono_right (s2p1_term_sub_h2_int dec T6.admissible t)
  · exact (ha₁.sibling_interior_disjoint h1).symm.mono
      (dec.eq₂ i₁ ▸ Tower.child_subset (dec.h₂ i₁) i₂d)
      (s2p1_term_sub_h1_int dec T6.admissible t)

abbrev CdxUltra3AStage0PlusTerm (S0 : P1BStep3Stage0Data C1) :=
  Σ k : OG.κ, {t : (C1.T6 k).tower.Terminal // (S0.dec k).isPlusTerminal t = true}

def cdxUltra3A_capCore (S0 : P1BStep3Stage0Data C1) (a : CdxUltra3AStage0PlusTerm S0) : Set M :=
  range (S0.cap7_gp a.1 a.2.1).disc.disc.core

theorem cdxUltra3A_handleCore_cap
    (h : CdxUltra3AHandleIdx S0) (a : CdxUltra3AStage0PlusTerm S0) :
    Disjoint (cdxUltra3A_handleCore S0 h) (cdxUltra3A_capCore S0 a) := by
  by_cases hl : h.1 = a.1
  · rcases h with ⟨k, i₁, i₂⟩; rcases a with ⟨l, t⟩; dsimp only at hl; subst hl
    let T6 := C1.T6 k
    let dec := S0.dec k
    rw [Set.disjoint_right]
    rintro _ ⟨v, rfl⟩ hK
    by_cases hv : ‖(v : Euc2)‖ < 1
    · exact Set.disjoint_left.mp (S0.cap7_open_base k t.1 k)
        ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hv, rfl⟩
        (cdxUltra3A_handleCore_base ⟨k, i₁, i₂⟩ hK)
    · have hv1 : ‖(v : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hv)
      let zc : ℂ := complexToEuc2CLE_A8.symm v.1
      have hzc_att : (zc, (0 : ℂ)) ∈ attachingCircle :=
        attachingCircle_iff.mpr ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact hv1, rfl⟩
      have hcol := (S0.cap7_gp k t.1).collar.self_of_nhdsSet hzc_att
      have h4 : complexTwoToEuc4CLE_A8 (zc, 0) = euc2ProdToEuc4 (v.1, 0) := by
        rw [complexTwoToEuc4CLE_A8_apply, map_zero]
        exact congrArg euc2ProdToEuc4 (Prod.ext (complexToEuc2CLE_A8.apply_symm_apply v.1) rfl)
      change T6.Φ ((T6.tower.terminalBoundary t.1).chart (zc, 0)) =
        (S0.cap7_gp k t.1).disc.disc.extMap (complexTwoToEuc4CLE_A8 (zc, 0)) at hcol
      rw [h4] at hcol
      have hcol' : T6.Φ ((T6.tower.terminalBoundary t.1).chart (zc, 0)) = (S0.cap7_gp k t.1).disc.disc.core v :=
        hcol.trans ((S0.cap7_gp k t.1).disc.disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩))
      let x₀ := (T6.tower.terminalBoundary t.1).chart (zc, 0)
      have hx₀ : x₀ ∈ (T6.tower.terminalBoundary t.1).support := ⟨_, hzc_att, rfl⟩
      rcases hK with ⟨y, hy, hyEq⟩
      have hyW := (cdxUltra3A_handleModel_sub_tower (S0 := S0) k i₁ i₂.1).trans
        (subset_union_left.trans T6.base_sub) hy
      have hxW := (T6.tower.outlet_subset t.1).trans (subset_union_left.trans T6.base_sub) hx₀
      have he := T6.injective hyW hxW (hyEq.trans hcol'.symm)
      exact Set.disjoint_left.mp (cdxUltra3A_handleModel_disj_plusTerm (S0 := S0) k i₁ i₂.1 i₂.2 t.1 t.2)
        (he ▸ hy) hx₀
  · exact (S0.cap7_foreign_base a.1 a.2.1 h.1 (Ne.symm hl)).symm.mono
      (cdxUltra3A_handleCore_base h) (S0.cap7_gp a.1 a.2.1).disc.disc.range_core_subset

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_handleCore_other_plus
#print axioms Poincare4DModern.Core.cdxUltra3A_handleModel_disj_plusTerm
#print axioms Poincare4DModern.Core.cdxUltra3A_handleCore_cap
