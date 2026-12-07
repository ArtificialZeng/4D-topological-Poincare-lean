import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_16_RichInactiveBase4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S2P2_01_SubtowerAndSplice4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03D2_Stage3ClearWithSlots4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C1_UnembedAndPatchNecks4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_32_RichCleanCoreReduction4D
import Batteries.Tactic.OpenPrivate

/-!
# Pillar 1B Direct V2 Step 3A — Rich Piece 2 Preparation (`FillTwist_04B1`)
(`OAI_SwarmP1BDirect_Step3_FillTwist_04B1_P2RichPrep4D`)

Three lean, self-contained geometric preparation lemmas for closing
`P1BStep3P181S3_S1_Piece2Rich` via `CdxS2P2_13..23` and `CdxUltra3A_23/27/28/29`:

1. **`fillTwist_04b1_annCore_clear`**: the compact outer core annulus
   `Ann_core a := (P1.cap7_pos a.1 a.2).disc.disc.core '' {u | r_cut ≤ ‖u‖}` is disjoint from EVERY
   `p1bStep2_towerActiveAboveRoot ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1)` AND EVERY
   `((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image`.
2. **`fillTwist_04b1_thin_pre_cap_off_base`**: normal-thins an embedded cap `C_pre` matching
   `P1.cap7_pos a.1 a.2` on `{rs ≤ ‖p.1‖}` so that:
   - its half-open outer annulus `{rs ≤ ‖p.1‖ < 1}` is completely disjoint from `⋃ l, (P1.T6₁ l).baseCarrier`,
   - its closed outer annulus `{rs ≤ ‖p.1‖}` is completely disjoint from `⋃ h, range (P1.F_patch h).core`.
3. **`fillTwist_04b1_guard_ball_avoid_compact`**: for any `(+)`-handle `h` and any compact set `K_caps`
   disjoint from `range (P1.D_pos3 h).disc.core`, chooses a guard ball `closedBall z₀ r_g` around
   `z₀ := P1.z_patch h ⟨P1.u₀ h, ...⟩` and a safe point `x_safe ∈ OpenD2` for `cdxUltra3A_slide_preserving_annuli`.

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

open private p181_03a2_rem2_sub_rem34 p181_03a2_rem34_sub_chart p181_03a2_isOpen_rem2 from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03D2_Stage3ClearWithSlots4D
open private fplus06c1_subCap_zero_framing from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C1_UnembedAndPatchNecks4D

section P2RichPrep

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}
  {P0 : P1BStep3Prop181Step0Data C1 S0}

/-! ## Section 1 — Outer Core Annuli Clearance -/

set_option maxHeartbeats 800000 in
/-- The compact outer core annulus `Ann_core` of any `P1.cap7_pos a.1 a.2` (on `{r_cut ≤ ‖u‖}`)
is completely disjoint from EVERY `p1bStep2_towerActiveAboveRoot ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1)`
AND EVERY `((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image`! -/
theorem fillTwist_04b1_annCore_clear
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (a : CdxUltra3APlusTerm P1) {r_cut : ℝ}
    (h : P181S3PlusHdl P1.T6₁ P1.dec₁) :
    let Ann_core : Set M := (P1.cap7_pos a.1 a.2).disc.disc.core '' {u : ClosedD2 | r_cut ≤ ‖(u : Euc2)‖}
    Disjoint Ann_core ((P1.T6₁ h.1).Φ '' p1bStep2_towerActiveAboveRoot ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1)) ∧
    Disjoint Ann_core ((P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image) := by
  classical
  intro Ann_core
  let T6 := P1.T6₁ h.1
  let dec := P1.dec₁ h.1
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ (j₁ : dec.r₁.Outlet) : (Tower.attach (dec.r₂ j₁) (dec.h₂ j₁)).Admissible := dec.eq₂ j₁ ▸ ha₁.sub j₁
  have ha₃ (j₁ : dec.r₁.Outlet) (j₂ : (dec.r₂ j₁).Outlet) :
      (Tower.attach (dec.r₃ j₁ j₂) (dec.h₃ j₁ j₂)).Admissible := dec.eq₃ j₁ j₂ ▸ (ha₂ j₁).sub j₂
  have hh2_sub_T (j₁ : dec.r₁.Outlet) (j₂ : (dec.r₂ j₁).Outlet) : (dec.h₂ j₁ j₂).support ⊆ T6.tower.support :=
    (congrArg Tower.support (dec.eq₂ j₁) ▸ Tower.child_subset _ j₂).trans
      (congrArg Tower.support dec.eq₁ ▸ Tower.child_subset _ j₁)
  have hact_sub_h2 : p1bStep2_towerActiveAboveRoot (dec.h₂ h.2.1 h.2.2.1) ⊆ (dec.h₂ h.2.1 h.2.2.1).support :=
    (p1bStep2_towerActiveAboveRoot_sub_aboveRoot ((ha₂ h.2.1).sub h.2.2.1)).trans (by
      rw [dec.eq₃ h.2.1 h.2.2.1, p1bStep2_towerAboveRoot_support_eq]; exact subset_union_right)
  have hr3_sub_h2 : (dec.r₃ h.2.1 h.2.2.1).surface.image ⊆ (dec.h₂ h.2.1 h.2.2.1).support :=
    congrArg Tower.support (dec.eq₃ h.2.1 h.2.2.1) ▸ (dec.r₃ h.2.1 h.2.2.1).body.trans (Tower.stage _)
  have hBdy_case : ∀ (u : ClosedD2), ‖(u : Euc2)‖ = 1 → ∀ z ∈ (dec.h₂ h.2.1 h.2.2.1).support,
      (P1.cap7_pos a.1 a.2).disc.disc.core u = T6.Φ z →
      z ∉ p1bStep2_towerActiveAboveRoot (dec.h₂ h.2.1 h.2.2.1) ∧
      z ∉ (dec.r₃ h.2.1 h.2.2.1).surface.image := by
    intro u hu1 z hz hEq
    have hy_term : (P1.cap7_pos a.1 a.2).disc.disc.core u ∈
        (P1.T6₁ a.1).Φ '' ((P1.T6₁ a.1).tower.terminalBoundary a.2.1).support := by
      rw [← p1bStep3_outletDisk_core_bdy_eq (P1.cap7_pos a.1 a.2)]
      exact ⟨u, hu1, rfl⟩
    by_cases hka : a.1 = h.1
    · rcases a with ⟨ka, ta⟩
      dsimp only at hka hy_term hEq
      subst hka
      obtain ⟨w, hwTerm, hwEq⟩ := hy_term
      have hwz : w = z := T6.injective
        (T6.base_sub (Or.inl (T6.tower.outlet_subset ta.1 hwTerm)))
        (T6.base_sub (Or.inl (hh2_sub_T h.2.1 h.2.2.1 hz))) (hwEq.trans hEq)
      subst hwz
      let σ := dec.terminalToSigma ta.1
      have hta_eq : ta.1 = dec.terminalToSigma.symm σ := (dec.terminalToSigma.symm_apply_apply ta.1).symm
      rcases hσ_eq : σ with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩
      have ha₄ : (Tower.attach (dec.r₄ a₁ a₂ a₃) (dec.h₄ a₁ a₂ a₃)).Admissible := dec.eq₄ a₁ a₂ a₃ ▸ (ha₃ a₁ a₂).sub a₃
      have ha₅ : (Tower.attach (dec.r₅ a₁ a₂ a₃ a₄) (dec.h₅ a₁ a₂ a₃ a₄)).Admissible := dec.eq₅ a₁ a₂ a₃ a₄ ▸ ha₄.sub a₄
      have ha₆ : (Tower.attach (dec.r₆ a₁ a₂ a₃ a₄ a₅) (dec.h₆ a₁ a₂ a₃ a₄ a₅)).Admissible := dec.eq₆ a₁ a₂ a₃ a₄ a₅ ▸ ha₅.sub a₅
      have hw_h3_int : w ∈ (dec.h₃ a₁ a₂ a₃).interiorSupport := by
        have hw' : w ∈ ((dec.r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).support := by
          rw [hta_eq, hσ_eq, dec.terminalBoundary_symm] at hwTerm
          exact (ha₆.entry ao).framedCircle_image_eq ▸ hwTerm
        have h6 : ((dec.r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).support ⊆ (dec.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport :=
          ((dec.r₆ a₁ a₂ a₃ a₄ a₅).surface.outgoingBoundary_subset_interior ao.1).trans
            (subset_union_left.trans (congrArg Tower.interiorSupport (dec.eq₆ a₁ a₂ a₃ a₄ a₅) ▸ Tower.stageInterior_subset _))
        have h5 : (dec.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport ⊆ (dec.h₄ a₁ a₂ a₃ a₄).interiorSupport :=
          congrArg Tower.interiorSupport (dec.eq₅ a₁ a₂ a₃ a₄) ▸ ((dec.h₅ a₁ a₂ a₃ a₄ a₅).nostrict.trans (ha₅.inside a₅))
        have h4 : (dec.h₄ a₁ a₂ a₃ a₄).interiorSupport ⊆ (dec.h₃ a₁ a₂ a₃).interiorSupport :=
          congrArg Tower.interiorSupport (dec.eq₄ a₁ a₂ a₃) ▸ ((dec.h₄ a₁ a₂ a₃ a₄).nostrict.trans (ha₄.inside a₄))
        exact h4 (h5 (h6 hw'))
      have hw_h2_int : w ∈ (dec.h₂ a₁ a₂).interiorSupport :=
        (congrArg Tower.interiorSupport (dec.eq₃ a₁ a₂) ▸ ((dec.h₃ a₁ a₂ a₃).nostrict.trans ((ha₃ a₁ a₂).inside a₃))) hw_h3_int
      have hw_h1_int : w ∈ (dec.h₁ a₁).interiorSupport :=
        (congrArg Tower.interiorSupport (dec.eq₂ a₁) ▸ ((dec.h₂ a₁ a₂).nostrict.trans ((ha₂ a₁).inside a₂))) hw_h2_int
      by_cases h1 : a₁ = h.2.1
      · subst a₁
        by_cases h2 : a₂ = h.2.2.1
        · subst a₂
          refine ⟨?_, fun hw_r3 =>
            disjoint_left.mp ((ha₃ h.2.1 h.2.2.1).interior_disjoint a₃) hw_h3_int ((dec.r₃ h.2.1 h.2.2.1).body hw_r3)⟩
          let t_sub6 : (dec.h₅ h.2.1 h.2.2.1 a₃ a₄ a₅).Terminal :=
            Equiv.cast (congrArg Tower.Terminal (dec.eq₆ h.2.1 h.2.2.1 a₃ a₄ a₅)).symm
              ⟨ao, Equiv.cast (congrArg Tower.Terminal (dec.leaf₆ h.2.1 h.2.2.1 a₃ a₄ a₅ ao)).symm PUnit.unit⟩
          let t_sub5 : (dec.h₄ h.2.1 h.2.2.1 a₃ a₄).Terminal :=
            Equiv.cast (congrArg Tower.Terminal (dec.eq₅ h.2.1 h.2.2.1 a₃ a₄)).symm ⟨a₅, t_sub6⟩
          let t_sub4 : (dec.h₃ h.2.1 h.2.2.1 a₃).Terminal :=
            Equiv.cast (congrArg Tower.Terminal (dec.eq₄ h.2.1 h.2.2.1 a₃)).symm ⟨a₄, t_sub5⟩
          let t_sub : (dec.h₂ h.2.1 h.2.2.1).Terminal :=
            Equiv.cast (congrArg Tower.Terminal (dec.eq₃ h.2.1 h.2.2.1)).symm ⟨a₃, t_sub4⟩
          have hcast_b : ∀ {T₁ T₂ : Tower} (e : T₁ = T₂) (t' : T₂.Terminal),
              T₁.terminalBoundary (Equiv.cast (congrArg Tower.Terminal e).symm t') = T₂.terminalBoundary t' := by
            rintro _ _ rfl _; rfl
          have ht_bdy : (dec.h₂ h.2.1 h.2.2.1).terminalBoundary t_sub =
              (dec.h₆ h.2.1 h.2.2.1 a₃ a₄ a₅ ao).attachingBoundary := by
            refine (hcast_b (dec.eq₃ h.2.1 h.2.2.1) ⟨a₃, t_sub4⟩).trans ?_
            refine (hcast_b (dec.eq₄ h.2.1 h.2.2.1 a₃) ⟨a₄, t_sub5⟩).trans ?_
            refine (hcast_b (dec.eq₅ h.2.1 h.2.2.1 a₃ a₄) ⟨a₅, t_sub6⟩).trans ?_
            refine (hcast_b (dec.eq₆ h.2.1 h.2.2.1 a₃ a₄ a₅)
              ⟨ao, Equiv.cast (congrArg Tower.Terminal (dec.leaf₆ h.2.1 h.2.2.1 a₃ a₄ a₅ ao)).symm PUnit.unit⟩).trans ?_
            exact hcast_b (dec.leaf₆ h.2.1 h.2.2.1 a₃ a₄ a₅ ao) PUnit.unit
          have ht_rhs : T6.tower.terminalBoundary ta.1 =
              (dec.h₆ h.2.1 h.2.2.1 a₃ a₄ a₅ ao).attachingBoundary := by
            have h1 : T6.tower.terminalBoundary ta.1 =
                T6.tower.terminalBoundary (dec.terminalToSigma.symm ⟨⟨h.2.1, h.2.2.1, a₃, a₄, a₅⟩, ao⟩) :=
              congrArg T6.tower.terminalBoundary (hta_eq.trans (congrArg dec.terminalToSigma.symm hσ_eq))
            exact h1.trans (dec.terminalBoundary_symm ⟨h.2.1, h.2.2.1, a₃, a₄, a₅⟩ ao)
          have ht_supp : ((dec.h₂ h.2.1 h.2.2.1).terminalBoundary t_sub).support =
              (T6.tower.terminalBoundary ta.1).support :=
            congrArg FramedCircle.support (ht_bdy.trans ht_rhs.symm)
          exact disjoint_left.mp (p1bStep2_terminalBoundary_disj_activeAboveRoot ((ha₂ h.2.1).sub h.2.2.1) t_sub)
            (ht_supp.symm ▸ hwTerm)
        · exact (disjoint_left.mp ((ha₂ h.2.1).sibling_interior_disjoint h2) hw_h2_int hz).elim
      · exact (disjoint_left.mp (ha₁.sibling_interior_disjoint h1) hw_h1_int
          (congrArg Tower.support (dec.eq₂ h.2.1) ▸ Tower.child_subset _ h.2.2.1 <| hz)).elim
    · exfalso
      rcases hy_term with ⟨w, hwTerm, hwEq⟩
      have hwb : (P1.T6₁ a.1).Φ w ∈ (P1.T6₁ a.1).baseCarrier :=
        Or.inl ⟨w, Or.inl ((P1.T6₁ a.1).tower.outlet_subset a.2.1 hwTerm), rfl⟩
      have hzb : T6.Φ z ∈ T6.baseCarrier := Or.inl ⟨z, Or.inl (hh2_sub_T h.2.1 h.2.2.1 hz), rfl⟩
      exact disjoint_left.mp (p1bStep3_t6_baseCarrier_pairwise_disjoint P1.T6₁ hka) hwb (hwEq.trans hEq ▸ hzb)
  refine ⟨disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
  · rintro _ ⟨u, _, rfl⟩ ⟨z, hz, hEq⟩
    by_cases hu : ‖(u : Euc2)‖ < 1
    · exact cdxS2P2_rich_original_open_core_clear P1 a.1 a.2 u (mem_ball_zero_iff.mpr hu) h.1
        (hEq ▸ Or.inl ⟨z, Or.inl (hh2_sub_T h.2.1 h.2.2.1 (hact_sub_h2 hz)), rfl⟩)
    · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      exact (hBdy_case u hu1 z (hact_sub_h2 hz) hEq.symm).1 hz
  · rintro _ ⟨u, _, rfl⟩ ⟨z, hz, hEq⟩
    by_cases hu : ‖(u : Euc2)‖ < 1
    · exact cdxS2P2_rich_original_open_core_clear P1 a.1 a.2 u (mem_ball_zero_iff.mpr hu) h.1
        (hEq ▸ Or.inl ⟨z, Or.inl (hh2_sub_T h.2.1 h.2.2.1 (hr3_sub_h2 hz)), rfl⟩)
    · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      exact (hBdy_case u hu1 z (hr3_sub_h2 hz) hEq.symm).2 hz

/-! ## Section 2 — Pre-Cap Normal Thinning Off Base & Patch Cores -/

set_option maxHeartbeats 1800000 in
/-- Uniform open inner-collar base avoidance near any Stage-6 terminal outlet of `P1.T6₁ k`. -/
private lemma fillTwist_04b1_terminalBoundary_openBox_disj_base
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (k : OG.κ) (t : (P1.T6₁ k).tower.Terminal) :
    ∃ (q s : ℝ), 0 < q ∧ q < 1 / 2 ∧ 0 < s ∧
      ∀ (z w : ℂ), 1 - q < ‖z‖ → ‖z‖ < 1 → ‖w‖ < s →
        (P1.T6₁ k).Φ (((P1.T6₁ k).tower.terminalBoundary t).chart (z, w)) ∉ (P1.T6₁ k).baseCarrier := by
  let T := P1.T6₁ k
  let dec := P1.dec₁ k
  rcases hσ : dec.terminalToSigma t with ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o_s⟩
  let st := dec.r₆ i₁ i₂ i₃ i₄ i₅
  let C := st.surface.sites
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible := dec.eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
  have ha₆ : (Tower.attach st (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible := dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
  have hFree_second : ∀ {f : TorusFactor}, IsFreeFactor .partiallyCapped f → f = .second := by
    rintro (_ | _) h
    · cases h with | inl h1 => cases h1 | inr h2 => exact h2
    · rfl
  let p₆ : {p // p ∈ C.sites} := o_s.1.1
  have ho_eq : o_s.1 = (p₆, .second) := Prod.ext rfl (hFree_second o_s.2)
  have hrot_s : st.surface.outletRotation o_s.1 = 1 := st.freeFactorUntwisted o_s.1 o_s.2
  have htb_germ : SameBoundaryGerm (T.tower.terminalBoundary t).chart (st.surface.outgoingBoundary o_s.1).chart := by
    have ht_eq : t = dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o_s⟩ := by
      rw [← hσ]; exact (dec.terminalToSigma.symm_apply_apply t).symm
    rw [ht_eq, dec.terminalBoundary_symm ⟨i₁, i₂, i₃, i₄, i₅⟩ o_s]
    exact ha₆.entry o_s
  let oc := C.outletChart p₆.1 .second 1
  have hChart_eq : (st.surface.outgoingBoundary o_s.1).chart = st.surface.chart ∘ oc := by
    rw [ho_eq, FramedSurface.outgoingBoundary_eq,
      show st.surface.outletRotation (p₆, .second) = 1 from ho_eq ▸ hrot_s]
  have hGerm : (T.Φ ∘ (T.tower.terminalBoundary t).chart) =ᶠ[𝓝ˢ attachingCircle]
      (T.Φ ∘ st.surface.chart ∘ oc) := by
    rw [← hChart_eq]
    exact htb_germ.mono fun z hz => congrArg T.Φ hz
  have hSt_sub_h1 : st.support ⊆ (dec.h₁ i₁).support :=
    ((((s2p2_r6_sub_h5 dec i₁ i₂ i₃ i₄ i₅).trans (s2p2_h5_sub_h4 dec i₁ i₂ i₃ i₄ i₅)).trans
      (s2p2_h4_sub_h3 dec i₁ i₂ i₃ i₄)).trans (s2p2_h3_sub_h2 dec i₁ i₂ i₃)).trans
      (s2p2_h2_sub_h1 dec i₁ i₂)
  have hSt_sub_T : st.support ⊆ T.tower.support :=
    hSt_sub_h1.trans (congrArg Tower.support dec.eq₁ ▸ Tower.child_subset _ i₁)
  have hSt_int_sub_supp : st.interiorSupport ⊆ st.support := st.nostrict
  let K_restT : Set complexTwoSpace := T.tower.support \ st.interiorSupport
  have hKrestT_cpt : IsCompact K_restT := s2p2_K_rest_T_isCompact dec T.admissible ⟨i₁, i₂, i₃, i₄, i₅⟩
  let K_other_caps : Set complexTwoSpace := ⋃ q ∈ (C.sites \ {p₆.1}), (st.cap q).image
  have hKoc_cpt : IsCompact K_other_caps :=
    (C.finite.subset sdiff_subset).isCompact_biUnion fun q _ => (st.cap q).isCompact_image
  let K_far : Set complexTwoSpace := T.L ∪ K_restT ∪ K_other_caps
  have hKfar_cpt : IsCompact K_far := (T.compactL.union hKrestT_cpt).union hKoc_cpt
  have hSec_sub_int : (st.surface.outgoingBoundary (p₆, .second)).support ⊆ st.interiorSupport :=
    st.direct (p₆, .second)
  have hCL_disj_h1 := cdxS2P2_rich_collar_clear P1 hCol k i₁
  have hSec_disj_L : Disjoint (st.surface.outgoingBoundary (p₆, .second)).support T.L := by
    rw [Set.disjoint_left]; intro x hx hxL
    have hx_h1 : x ∈ (dec.h₁ i₁).support := hSt_sub_h1 (hSt_int_sub_supp (hSec_sub_int hx))
    exact Set.disjoint_left.mp hCL_disj_h1 (Or.inr (mem_image_of_mem _ hxL)) (mem_image_of_mem _ hx_h1)
  have hSec_disj_Kfar : Disjoint (st.surface.outgoingBoundary (p₆, .second)).support K_far := by
    refine Disjoint.union_right (Disjoint.union_right hSec_disj_L ?_) ?_
    · exact Set.disjoint_left.mpr fun _ hx hR => hR.2 (hSec_sub_int hx)
    · rw [Set.disjoint_left]; intro x hx hcap
      obtain ⟨q, ⟨hqC, hqne⟩, hxcap⟩ := mem_iUnion₂.mp hcap
      have hxs : x ∈ st.surface.image := (st.surface.outgoingBoundary_subset_interior (p₆, .second) hx).1
      have hxb : x ∈ (st.cap q).attachingBoundary.support := by
        rw [← st.contact rfl hqC]; exact ⟨hxs, hxcap⟩
      rw [(st.boundaryMatches rfl ⟨q, hqC⟩).framedCircle_image_eq,
        FramedCircle.image_eq_range_circle, st.surface.circle_outgoingBoundary] at hxb
      rw [FramedCircle.image_eq_range_circle, st.surface.circle_outgoingBoundary] at hx
      obtain ⟨u, rfl⟩ := hx; obtain ⟨v, hv⟩ := hxb
      have hg_eq : C.generatingCircle q .first v = C.generatingCircle p₆.1 .second u :=
        st.surface.embeddingOn_parametrization.injOn
          (C.axisCircles_subset_interior (C.generatingCircle_axisCircles hqC .first v)).1
          (C.axisCircles_subset_interior (C.generatingCircle_axisCircles p₆.2 .second u)).1 hv
      exact hqne (C.torusInclusion_eq hqC p₆.2
        (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .first v)))
        (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second u))) hg_eq).1
  have hSec_disj_collar : Disjoint (T.Φ '' (st.surface.outgoingBoundary (p₆, .second)).support)
      (range T.collar.collarMap) :=
    hCL_disj_h1.symm.mono (image_mono ((hSec_sub_int.trans hSt_int_sub_supp).trans hSt_sub_h1)) subset_union_left
  obtain ⟨O, hOo, hZero_O, hO_diffeo⟩ := st.surface.diffeoOn.extends_to_open C.isCompact_zeroSection
  have hSurf_W : st.surface.image ⊆ T.W := (st.body.trans hSt_sub_T).trans (subset_union_left.trans T.base_sub)
  let O_W : Set (C.ambientSurface × ℂ) := O ∩ st.surface.chart ⁻¹' T.W
  have hOW_o : IsOpen O_W := hO_diffeo.cont.isOpen_inter_preimage hOo T.openW
  let cap := st.cap p₆.1
  have hCap_no := surface_of_no_sites (st.capsHaveNoSites rfl p₆.1 p₆.2)
  have hCap_img_eq : cap.image = cap.attachingBoundary.chart '' zeroSlice closedUnitDisk := by
    rw [FramedSurface.image_eq, HandleSites.zeroSection, hCap_no.2.2]
    ext y; constructor
    · rintro ⟨⟨_, w⟩, ⟨⟨z, hz, rfl⟩, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
      exact ⟨(z, 0), ⟨hz, rfl⟩, rfl⟩
    · rintro ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
      exact ⟨(cap.sites.planeInclusion z, 0), ⟨⟨z, hz, rfl⟩, rfl⟩, rfl⟩
  have hCap_germ : cap.attachingBoundary.chart =ᶠ[𝓝ˢ attachingCircle]
      (st.surface.chart ∘ C.outletChart p₆.1 .first (st.surface.outletRotation (p₆, .first))) :=
    st.boundaryMatches rfl p₆
  have hCap_near : (fun z : complexTwoSpace =>
      cap.attachingBoundary.chart z =
        st.surface.chart (C.outletChart p₆.1 .first (st.surface.outletRotation (p₆, .first)) z) ∧
      C.outletChart p₆.1 .first (st.surface.outletRotation (p₆, .first)) z ∈ O_W) =ᶠ[𝓝ˢ attachingCircle]
      (fun _ => True) := by
    obtain ⟨H_f, hHf_o, hAtt_Hf, hHf_d⟩ :=
      (C.outletChart_diffeoOn .first p₆.2 (st.surface.smoothTwists p₆.1 p₆.2 .first)).extends_to_open isCompact_attachingCircle
    have hInO : attachingCircle ⊆ H_f ∩ C.outletChart p₆.1 .first (st.surface.outletRotation (p₆, .first)) ⁻¹' O_W :=
      fun z hz => ⟨hAtt_Hf hz, hZero_O (C.outletChart_maps .first p₆.2 hz),
        hSurf_W (st.surface.image_eq ▸ mem_image_of_mem _ (C.outletChart_maps .first p₆.2 hz))⟩
    have hOpen_f : IsOpen (H_f ∩ C.outletChart p₆.1 .first (st.surface.outletRotation (p₆, .first)) ⁻¹' O_W) :=
      hHf_d.cont.isOpen_inter_preimage hHf_o hOW_o
    filter_upwards [hCap_germ, hOpen_f.mem_nhdsSet.mpr hInO] with z hz1 hz2
    exact propext ⟨fun _ => trivial, fun _ => ⟨hz1, hz2.2⟩⟩
  obtain ⟨q_cap, s_cap, hqcap_pos, _, hscap_pos, _, hCap_box⟩ :=
    exists_annular_box_of_eventuallyEq_attachingCircle_ST hCap_near
  let K_cap_in : Set complexTwoSpace :=
    cap.attachingBoundary.chart '' zeroSlice (Metric.closedBall (0 : ℂ) (1 - q_cap / 2))
  have hKcap_in_cpt : IsCompact K_cap_in := by
    have hcd : ContinuousOn cap.attachingBoundary.chart (zeroSlice closedUnitDisk) := by
      have h1 : cap.attachingBoundary.chart = cap.chart ∘ cap.sites.thickenedBase := rfl
      rw [h1]
      exact cap.diffeoOn.cont.comp (cap.sites.thickenedBase_diffeoOn.cont.mono
        (by rw [hCap_no.2.1])) (by rw [← hCap_no.2.1]; exact cap.sites.thickenedBase_maps)
    refine ((isCompact_closedBall (0 : ℂ) (1 - q_cap / 2)).prod isCompact_singleton).image_of_continuousOn
      (hcd.mono fun z hz => ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans (by linarith)), hz.2⟩)
  have hKcap_in_disj : Disjoint K_cap_in st.surface.image := by
    rw [Set.disjoint_left]; rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩ hx_surf
    have hw0 : w = 0 := hw; subst hw0
    have hz_lt1 : ‖z‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith)
    have hmem_cap : cap.attachingBoundary.chart (z, 0) ∈ cap.image :=
      hCap_img_eq ▸ ⟨(z, 0), ⟨mem_closedBall_zero_iff.mpr hz_lt1.le, rfl⟩, rfl⟩
    have hmem_bdy : cap.attachingBoundary.chart (z, 0) ∈ cap.attachingBoundary.support := by
      rw [← st.contact rfl p₆.2]; exact ⟨hx_surf, hmem_cap⟩
    obtain ⟨⟨z', w'⟩, hz', hEq⟩ := hmem_bdy
    rcases attachingCircle_iff.mp hz' with ⟨hz'1, rfl⟩
    have hinj := cap.embeddingOn_parametrization.injOn
      (hCap_no.2.2 ▸ ⟨z, mem_closedBall_zero_iff.mpr hz_lt1.le, rfl⟩)
      (hCap_no.2.2 ▸ ⟨z', mem_closedBall_zero_iff.mpr hz'1.le, rfl⟩) hEq.symm
    have hzz' : z = z' := cap.sites.diffeoOn_planeInclusion.injOn
      (hCap_no.1 ▸ trivial) (hCap_no.1 ▸ trivial) hinj
    linarith [hzz' ▸ hz'1]
  have hCol_cpt : IsCompact (range T.collar.collarMap) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hAnn : IsCompact (outerCollarAnnulus : Set StandardHandle) :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnn
    exact isCompact_range T.collar.isEmbedding.continuous
  obtain ⟨U_germ, hUg_o, hAtt_Ug, hUg_eq⟩ := mem_nhdsSet_iff_exists.mp hGerm
  obtain ⟨H_oc, hHoc_o, hAtt_Hoc, hHoc_d⟩ :=
    (C.outletChart_diffeoOn .second p₆.2 (fun _ => SmoothAt.const _ _)).extends_to_open isCompact_attachingCircle
  let W_bad : Set complexTwoSpace := K_far ∪ K_cap_in
  have hWbad_cpt : IsCompact W_bad := hKfar_cpt.union hKcap_in_cpt
  have hPointwise : (fun q : complexTwoSpace =>
      ‖q.1‖ < 1 → T.Φ ((T.tower.terminalBoundary t).chart q) ∉ T.baseCarrier) =ᶠ[𝓝ˢ attachingCircle]
      (fun _ => True) := by
    rw [Filter.EventuallyEq, eventually_nhdsSet_iff_forall]
    rintro _ ⟨u, rfl⟩
    have hoc_at : oc (circleInPlane u) = (C.generatingCircle p₆.1 .second u, 0) :=
      C.outletChart_on_circle .second p₆.1 1 u
    have hsurf_at : st.surface.chart (oc (circleInPlane u)) =
        st.surface.parametrization (C.generatingCircle p₆.1 .second u) := by
      rw [hoc_at]; rfl
    have hmem_sec : st.surface.parametrization (C.generatingCircle p₆.1 .second u) ∈
        (st.surface.outgoingBoundary (p₆, .second)).support := by
      rw [FramedCircle.image_eq_range_circle, st.surface.circle_outgoingBoundary]; exact ⟨u, rfl⟩
    have hnot_bad : st.surface.chart (oc (circleInPlane u)) ∉ W_bad := by
      rw [hsurf_at]; rintro (hf | hc)
      · exact disjoint_left.mp hSec_disj_Kfar hmem_sec hf
      · exact disjoint_left.mp hKcap_in_disj hc (st.surface.outgoingBoundary_subset_interior _ hmem_sec).1
    have hnot_col : T.Φ (st.surface.chart (oc (circleInPlane u))) ∉ range T.collar.collarMap := by
      rw [hsurf_at]; exact disjoint_left.mp hSec_disj_collar (mem_image_of_mem _ hmem_sec)
    have hIn_OW : oc (circleInPlane u) ∈ O_W := by
      rw [hoc_at]
      have hz : (C.generatingCircle p₆.1 .second u, (0 : ℂ)) ∈ C.zeroSection :=
        ⟨(C.axisCircles_subset_interior (C.generatingCircle_axisCircles p₆.2 .second u)).1, rfl⟩
      exact ⟨hZero_O hz, hSurf_W (st.surface.image_eq ▸ mem_image_of_mem _ hz)⟩
    let U₁ := H_oc ∩ oc ⁻¹' O_W
    have hU₁_o : IsOpen U₁ := hHoc_d.cont.isOpen_inter_preimage hHoc_o hOW_o
    have hu_U₁ : circleInPlane u ∈ U₁ := ⟨hAtt_Hoc (circleInPlane_attachingCircle u), hIn_OW⟩
    have hCont_j : ContinuousOn (st.surface.chart ∘ oc) U₁ :=
      (hO_diffeo.cont.mono inter_subset_left).comp (hHoc_d.cont.mono inter_subset_left) (fun _ hz => hz.2)
    have hCont_Φ : ContinuousOn (T.Φ ∘ st.surface.chart ∘ oc) U₁ :=
      T.smooth.continuousOn.comp hCont_j (fun _ hz => hz.2.2)
    have hNh_U₁ : U₁ ∈ 𝓝 (circleInPlane u) := hU₁_o.mem_nhds hu_U₁
    have hNh_bad : U₁ ∩ (st.surface.chart ∘ oc) ⁻¹' W_badᶜ ∈ 𝓝 (circleInPlane u) :=
      (hCont_j.isOpen_inter_preimage hU₁_o hWbad_cpt.isClosed.isOpen_compl).mem_nhds ⟨hu_U₁, hnot_bad⟩
    have hNh_col : U₁ ∩ (T.Φ ∘ st.surface.chart ∘ oc) ⁻¹' (range T.collar.collarMap)ᶜ ∈ 𝓝 (circleInPlane u) :=
      (hCont_Φ.isOpen_inter_preimage hU₁_o hCol_cpt.isClosed.isOpen_compl).mem_nhds ⟨hu_U₁, hnot_col⟩
    have hNh_ug : U_germ ∈ 𝓝 (circleInPlane u) := hUg_o.mem_nhds (hAtt_Ug (circleInPlane_attachingCircle u))
    filter_upwards [hNh_U₁, hNh_bad, hNh_col, hNh_ug] with q hqU1 hqBad hqCol hqUg
    refine propext ⟨fun _ => trivial, fun _ hq_lt1 hmem => ?_⟩
    have hUg_at : T.Φ ((T.tower.terminalBoundary t).chart q) = T.Φ (st.surface.chart (oc q)) := hUg_eq hqUg
    rw [hUg_at] at hmem
    rcases hmem with ⟨y, hy_base, hy_eq⟩ | hcol
    · have hy_eq' : y = st.surface.chart (oc q) :=
        T.injective (T.base_sub hy_base) hqU1.2.2 hy_eq
      subst hy_eq'
      have hnot_Kfar : st.surface.chart (oc q) ∉ K_far := fun h => hqBad.2 (Or.inl h)
      have hnot_Kcapin : st.surface.chart (oc q) ∉ K_cap_in := fun h => hqBad.2 (Or.inr h)
      have hin_st_or_cap : st.surface.chart (oc q) ∈ st.surface.image ∨ st.surface.chart (oc q) ∈ cap.image := by
        rcases hy_base with hTsupp | hL
        · by_cases hint : st.surface.chart (oc q) ∈ st.interiorSupport
          · have hst : st.surface.chart (oc q) ∈ st.support := hSt_int_sub_supp hint
            rw [st.support_eq_caps_union rfl] at hst
            rcases hst with hsf | hc
            · exact Or.inl hsf
            · obtain ⟨q', hq'C, hq'm⟩ := mem_iUnion₂.mp hc
              by_cases hqq : q' = p₆.1
              · subst hqq; exact Or.inr hq'm
              · exact (hnot_Kfar (Or.inr (mem_iUnion₂.mpr ⟨q', ⟨hq'C, hqq⟩, hq'm⟩))).elim
          · exact (hnot_Kfar (Or.inl (Or.inr ⟨hTsupp, hint⟩))).elim
        · exact (hnot_Kfar (Or.inl (Or.inl hL))).elim
      have hNorm_nonneg : ∃ R : ℝ, 0 ≤ R ∧ (oc q).2 = (R : ℂ) := by
        rcases hin_st_or_cap with hsf | hcap
        · rw [st.surface.image_eq] at hsf
          obtain ⟨p₀, hp₀, hp₀_eq⟩ := hsf
          have hEq_p := hO_diffeo.injOn (hZero_O hp₀) hqU1.2.1 hp₀_eq
          exact ⟨0, le_rfl, (congrArg Prod.snd hEq_p).symm.trans hp₀.2⟩
        · rw [hCap_img_eq] at hcap
          obtain ⟨⟨z_c, w_c⟩, ⟨hz_c, hw_c⟩, hzc_eq⟩ := hcap
          have hwc0 : w_c = 0 := hw_c; subst hwc0
          have hzc_gt : 1 - q_cap / 2 < ‖z_c‖ := by
            by_contra hle; push Not at hle
            exact hnot_Kcapin ⟨(z_c, 0), ⟨mem_closedBall_zero_iff.mpr hle, rfl⟩, hzc_eq⟩
          have hzc_le1 : ‖z_c‖ ≤ 1 := mem_closedBall_zero_iff.mp hz_c
          obtain ⟨hEq_cap, hMem_OW⟩ :=
            (hCap_box (z_c, 0) (by linarith) (by linarith) (by simpa using hscap_pos)).mpr trivial
          rw [hEq_cap] at hzc_eq
          have hEq_p := hO_diffeo.injOn hMem_OW.1 hqU1.2.1 hzc_eq
          have hsnd := congrArg Prod.snd hEq_p
          rw [C.outletChart_base .first p₆.1 _ z_c] at hsnd
          exact ⟨1 - ‖z_c‖, sub_nonneg.mpr hzc_le1, hsnd.symm⟩
      obtain ⟨R, hR0, hR_eq⟩ := hNorm_nonneg
      have hre := congrArg Complex.re hR_eq
      simp [oc, HandleSites.outletChart, TorusFactor.outletCoordinates, TorusFactor.signedDistance] at hre
      linarith
    · exact hqCol.2 hcol
  obtain ⟨q, s, hq_pos, hq_lt, hs_pos, _, hBox⟩ :=
    exists_annular_box_of_eventuallyEq_attachingCircle_ST hPointwise
  exact ⟨q, s, hq_pos, by linarith, hs_pos, fun z w hlo hlt1 hw =>
    ((hBox (z, w) hlo (by linarith) hw).mpr trivial) hlt1⟩

set_option maxHeartbeats 1800000 in
/-- Normal-thins an embedded cap `C_pre` matching `P1.cap7_pos a.1 a.2` on `{rs ≤ ‖p.1‖}` so that:
1. Its outer half-open annulus `{rs ≤ ‖p.1‖ < 1}` is completely disjoint from `⋃ l, (P1.T6₁ l).baseCarrier`,
2. Its closed outer annulus `{rs ≤ ‖p.1‖}` is completely disjoint from `⋃ h, range (P1.F_patch h).core`. -/
theorem fillTwist_04b1_thin_pre_cap_off_base
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (a : CdxUltra3APlusTerm P1)
    {scale rs : ℝ} (hs0 : 0 < scale) (hs32 : scale ≤ 1 / 32)
    (C_pre : SmoothCap4D ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) hs0 hs32))
    (hC_inj : Function.Injective C_pre.disc.framing)
    (hAnn : ∀ p : StandardHandle, rs ≤ ‖(p.1 : Euc2)‖ →
      C_pre.disc.framing p = (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1, scale • p.2.1))) :
    ∃ (ρ : ℝ) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32),
      let C' := C_pre.subCap (α := 0) (by norm_num) hρ0 hρ32
      Function.Injective C'.disc.framing ∧
      range C'.disc.framing ⊆ range C_pre.disc.framing ∧
      (∀ p : StandardHandle, rs ≤ ‖(p.1 : Euc2)‖ →
        C'.disc.framing p = (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1, (scale * ρ) • p.2.1))) ∧
      Disjoint (C'.disc.framing '' {p : StandardHandle | rs ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1})
        (⋃ l, (P1.T6₁ l).baseCarrier) ∧
      Disjoint (C'.disc.framing '' {p : StandardHandle | rs ≤ ‖(p.1 : Euc2)‖})
        (⋃ h : P181S3PlusHdl P1.T6₁ P1.dec₁, range (P1.F_patch h).core) := by
  classical
  let G := P1.cap7_pos a.1 a.2
  obtain ⟨q_b, s_b, hqb0, _, hsb0, hBase_box⟩ :=
    fillTwist_04b1_terminalBoundary_openBox_disj_base P1 hCol a.1 a.2.1
  have hGerm_near : (fun z : complexTwoSpace =>
      ((P1.T6₁ a.1).Φ ∘ ((P1.T6₁ a.1).tower.terminalBoundary a.2.1).chart) z =
        (G.disc.disc.extMap ∘ complexTwoToEuc4CLE_A8) z) =ᶠ[𝓝ˢ attachingCircle] (fun _ => True) := by
    filter_upwards [G.collar] with z hz; exact propext ⟨fun _ => trivial, fun _ => hz⟩
  obtain ⟨q_g, s_g, hqg0, _, hsg0, _, hGerm_box⟩ :=
    exists_annular_box_of_eventuallyEq_attachingCircle_ST hGerm_near
  let r_c : ℝ := max (1 / 2) (1 - min q_b q_g / 2)
  have hrc_lt1 : r_c < 1 := max_lt (by norm_num) (by linarith [lt_min hqb0 hqg0])
  let Z_base_all : Set M := ⋃ l : OG.κ, (P1.T6₁ l).baseCarrier
  have hZall_cl : IsClosed Z_base_all :=
    (p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega)
      (fun l => (P1.T6₁ l).baseCarrier)
      (fun l _ hx => p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ l) hx)).isClosed_iUnion
      fun l => (P1.T6₁ l).isCompact_baseCarrier.isClosed
  let Z_base_for : Set M := ⋃ l : OG.κ, if l = a.1 then ∅ else (P1.T6₁ l).baseCarrier
  have hZfor_cl : IsClosed Z_base_for :=
    (p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega)
      (fun l => if l = a.1 then ∅ else (P1.T6₁ l).baseCarrier)
      (fun l _ hx => by
        split_ifs at hx
        · exact hx.elim
        · exact p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ l) hx)).isClosed_iUnion
      fun l => by split_ifs; exact isClosed_empty; exact (P1.T6₁ l).isCompact_baseCarrier.isClosed
  let Z_F : Set M := ⋃ h : P181S3PlusHdl P1.T6₁ P1.dec₁, range (P1.F_patch h).core
  have hZF_cl : IsClosed Z_F :=
    ((cdxS2P2_rich_handle_rooms_lf P1).subset fun h =>
      (P1.F_patch h).range_core_subset.trans ((P1.hF_sub_OF h).trans (P1.hOF_sub_W h))).isClosed_iUnion
      fun h => (isCompact_range (P1.F_patch h).core.continuous).isClosed
  let K_in4 : Set Euc4 := euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc2) r_c ×ˢ {(0 : Euc2)})
  have hKin4_cpt : IsCompact K_in4 :=
    ((isCompact_closedBall (0 : Euc2) r_c).prod isCompact_singleton).image continuous_euc2ProdToEuc4
  have hKin4_pre : K_in4 ⊆ G.disc.disc.extMap ⁻¹' Z_base_allᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ hz
    have hv0 : v = 0 := hv; subst hv0
    have hult : ‖u‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hu) hrc_lt1
    rcases mem_iUnion.mp hz with ⟨l, hl⟩
    have hcore : G.disc.disc.core ⟨u, mem_closedBall_zero_iff.mpr hult.le⟩ ∈ (P1.T6₁ l).baseCarrier := by
      rwa [← discCoreMap4D_eq_core G.disc.disc]
    exact cdxS2P2_rich_original_open_core_clear P1 a.1 a.2 ⟨u, mem_closedBall_zero_iff.mpr hult.le⟩
      (mem_ball_zero_iff.mpr hult) l hcore
  obtain ⟨s_in, hsin0, hsin_sub⟩ :=
    hKin4_cpt.exists_thickening_subset_open (hZall_cl.isOpen_compl.preimage G.disc.disc.contMDiff_extMap.continuous) hKin4_pre
  let K_full4 : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ {(0 : Euc2)})
  have hKfull4_cpt : IsCompact K_full4 :=
    ((isCompact_closedBall (0 : Euc2) 1).prod isCompact_singleton).image continuous_euc2ProdToEuc4
  have hKfull4_pre : K_full4 ⊆ G.disc.disc.extMap ⁻¹' Z_base_forᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ hz
    have hv0 : v = 0 := hv; subst hv0
    rcases mem_iUnion.mp hz with ⟨l, hl⟩
    split_ifs at hl with hlk
    · exact hl
    · have hcore : G.disc.disc.core ⟨u, hu⟩ ∈ (P1.T6₁ l).baseCarrier := by
        rwa [← discCoreMap4D_eq_core G.disc.disc]
      have hc0 : G.disc.disc.core ⟨u, hu⟩ ∈ range (S0.cap7_gp a.1 (P1.ePlusTerm a.1 a.2).1).disc.disc.core :=
        ⟨⟨u, hu⟩, (P1.hcap7_pos_core a.1 a.2 ⟨u, hu⟩).symm⟩
      rcases P1.hbase_sub l hcore with hOld | hNew
      · exact Set.disjoint_left.mp (S0.cap7_foreign_base a.1 (P1.ePlusTerm a.1 a.2).1 l (Ne.symm hlk))
          ((S0.cap7_gp a.1 (P1.ePlusTerm a.1 a.2).1).disc.disc.range_core_subset hc0) hOld
      · rcases mem_iUnion.mp hNew with ⟨i, hi⟩
        exact Set.disjoint_left.mp (P0.U_clean_disj_for_cap7 l i a.1 hlk (P1.ePlusTerm a.1 a.2).1)
          (subset_closure hi) hc0
  obtain ⟨s_for, hsfor0, hsfor_sub⟩ :=
    hKfull4_cpt.exists_thickening_subset_open (hZfor_cl.isOpen_compl.preimage G.disc.disc.contMDiff_extMap.continuous) hKfull4_pre
  let K_ann4 : Set Euc4 := euc2ProdToEuc4 '' ((ClosedD2 ∩ {u : Euc2 | rs ≤ ‖u‖}) ×ˢ {(0 : Euc2)})
  have hKann4_cpt : IsCompact K_ann4 :=
    (((isCompact_closedBall (0 : Euc2) 1).inter_right (isClosed_le continuous_const continuous_norm)).prod
      isCompact_singleton).image continuous_euc2ProdToEuc4
  have hKann4_pre : K_ann4 ⊆ G.disc.disc.extMap ⁻¹' Z_Fᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨hu, hurs⟩, hv⟩, rfl⟩ hz
    have hv0 : v = 0 := hv; subst hv0
    rcases mem_iUnion.mp hz with ⟨h, w, hwEq⟩
    have hcore_eq : G.disc.disc.core ⟨u, hu⟩ = (P1.F_patch h).core w := by
      rw [← discCoreMap4D_eq_core G.disc.disc]; exact hwEq.symm
    have hFr3 : (P1.F_patch h).core w ∈ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image := by
      let S := ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface
      have hz' := (P1.hz_props h w).1
      rw [(P1.hz_props h w).2]
      exact mem_image_of_mem _ (mem_image_of_mem _
        ((S.sites.planeInclusion_mem_surface_iff
          (p181_03a2_rem34_sub_chart S.sites (p181_03a2_rem2_sub_rem34 S.sites hz'.2))).mpr
          (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz'.1).le)))
    exact disjoint_left.mp (fillTwist_04b1_annCore_clear P1 a (r_cut := rs) h).2
      ⟨⟨u, hu⟩, hurs, rfl⟩ (hcore_eq ▸ hFr3)
  obtain ⟨s_F, hsF0, hsF_sub⟩ :=
    hKann4_cpt.exists_thickening_subset_open (hZF_cl.isOpen_compl.preimage G.disc.disc.contMDiff_extMap.continuous) hKann4_pre
  let s_cap : ℝ := min (min s_b s_g) (min s_in (min s_for s_F))
  have hscap0 : 0 < s_cap := lt_min (lt_min hsb0 hsg0) (lt_min hsin0 (lt_min hsfor0 hsF0))
  let ρ : ℝ := min (1 / 32 : ℝ) (s_cap / (2 * scale))
  have hρ0 : 0 < ρ := lt_min (by norm_num) (div_pos hscap0 (by positivity))
  have hρ32 : ρ ≤ 1 / 32 := min_le_left _ _
  have hscρ_lt : scale * ρ < s_cap := by
    have h1 : ρ ≤ s_cap / (2 * scale) := min_le_right _ _
    have h2 : scale * ρ ≤ scale * (s_cap / (2 * scale)) := mul_le_mul_of_nonneg_left h1 hs0.le
    have h3 : scale * (s_cap / (2 * scale)) = s_cap / 2 := by field_simp [hs0.ne']
    linarith
  let C' := C_pre.subCap (α := 0) (by norm_num) hρ0 hρ32
  let shrink (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨ρ • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hρ0.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
  have hfr (p : StandardHandle) : C'.disc.framing p = C_pre.disc.framing (shrink p) := by
    rw [fplus06c1_subCap_zero_framing C_pre hρ0 hρ32, ← C_pre.disc.extMap_eq]; rfl
  have hAnn' (p : StandardHandle) (hp : rs ≤ ‖(p.1 : Euc2)‖) :
      C'.disc.framing p = G.disc.disc.extMap (euc2ProdToEuc4 (p.1.1, (scale * ρ) • p.2.1)) := by
    rw [hfr p, hAnn (shrink p) hp]; simp [shrink, smul_smul, G]
  have hdist_le (p : StandardHandle) :
      dist (euc2ProdToEuc4 (p.1.1, (scale * ρ) • p.2.1)) (euc2ProdToEuc4 (p.1.1, 0)) ≤ scale * ρ := by
    rw [dist_eq_norm]
    have hn := norm_euc2ProdToEuc4_sub_le p.1.1 ((scale * ρ) • p.2.1) p.1.1 0
    rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg (mul_pos hs0 hρ0).le] at hn
    exact hn.trans (by nlinarith [mem_closedBall_zero_iff.mp p.2.2, mul_pos hs0 hρ0])
  refine ⟨ρ, hρ0, hρ32, ?_, C_pre.subCap_range_subset _ hρ0 hρ32, hAnn', ?_, ?_⟩
  · intro p q hpq
    rw [hfr, hfr] at hpq
    have h := hC_inj hpq
    have h1 : (shrink p).1 = (shrink q).1 := congrArg Prod.fst h
    exact Prod.ext h1
      (Subtype.ext (smul_right_injective Euc2 hρ0.ne' (congrArg (fun z : StandardHandle => z.2.1) h)))
  · rw [disjoint_left]
    rintro _ ⟨p, ⟨hprs, hplt1⟩, rfl⟩ hxB
    obtain ⟨l, hl⟩ := mem_iUnion.mp hxB
    rw [hAnn' p hprs] at hl
    by_cases hlk : l = a.1
    · subst l
      by_cases hle : ‖(p.1 : Euc2)‖ ≤ r_c
      · exact hsin_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
          ⟨(p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr hle, rfl⟩, rfl⟩,
          lt_of_le_of_lt (hdist_le p) (hscρ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))⟩)
          (mem_iUnion.mpr ⟨a.1, hl⟩)
      · push Not at hle
        let z : ℂ := complexToEuc2CLE_A8.symm p.1.1
        let w : ℂ := complexToEuc2CLE_A8.symm ((scale * ρ) • p.2.1)
        have hz_norm : ‖z‖ = ‖(p.1 : Euc2)‖ := complexToEuc2CLE_A8_symm_norm p.1.1
        have hw_norm : ‖w‖ ≤ scale * ρ := by
          rw [complexToEuc2CLE_A8_symm_norm, norm_smul, Real.norm_of_nonneg (mul_pos hs0 hρ0).le]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2, mul_pos hs0 hρ0]
        have h1_rc : 1 - min q_b q_g / 2 < ‖z‖ := by
          rw [hz_norm]; exact lt_of_le_of_lt (le_max_right _ _) hle
        have hqb_lt : 1 - q_b < ‖z‖ := by linarith [min_le_left q_b q_g, hqb0]
        have hqg_lt : 1 - q_g < ‖z‖ := by linarith [min_le_right q_b q_g, hqg0]
        have hwb : ‖w‖ < s_b := lt_of_le_of_lt hw_norm (hscρ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        have hwg : ‖w‖ < s_g := lt_of_le_of_lt hw_norm (hscρ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        have hzw_eq : complexTwoToEuc4CLE_A8 (z, w) = euc2ProdToEuc4 (p.1.1, (scale * ρ) • p.2.1) := by
          change euc2ProdToEuc4 (complexToEuc2CLE_A8 z, complexToEuc2CLE_A8 w) = _
          simp only [z, w, ContinuousLinearEquiv.apply_symm_apply]
        have hcol_eq : (P1.T6₁ a.1).Φ (((P1.T6₁ a.1).tower.terminalBoundary a.2.1).chart (z, w)) =
            G.disc.disc.extMap (euc2ProdToEuc4 (p.1.1, (scale * ρ) • p.2.1)) := by
          have h := (hGerm_box (z, w) hqg_lt (by linarith [hz_norm ▸ hplt1, hqg0]) hwg).mpr trivial
          simpa only [Function.comp_apply, hzw_eq] using h
        exact hBase_box z w hqb_lt (hz_norm ▸ hplt1) hwb (hcol_eq.symm ▸ hl)
    · exact hsfor_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
        ⟨(p.1.1, 0), ⟨p.1.2, rfl⟩, rfl⟩,
        lt_of_le_of_lt (hdist_le p) (hscρ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))⟩)
        (mem_iUnion.mpr ⟨l, by rw [ite_eq_right hlk]; exact hl⟩)
  · rw [disjoint_left]
    rintro _ ⟨p, hprs, rfl⟩ hxF
    rw [hAnn' p hprs] at hxF
    exact hsF_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
      ⟨(p.1.1, 0), ⟨⟨p.1.2, hprs⟩, rfl⟩, rfl⟩,
      lt_of_le_of_lt (hdist_le p) (hscρ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))⟩) hxF

/-! ## Section 3 — Guard Ball Around `D_pos3 h ∩ r₃` Avoiding Any Compact Set -/

/-- For any `(+)`-handle `h` and any compact set `K_caps` disjoint from `range (P1.D_pos3 h).disc.core`,
provides a guard ball `closedBall z₀ r_g` around `z₀ := P1.z_patch h ⟨P1.u₀ h, ...⟩` and a safe point
`x_safe ∈ OpenD2` for `cdxUltra3A_slide_preserving_annuli`. -/
theorem fillTwist_04b1_guard_ball_avoid_compact
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (h : P181S3PlusHdl P1.T6₁ P1.dec₁)
    {K_caps : Set M} (hKcpt : IsCompact K_caps)
    (hKdisj : Disjoint K_caps (range (P1.D_pos3 h).disc.core)) :
    let T6 := P1.T6₁ h.1
    let S := ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface
    let u₀ : ClosedD2 := ⟨P1.u₀ h, ball_subset_closedBall (P1.hu₀_open h)⟩
    let z₀ : ℂ := P1.z_patch h u₀
    ∃ (r_g : ℝ) (x_safe : Euc2) (hxs : x_safe ∈ OpenD2),
      0 < r_g ∧
      closedBall z₀ r_g ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2) ∧
      P1.z_patch h ⟨x_safe, ball_subset_closedBall hxs⟩ ∉ closedBall z₀ r_g ∧
      Disjoint K_caps (T6.Φ '' (S.parametrization '' (S.sites.planeInclusion '' closedBall z₀ r_g))) := by
  intro T6 S u₀ z₀
  have hxs_ex : ∃ x_safe : Euc2, x_safe ∈ OpenD2 ∧ x_safe ≠ P1.u₀ h := by
    by_cases h0 : P1.u₀ h = 0
    · refine ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), 0], ?_, ?_⟩
      · rw [mem_ball_zero_iff, EuclideanSpace.norm_eq]
        norm_num [Fin.sum_univ_two]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      · intro heq; rw [h0] at heq
        have := congrArg (fun v : Euc2 => v 0) heq; norm_num at this
    · exact ⟨0, mem_ball_self zero_lt_one, Ne.symm h0⟩
  obtain ⟨x_safe, hxs, hxs_ne⟩ := hxs_ex
  have hzx_ne : P1.z_patch h ⟨x_safe, ball_subset_closedBall hxs⟩ ≠ z₀ :=
    fun heq => hxs_ne (congrArg Subtype.val (P1.hz_inj h heq))
  let O_z : Set ℂ := ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2)
  have hOz_open : IsOpen O_z := isOpen_ball.inter (p181_03a2_isOpen_rem2 S.sites)
  have hz₀_Oz : z₀ ∈ O_z := (P1.hz_props h u₀).1
  have hOz_src : O_z ⊆ S.sites.planeChartSource :=
    fun z hz => p181_03a2_rem34_sub_chart S.sites (p181_03a2_rem2_sub_rem34 S.sites hz.2)
  have hOz_surf : S.sites.planeInclusion '' O_z ⊆ S.sites.surface := by
    rintro _ ⟨z, hz, rfl⟩
    exact (S.sites.planeInclusion_mem_surface_iff (hOz_src hz)).mpr
      (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)
  let f : ℂ → M := fun z => T6.Φ (S.parametrization (S.sites.planeInclusion z))
  have hf_cont : ContinuousOn f O_z :=
    T6.smooth.continuousOn.comp
      (S.continuousOn_parametrization.comp (S.sites.diffeoOn_planeInclusion.cont.mono hOz_src)
        (fun z hz => hOz_surf ⟨z, hz, rfl⟩))
      (fun z hz => (P1.env_r3 h).hr₃_W ⟨_, hOz_surf ⟨z, hz, rfl⟩, rfl⟩)
  have hfz₀_nK : f z₀ ∉ K_caps := by
    have hEq : f z₀ = (P1.D_pos3 h).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ := by
      dsimp only [f]
      rw [← (P1.hz_props h u₀).2, ← discCoreMap4D_eq_core (P1.F_patch h) u₀]
      exact (P1.hDpos3_hit0 h).symm
    rw [hEq]
    exact fun hmem => disjoint_left.mp hKdisj hmem (mem_range_self _)
  let V_z : Set ℂ := O_z ∩ f ⁻¹' K_capsᶜ
  have hVz_open : IsOpen V_z := hf_cont.isOpen_inter_preimage hOz_open hKcpt.isClosed.isOpen_compl
  obtain ⟨r₀, hr₀_pos, hBr₀⟩ := Metric.isOpen_iff.mp hVz_open z₀ ⟨hz₀_Oz, hfz₀_nK⟩
  let r_g : ℝ := min (r₀ / 2) (dist (P1.z_patch h ⟨x_safe, ball_subset_closedBall hxs⟩) z₀ / 2)
  have hrg_pos : 0 < r_g := lt_min (half_pos hr₀_pos) (half_pos (dist_pos.mpr hzx_ne))
  have hBg_sub_Vz : closedBall z₀ r_g ⊆ V_z :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr₀_pos))).trans hBr₀
  refine ⟨r_g, x_safe, hxs, hrg_pos, hBg_sub_Vz.trans inter_subset_left, ?_, ?_⟩
  · intro hmem
    have hle : dist (P1.z_patch h ⟨x_safe, ball_subset_closedBall hxs⟩) z₀ ≤ r_g := mem_closedBall.mp hmem
    have hlt : r_g < dist (P1.z_patch h ⟨x_safe, ball_subset_closedBall hxs⟩) z₀ :=
      (min_le_right _ _).trans_lt (half_lt_self (dist_pos.mpr hzx_ne))
    linarith
  · rw [disjoint_left]
    rintro _ hxK ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    exact (hBg_sub_Vz hz).2 hxK

end P2RichPrep
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fillTwist_04b1_annCore_clear
#print axioms Poincare4DModern.Core.fillTwist_04b1_thin_pre_cap_off_base
#print axioms Poincare4DModern.Core.fillTwist_04b1_guard_ball_avoid_compact
