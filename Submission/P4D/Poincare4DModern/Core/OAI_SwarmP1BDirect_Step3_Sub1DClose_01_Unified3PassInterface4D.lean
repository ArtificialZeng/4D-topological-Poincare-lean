import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_01_ChainAndGenPos4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_02_Sub1BCReduction4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Sub1Reduction25B_CloseStep1_4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2B_BdyTwistV2_02_Close4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Unified 3-Pass Mode-I Interface & End-to-End Reduction
(`OAI_SwarmP1BDirect_Step3_Sub1DClose_01_Unified3PassInterface4D`)

Defines the clean shared interface for the unified 3-pass Mode-I pipeline closing **ALL of
`P1B-3A`** (`P1BDirectV2Step3Sub1_PrecontractAndSeparate`), **`P1BDirectV2Step3`**, and
**`Poincare4DModern.Core.hP1B_v3`** (at `≤ 42 ≤ 47` hops, with zero `Sub1C`/`MC`/`π₁`-null/Stage-6
gauge twisting):
1. **`P1BStep3CollarAndLShrunk`** & **`p1bStep3_shrink_C1_collarAndL`**: unconditionally shrinks
   every `(C1.T6 k).collar` AND `(C1.T6 k).L` so `range collarMap ∪ Φ '' L` is 100% disjoint from
   every Stage-1 child `Φ '' (dec.h₁ i₁).support`.
2. **`P1BStep3RealNormalNearStage6`** & **`p1bStep3_unified_Kprot_of_lf_caps`**: proves that any
   locally finite union of `SwarmLevel4OutletDisk` cores on `C1.T6` (excluding target terminal `s`)
   is closed, avoids `(C1.T6 l).baseCarrier \ Φ '' B_other_l`, and satisfies `Sub1E_03A`'s exact
   `w.im = 0` real-normal neighborhood condition near every Stage-6 `.second` circle of `dec.h₂ l i₁ i₂`.
3. **`P1BStep3ClearCapOffSideCapEngine`**: single reusable Mode-I Stage-2 dual clearing engine
   (`Sub1E_02` + `Step2_PushDownTower4D` + `Sub1E_03B` + `Step1_ExteriorMaster4D` + `S_dual`),
   preserving exact `collar`, `balanced = 0`, `dp_fin`, `open_own`, `foreign_base`, `obs_clear`,
   `Ω_room`-containment, `K_prot`-avoidance, and open-neighborhood `O_X`-invariance of all remaining
   crossings `X_keep`.
4. **`P1BStep3Unified3PassDriver`**: countable locally-finite 3-pass enumeration driver
   (`≤ 2 → 6 → 14 → 42 ≤ 47` hops) parametric over `P1BStep3ClearCapOffSideCapEngine`.
5. **`p1bStep3_unified_step3Sub1_of_engine_and_driver`**, **`p1bStep3_unified_step3_of_engine_and_driver`**,
   and **`p1bStep3_unified_hP1B_v3_of_engine_and_driver`** (actively wiring unconditionally closed
   `swarm_p1b_step1_uncond` and `p1bStep2V2_step2_uncond`!).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Collar + Compact Guard `L` Shrinking -/

section CollarAndLShrink

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Strengthened collar-shrunk invariant: for every `k` and every Stage-1 child `dec.h₁ i₁`,
BOTH `range (C1.T6 k).collar.collarMap` AND `(C1.T6 k).Φ '' (C1.T6 k).L` are disjoint from
`(C1.T6 k).Φ '' (dec.h₁ i₁).support`. -/
def P1BStep3CollarAndLShrunk (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) : Prop :=
  ∀ (k : OG.κ) (dec : SixLevelTowerDecomp (C1.T6 k).tower) (i₁ : dec.r₁.Outlet),
    Disjoint (range (C1.T6 k).collar.collarMap ∪ (C1.T6 k).Φ '' (C1.T6 k).L)
      ((C1.T6 k).Φ '' (dec.h₁ i₁).support)

/-- **Unconditional Collar + `L` Shrink (`p1bStep3_shrink_C1_collarAndL`)**:
Shrinks every `(C1.T6 k).collar` and `(C1.T6 k).L` via `p1bStep3_exists_minimal_collar_L` and
`p1bStep3_shrink_collar_to_t0'`, preserving `tower, W, Φ, D_o, U_mod, cap7` definitionally. -/
theorem p1bStep3_shrink_C1_collarAndL (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) :
    ∃ C1' : P1BDirectOneStoreyCappedTowerV2 D H5,
      P1BStep3CollarAndLShrunk C1' ∧ FPlusCollarShrunk C1' := by
  classical
  have hEach (k : OG.κ) :
      ∃ (L_min : Set complexTwoSpace) (innerB : FramedDiskBoundary M OG.obstacleW)
        (collar' : OuterWhitneyCollar4D innerB (OG.b_W k)) (t₁ : ℝ),
        IsCompact L_min ∧ L_min ⊆ (C1.T6 k).L ∧
        range collar'.collarMap ⊆ (D.G_W k).stage1.toThickened.thickening ∧
        t₁ < 1 / 2 ∧
        (∀ p : outerCollarAnnulus, t₁ ≤ ‖(p.1.1 : Euc2)‖ → ‖(p.1.1 : Euc2)‖ ≤ 1 / 2 →
          let z := (C1.T6 k).tower.attachingBoundary.chart
            ((2 : ℝ) • oaiEuc2Iso p.1.1.1, (C1.T6 k).R • oaiEuc2Iso p.1.2.1)
          z ∈ L_min ∧ (C1.T6 k).Φ z = collar'.collarMap p) ∧
        ((OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
          collar'.collarMap '' {p : outerCollarAnnulus |
            (3 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1}) ∧
        Disjoint ((C1.T6 k).Φ '' (C1.T6 k).tower.interiorSupport)
          (collar'.collarMap '' outerCollarClosedHalf) ∧
        range collar'.collarMap ⊆ range (C1.T6 k).collar.collarMap ∧
        (∀ (dec : SixLevelTowerDecomp (C1.T6 k).tower) (i₁ : dec.r₁.Outlet),
          Disjoint (range collar'.collarMap ∪ (C1.T6 k).Φ '' L_min)
            ((C1.T6 k).Φ '' (dec.h₁ i₁).support)) := by
    let T6 := C1.T6 k
    let dec₀ := p1bStep3_unpack_sixLevel T6.levels T6.uncapped_nonempty
    obtain ⟨t₀', L_min, ht0_ge, ht0_lt, hL_cpt, hL_sub, hL_disj, hprod⟩ :=
      p1bStep3_exists_minimal_collar_L T6 dec₀
    let t₀'' : ℝ := max t₀' (1 / 4)
    have ht0''_lo : 1 / 4 ≤ t₀'' := le_max_right _ _
    have ht0''_ge : T6.t₀ ≤ t₀'' := ht0_ge.trans (le_max_left _ _)
    have ht0''_lt : t₀'' < 1 / 2 := max_lt ht0_lt (by norm_num)
    have hprod'' : ∀ p : outerCollarAnnulus, t₀'' ≤ ‖(p.1.1 : Euc2)‖ → ‖(p.1.1 : Euc2)‖ ≤ 1 / 2 →
        let z := T6.tower.attachingBoundary.chart
          ((2 : ℝ) • oaiEuc2Iso p.1.1.1, T6.R • oaiEuc2Iso p.1.2.1)
        z ∈ L_min ∧ T6.Φ z = T6.collar.collarMap p :=
      fun p hlo hhi => hprod p ((le_max_left _ _).trans hlo) hhi
    obtain ⟨T6s, _, _, _, _, _, hts_col_eq, hts_col_sub, hts_col_L, _⟩ :=
      p1bStep3_shrink_collar_to_t0' T6 ht0''_lo ht0''_ge ht0''_lt hL_cpt hL_sub hprod''
    let t₁ : ℝ := (t₀'' + 1 / 2) / 2
    have ht1_lt : t₁ < 1 / 2 := by dsimp [t₁]; linarith
    have ht0''_le_t1 : t₀'' ≤ t₁ := by dsimp [t₁]; linarith
    refine ⟨L_min, T6s.innerBoundary, T6s.collar, t₁, hL_cpt, hL_sub,
      T6s.collar_sub_stage1, ht1_lt, ?_, ?_, ?_, hts_col_sub, ?_⟩
    · intro p hlo hhi
      have hp := hprod'' p (ht0''_le_t1.trans hlo) hhi
      exact ⟨hp.1, hp.2.trans (hts_col_eq p hlo).symm⟩
    · intro x hx
      rcases T6.old_inner_far hx with ⟨p, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨p, ⟨h1, h2, h3⟩, hts_col_eq p (by linarith)⟩
    · have hEq : T6s.collar.collarMap '' outerCollarClosedHalf =
          T6.collar.collarMap '' outerCollarClosedHalf := by
        ext y; constructor
        · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, (hts_col_eq p (ht1_lt.le.trans hp)).symm⟩
        · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, hts_col_eq p (ht1_lt.le.trans hp)⟩
      rw [hEq]; exact T6.base_clear
    · intro dec i₁
      have hh1_sub_int : (dec.h₁ i₁).support ⊆ T6.tower.interiorSupport := by
        intro x hxi
        have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
        refine ⟨dec.eq₁.symm ▸ Tower.child_subset dec.h₁ i₁ hxi, fun hb => ?_⟩
        rw [dec.eq₁] at hb
        have hr1 : x ∈ dec.r₁.support := subset_union_left (dec.r₁.surface.attachingBoundary_subset_image hb)
        have hcont : x ∈ (dec.h₁ i₁).attachingBoundary.support := (ha₁.contact i₁) ▸ ⟨hr1, hxi⟩
        rw [(ha₁.entry i₁).framedCircle_image_eq] at hcont
        exact (dec.r₁.surface.outgoingBoundary_subset_interior i₁.1 hcont).2 hb
      have hh1_sub_dec0 : (dec.h₁ i₁).support ⊆ ⋃ j₁ : dec₀.r₁.Outlet, (dec₀.h₁ j₁).support := by
        suffices ∀ (r' : TowerStage .uncapped) (h' : r'.Outlet → Tower),
            Tower.attach r' h' = Tower.attach dec₀.r₁ dec₀.h₁ →
            ∀ j, (h' j).support ⊆ ⋃ j₁ : dec₀.r₁.Outlet, (dec₀.h₁ j₁).support from
          this dec.r₁ dec.h₁ (dec.eq₁.symm.trans dec₀.eq₁) i₁
        intro r' h' hEq j; cases hEq; exact subset_iUnion (fun j₁ => (dec₀.h₁ j₁).support) j
      have hdisj_L : Disjoint (T6.Φ '' L_min) (T6.Φ '' (dec.h₁ i₁).support) := by
        rw [Set.disjoint_left]
        rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
        have hzEq := T6.injective (T6.base_sub (Or.inr (hL_sub hz₁)))
          (T6.base_sub (Or.inl (T6.tower.nostrict (hh1_sub_int hz₂)))) hEq.symm
        exact Set.disjoint_left.mp hL_disj hz₁ (hzEq ▸ hh1_sub_dec0 hz₂)
      have hdisj_half : Disjoint (T6.collar.collarMap '' outerCollarClosedHalf)
          (T6.Φ '' (dec.h₁ i₁).support) :=
        (T6.base_clear.mono_left (image_mono hh1_sub_int)).symm
      exact Disjoint.union_left ((Disjoint.union_left hdisj_L hdisj_half).mono_left hts_col_L) hdisj_L
  choose L_min innerB collar' t₁ hL_cpt hL_sub hCol_st1 ht1_lt hProd hOldFar hBaseCl hCol_sub hDisj using hEach
  let T6' (k : OG.κ) : P1BDirectRerootedSixLevel D H5.U k :=
    { C1.T6 k with
      L := L_min k
      compactL := hL_cpt k
      base_sub := (union_subset_union Subset.rfl (hL_sub k)).trans (C1.T6 k).base_sub
      innerBoundary := innerB k
      collar := collar' k
      collar_sub_stage1 := hCol_st1 k
      t₀ := t₁ k
      t₀_lt := ht1_lt k
      product_eq := hProd k
      old_inner_far := hOldFar k
      base_clear := hBaseCl k
      model_avoid := fun t => ((C1.T6 k).model_avoid t).mono_right (union_subset_union Subset.rfl (hL_sub k)) }
  have hbase_sub (k : OG.κ) : (T6' k).baseCarrier ⊆ (C1.T6 k).baseCarrier :=
    union_subset_union (image_mono (union_subset_union Subset.rfl (hL_sub k))) (hCol_sub k)
  let C1' : P1BDirectOneStoreyCappedTowerV2 D H5 :=
    { T6 := T6'
      T6_dual_foreign_clear := fun k l hne => (C1.T6_dual_foreign_clear k l hne).mono_right (hbase_sub l)
      T6_dual_collar_clear := fun k => (C1.T6_dual_collar_clear k).mono_right (hCol_sub k)
      T6_dual_outside_patch_clear := fun k =>
        (C1.T6_dual_outside_patch_clear k).mono_right
          (image_mono (union_subset_union Subset.rfl (hL_sub k)))
      T6_dual_higher_clear := C1.T6_dual_higher_clear
      cap7 := C1.cap7
      cap7_open_disj_base := fun k t l => (C1.cap7_open_disj_base k t l).mono_right (hbase_sub l)
      cap7_foreign_base := fun k t l hne => (C1.cap7_foreign_base k t l hne).mono_right (hbase_sub l)
      cap7_disj_obs := C1.cap7_disj_obs
      cap7_small := C1.cap7_small }
  exact ⟨C1', fun k dec i₁ => hDisj k dec i₁,
    fun k dec i₁ => (hDisj k dec i₁).mono_left subset_union_left⟩

end CollarAndLShrink

/-! ## Section 2 — Real-Normal Stage-6 Protection & Automatic `K_prot` Helper -/

section RealNormalAndKProt

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Exact `Sub1E_03A` real-normal (`w.im = 0`) condition near every Stage-6 `.second` outlet circle
of `dec.h₂ i₁ i₂`. -/
def P1BStep3RealNormalNearStage6
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (K_caps : Set M) : Prop :=
  ∀ (i₃ : (dec.r₃ i₁ i₂).Outlet) (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet)
    (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet) (o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet)
    (ρ : ℝ), 0 < ρ →
    ∃ V_o : Set complexTwoSpace, IsOpen V_o ∧
      ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support ⊆ V_o ∧
      ∀ y ∈ V_o, T6.Φ y ∈ K_caps →
        ∃ s ∈ (dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.sites.surface, ∃ t : ℝ,
          |t| < ρ ∧ y = (dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.chart (s, (t : ℂ))

/-- Dual Stage-2 outlet on the same handle of `dec.r₂ i₁` as `i₂`. -/
def p1bStep3_dualStage2Outlet {T : Tower} (dec : SixLevelTowerDecomp T)
    {i₁ : dec.r₁.Outlet} (i₂ : (dec.r₂ i₁).Outlet) : (dec.r₂ i₁).Outlet :=
  ⟨(i₂.1.1, p1bStep3_swapFactor i₂.1.2), Or.inl rfl⟩

lemma p1bStep3_dualStage2Outlet_ne {T : Tower} (dec : SixLevelTowerDecomp T)
    {i₁ : dec.r₁.Outlet} (i₂ : (dec.r₂ i₁).Outlet) :
    p1bStep3_dualStage2Outlet dec i₂ ≠ i₂ := by
  intro h
  have h2 := congrArg (fun o : (dec.r₂ i₁).Outlet => o.1.2) h
  exact p1bStep3_swapFactor_ne i₂.1.2 h2

lemma p1bStep3_realNormalNearStage6_union
    {l : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U l}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {K₁ K₂ : Set M}
    (h1 : P1BStep3RealNormalNearStage6 T6 dec i₁ i₂ K₁)
    (h2 : P1BStep3RealNormalNearStage6 T6 dec i₁ i₂ K₂) :
    P1BStep3RealNormalNearStage6 T6 dec i₁ i₂ (K₁ ∪ K₂) := by
  intro i₃ i₄ i₅ o ρ hρ
  obtain ⟨V₁, hV₁o, hsub₁, hp₁⟩ := h1 i₃ i₄ i₅ o ρ hρ
  obtain ⟨V₂, hV₂o, hsub₂, hp₂⟩ := h2 i₃ i₄ i₅ o ρ hρ
  refine ⟨V₁ ∩ V₂, hV₁o.inter hV₂o, subset_inter hsub₁ hsub₂, fun y hy hK => ?_⟩
  rcases hK with hK₁ | hK₂
  · exact hp₁ y hy.1 hK₁
  · exact hp₂ y hy.2 hK₂

/-- Single `SwarmLevel4OutletDisk` on terminal `t_o` satisfies the real-normal (`w.im = 0`)
condition near its own Stage-6 `.second` outlet circle `o`. -/
lemma p1bStep3_single_outletDisk_realNormalNearStage6
    {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (i₃ : (dec.r₃ i₁ i₂).Outlet) (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet)
    (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet) (o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet)
    (G : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      (T6.tower.terminalBoundary (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩))
      T6.Φ (T6.D_o (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩))
      (T6.U_mod (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)))
    (hG_open_own : ∀ u : Euc2, ‖u‖ < 1 →
      G.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ T6.baseCarrier)
    {ρ : ℝ} (hρ0 : 0 < ρ) :
    ∃ V_o : Set complexTwoSpace, IsOpen V_o ∧
      ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support ⊆ V_o ∧
      ∀ y ∈ V_o, T6.Φ y ∈ range G.disc.disc.core →
        ∃ s ∈ (dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.sites.surface, ∃ t : ℝ,
          |t| < ρ ∧ y = (dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.chart (s, (t : ℂ)) := by
  classical
  let t_o : T6.tower.Terminal := dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩
  let r₆ := dec.r₆ i₁ i₂ i₃ i₄ i₅
  let g := r₆.outletCircle o
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible := dec.eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
  have ha₆ : (Tower.attach r₆ (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible := dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
  have htb_germ : SameBoundaryGerm (T6.tower.terminalBoundary t_o).chart g.chart := by
    rw [dec.terminalBoundary_symm ⟨i₁, i₂, i₃, i₄, i₅⟩ o]
    exact ha₆.entry o
  have htb_supp : (T6.tower.terminalBoundary t_o).support = g.support :=
    htb_germ.framedCircle_image_eq
  have hcol : (T6.Φ ∘ g.chart) =ᶠ[𝓝ˢ attachingCircle] (G.disc.disc.extMap ∘ complexTwoToEuc4CLE_A8) :=
    (htb_germ.symm.fun_comp T6.Φ).trans G.collar
  obtain ⟨V_c, hVc_nhds, hVc_eq⟩ := Filter.eventually_iff_exists_mem.mp hcol
  obtain ⟨V_c', hVc'_o, hatt_Vc', hVc'_sub⟩ := _root_.mem_nhdsSet_iff_exists.mp hVc_nhds
  obtain ⟨H_g, hHg_o, hatt_Hg, hHg_dif⟩ := g.diffeoOn.extends_to_open isCompact_attachingCircle
  have hg_W : g.support ⊆ T6.W :=
    (htb_supp ▸ T6.tower.outlet_subset t_o).trans (subset_union_left.trans T6.base_sub)
  let U_both : Set complexTwoSpace := V_c' ∩ (H_g ∩ g.chart ⁻¹' T6.W)
  have hUboth_o : IsOpen U_both :=
    hVc'_o.inter (hHg_dif.cont.isOpen_inter_preimage hHg_o T6.openW)
  have hatt_Uboth : attachingCircle ⊆ U_both := fun w hw =>
    ⟨hatt_Vc' hw, hatt_Hg hw, hg_W ⟨w, hw, rfl⟩⟩
  obtain ⟨δ_c, hδc0, hδc_th⟩ := isCompact_attachingCircle.exists_thickening_subset_open hUboth_o hatt_Uboth
  let δ : ℝ := min (min (δ_c / 2) (ρ / 2)) (1 / 2)
  have hδ0 : 0 < δ := lt_min (lt_min (half_pos hδc0) (half_pos hρ0)) (by norm_num)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_lt_ρ : δ < ρ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hρ0)
  have hδ_lt_c : δ < δ_c := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδc0)
  let K_in : Set M := G.disc.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ ≤ 1 - δ}
  have hKin_cpt : IsCompact K_in := by
    have hcl : IsClosed {u : ClosedD2 | ‖(u : Euc2)‖ ≤ 1 - δ} :=
      isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact hcl.isCompact.image G.disc.disc.core.continuous
  have hKin_disj_g : Disjoint K_in (T6.Φ '' g.support) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨y, hy, hEq⟩
    have hlt : ‖(u : Euc2)‖ < 1 := lt_of_le_of_lt hu (by linarith)
    have hbase : T6.Φ y ∈ T6.baseCarrier :=
      Or.inl ⟨y, Or.inl (T6.tower.outlet_subset t_o (htb_supp.symm ▸ hy)), rfl⟩
    have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
      (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    exact hG_open_own u.1 hlt (hcore ▸ hEq ▸ hbase)
  let V_o : Set complexTwoSpace := T6.W ∩ T6.Φ ⁻¹' K_inᶜ
  have hVo_o : IsOpen V_o := T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hKin_cpt.isClosed.isOpen_compl
  have hg_Vo : g.support ⊆ V_o := fun y hy =>
    ⟨hg_W hy, fun hK => Set.disjoint_left.mp hKin_disj_g hK ⟨y, hy, rfl⟩⟩
  refine ⟨V_o, hVo_o, hg_Vo, fun y hy ⟨u, huEq⟩ => ?_⟩
  have hu_gt : 1 - δ < ‖(u : Euc2)‖ := by
    by_contra hle; push Not at hle
    exact hy.2 ⟨u, hle, huEq⟩
  let z : ℂ := complexToEuc2CLE_A8.symm u.1
  have hz_norm : ‖z‖ = ‖(u : Euc2)‖ := complexToEuc2CLE_A8_symm_norm u.1
  have hz_le1 : ‖z‖ ≤ 1 := hz_norm.symm ▸ mem_closedBall_zero_iff.mp u.2
  have hz_gt : 1 - δ < ‖z‖ := hz_norm.symm ▸ hu_gt
  have hz_in : (z, (0 : ℂ)) ∈ U_both := hδc_th (Metric.mem_thickening_iff.mpr
    ⟨((radialDirection z).val, 0), attachingCircle_iff.mpr ⟨unitSphere.unit _, rfl⟩, by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
      have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
        rw [sub_smul, one_smul, scale_radialDirection]
      rw [hsub, norm_smul, Real.norm_eq_abs, unitSphere.unit _, mul_one, abs_of_nonpos (by linarith)]
      linarith⟩)
  have hEq_col : G.disc.disc.core u = T6.Φ (g.chart (z, 0)) := by
    have h1 := hVc_eq (z, 0) (hVc'_sub hz_in.1)
    have h2 : complexTwoToEuc4CLE_A8 (z, 0) =
        handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [z, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
    change T6.Φ (g.chart (z, 0)) = G.disc.disc.extMap (complexTwoToEuc4CLE_A8 (z, 0)) at h1
    rw [h2, G.disc.disc.extMap_eq] at h1
    exact h1.symm
  have hrot1 : r₆.surface.outletRotation o.1 = 1 := r₆.freeFactorUntwisted o.1 o.2
  have hch_eq : g.chart (z, 0) =
      r₆.surface.chart (r₆.surface.sites.generatingCircle o.1.1.1 o.1.2 (radialDirection z),
        ((o.1.2.signedDistance (1 - ‖z‖) : ℝ) : ℂ)) := by
    change (r₆.surface.outgoingBoundary o.1).chart (z, 0) = _
    rw [FramedSurface.outgoingBoundary_eq, hrot1, Function.comp_apply, HandleSites.outletChart_base]
  have hy_eq : y = g.chart (z, 0) :=
    T6.injective hy.1 hz_in.2.2 (huEq.symm.trans hEq_col)
  refine ⟨r₆.surface.sites.generatingCircle o.1.1.1 o.1.2 (radialDirection z),
    (r₆.surface.sites.axisCircles_subset_interior
      (r₆.surface.sites.generatingCircle_axisCircles o.1.1.2 o.1.2 _)).1,
    o.1.2.signedDistance (1 - ‖z‖), ?_, hy_eq.trans hch_eq⟩
  have hsd : |o.1.2.signedDistance (1 - ‖z‖)| = 1 - ‖z‖ := by
    cases h2 : o.1.2
    · simp [TorusFactor.signedDistance, abs_of_nonneg (by linarith : 0 ≤ 1 - ‖z‖)]
    · simp [TorusFactor.signedDistance, abs_of_nonpos (by linarith : ‖z‖ - 1 ≤ 0)]
  rw [hsd]; linarith

/-- Any single `SwarmLevel4OutletDisk` on `(C1.T6 k)` satisfies `P1BStep3RealNormalNearStage6`
on ANY Stage-2 child `dec.h₂ l i₁ i₂` (both `k = l` and `k ≠ l`)! -/
lemma p1bStep3_single_cap_realNormalNearStage6
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (dec : ∀ m, SixLevelTowerDecomp (C1.T6 m).tower)
    {k : OG.κ} {t : (C1.T6 k).tower.Terminal}
    (C : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t))
    (hC_open_own : ∀ u : Euc2, ‖u‖ < 1 →
      C.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 k).baseCarrier)
    (hC_foreign : ∀ m, m ≠ k → Disjoint (range C.disc.disc.core) (C1.T6 m).baseCarrier)
    {l : OG.κ} (i₁ : (dec l).r₁.Outlet) (i₂ : ((dec l).r₂ i₁).Outlet) :
    P1BStep3RealNormalNearStage6 (C1.T6 l) (dec l) i₁ i₂ (range C.disc.disc.core) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  intro i₃ i₄ i₅ o ρ hρ
  let t_o : (C1.T6 l).tower.Terminal := (dec l).terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩
  let g := ((dec l).r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o
  have ha₁ : (Tower.attach (dec l).r₁ (dec l).h₁).Admissible := (dec l).eq₁ ▸ (C1.T6 l).admissible
  have ha₂ : (Tower.attach ((dec l).r₂ i₁) ((dec l).h₂ i₁)).Admissible := (dec l).eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach ((dec l).r₃ i₁ i₂) ((dec l).h₃ i₁ i₂)).Admissible := (dec l).eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ : (Tower.attach ((dec l).r₄ i₁ i₂ i₃) ((dec l).h₄ i₁ i₂ i₃)).Admissible := (dec l).eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach ((dec l).r₅ i₁ i₂ i₃ i₄) ((dec l).h₅ i₁ i₂ i₃ i₄)).Admissible := (dec l).eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
  have ha₆ : (Tower.attach ((dec l).r₆ i₁ i₂ i₃ i₄ i₅) ((dec l).h₆ i₁ i₂ i₃ i₄ i₅)).Admissible :=
    (dec l).eq₆ i₁ i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
  have htb_supp : ((C1.T6 l).tower.terminalBoundary t_o).support = g.support := by
    rw [(dec l).terminalBoundary_symm ⟨i₁, i₂, i₃, i₄, i₅⟩ o]
    exact (ha₆.entry o).framedCircle_image_eq
  by_cases hkl : k = l
  · subst hkl
    by_cases ht : t = t_o
    · subst ht
      exact p1bStep3_single_outletDisk_realNormalNearStage6 (C1.T6 k) (dec k) i₁ i₂ i₃ i₄ i₅ o C hC_open_own hρ
    · have hC_cl : IsClosed (range C.disc.disc.core) := (isCompact_range C.disc.disc.core.continuous).isClosed
      have hdisj : Disjoint (range C.disc.disc.core) ((C1.T6 k).Φ '' g.support) := by
        rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨y, hy, hye⟩
        by_cases hu : ‖(u : Euc2)‖ < 1
        · have hcore : C.disc.disc.core u = C.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
            (C.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
          exact hC_open_own u.1 hu (hcore ▸ hye ▸
            Or.inl ⟨y, Or.inl ((C1.T6 k).tower.outlet_subset t_o (htb_supp.symm ▸ hy)), rfl⟩)
        · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
          let z : ℂ := complexToEuc2CLE_A8.symm u.1
          have hz_att : (z, (0 : ℂ)) ∈ attachingCircle :=
            attachingCircle_iff.mpr ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact hu1, rfl⟩
          have hcol := C.collar.self_of_nhdsSet hz_att
          have h2 : complexTwoToEuc4CLE_A8 (z, 0) =
              handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
            simp [z, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
          change (C1.T6 k).Φ (((C1.T6 k).tower.terminalBoundary t).chart (z, 0)) =
            C.disc.disc.extMap (complexTwoToEuc4CLE_A8 (z, 0)) at hcol
          rw [h2, C.disc.disc.extMap_eq] at hcol
          have hxW : ((C1.T6 k).tower.terminalBoundary t).chart (z, 0) ∈ (C1.T6 k).W :=
            (C1.T6 k).base_sub (Or.inl ((C1.T6 k).tower.outlet_subset t ⟨(z, 0), hz_att, rfl⟩))
          have hyW : y ∈ (C1.T6 k).W :=
            (C1.T6 k).base_sub (Or.inl ((C1.T6 k).tower.outlet_subset t_o (htb_supp.symm ▸ hy)))
          have hxy := (C1.T6 k).injective hxW hyW (hcol.trans hye.symm)
          exact Set.disjoint_left.mp
            (p1bStep3_terminalBoundary_pw (C1.T6 k).admissible (C1.T6 k).levels
              (C1.T6 k).uncapped_nonempty ht)
            ⟨(z, 0), hz_att, rfl⟩ (hxy ▸ htb_supp.symm ▸ hy)
      let V_o : Set complexTwoSpace := (C1.T6 k).W ∩ (C1.T6 k).Φ ⁻¹' (range C.disc.disc.core)ᶜ
      refine ⟨V_o, (C1.T6 k).smooth.continuousOn.isOpen_inter_preimage (C1.T6 k).openW hC_cl.isOpen_compl,
        fun y hy => ⟨(C1.T6 k).base_sub (Or.inl ((C1.T6 k).tower.outlet_subset t_o (htb_supp.symm ▸ hy))),
          fun hmem => Set.disjoint_left.mp hdisj hmem ⟨y, hy, rfl⟩⟩,
        fun _ hy hmem => (hy.2 hmem).elim⟩
  · have hC_cl : IsClosed (range C.disc.disc.core) := (isCompact_range C.disc.disc.core.continuous).isClosed
    have hdisj : Disjoint (range C.disc.disc.core) ((C1.T6 l).Φ '' g.support) :=
      (hC_foreign l (Ne.symm hkl)).mono_right fun _ ⟨y, hy, hye⟩ =>
        Or.inl ⟨y, Or.inl ((C1.T6 l).tower.outlet_subset t_o (htb_supp.symm ▸ hy)), hye⟩
    let V_o : Set complexTwoSpace := (C1.T6 l).W ∩ (C1.T6 l).Φ ⁻¹' (range C.disc.disc.core)ᶜ
    refine ⟨V_o, (C1.T6 l).smooth.continuousOn.isOpen_inter_preimage (C1.T6 l).openW hC_cl.isOpen_compl,
      fun y hy => ⟨(C1.T6 l).base_sub (Or.inl ((C1.T6 l).tower.outlet_subset t_o (htb_supp.symm ▸ hy))),
        fun hmem => Set.disjoint_left.mp hdisj hmem ⟨y, hy, rfl⟩⟩,
      fun _ hy hmem => (hy.2 hmem).elim⟩

/-- **Automatic `K_prot` Helper for the 3-Pass Driver (`p1bStep3_unified_Kprot_of_lf_caps`)**:
For ANY locally finite family of `SwarmLevel4OutletDisk`s `F` on `C1.T6` and ANY index subset `S`
excluding `⟨l, s⟩`, the union `K_prot := ⋃ a ∈ S, range (F a).core` automatically satisfies:
1. `IsClosed K_prot`,
2. `Disjoint K_prot ((C1.T6 l).baseCarrier \ (C1.T6 l).Φ '' B_other_l)`, and
3. `P1BStep3RealNormalNearStage6 (C1.T6 l) (dec l) i₁ i₂ K_prot` for ALL `(i₁, i₂)`! -/
theorem p1bStep3_unified_Kprot_of_lf_caps
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (dec : ∀ m, SixLevelTowerDecomp (C1.T6 m).tower)
    (F : ∀ k (t : (C1.T6 k).tower.Terminal),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t))
    (hF_open_own : ∀ k t (u : Euc2), ‖u‖ < 1 →
      (F k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 k).baseCarrier)
    (hF_foreign : ∀ k t m, m ≠ k →
      Disjoint (range (F k t).disc.disc.core) (C1.T6 m).baseCarrier)
    (hF_lf : LocallyFinite (fun a : Σ k, (C1.T6 k).tower.Terminal =>
      range (F a.1 a.2).disc.disc.core))
    {l : OG.κ} {s : (C1.T6 l).tower.Terminal}
    (S : Set (Σ k, (C1.T6 k).tower.Terminal)) (hs_notS : ⟨l, s⟩ ∉ S) :
    let K_prot : Set M := ⋃ a ∈ S, range (F a.1 a.2).disc.disc.core
    let B_other_l : Set complexTwoSpace :=
      ⋃ (u : (C1.T6 l).tower.Terminal) (_ : u ≠ s), ((C1.T6 l).tower.terminalBoundary u).support
    IsClosed K_prot ∧
    Disjoint K_prot ((C1.T6 l).baseCarrier \ (C1.T6 l).Φ '' B_other_l) ∧
    (∀ (i₁ : (dec l).r₁.Outlet) (i₂ : ((dec l).r₂ i₁).Outlet),
      P1BStep3RealNormalNearStage6 (C1.T6 l) (dec l) i₁ i₂ K_prot) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  intro K_prot B_other_l
  have hcl_sub : ∀ T : Set (Σ k, (C1.T6 k).tower.Terminal),
      IsClosed (⋃ a ∈ T, range (F a.1 a.2).disc.disc.core) := fun T => by
    have hlfT : LocallyFinite (fun a : T => range (F a.1.1 a.1.2).disc.disc.core) := fun x => by
      obtain ⟨U, hUx, hfin⟩ := hF_lf x
      exact ⟨U, hUx, (hfin.preimage (Subtype.val_injective.injOn)).subset fun _ h => h⟩
    have hEq : (⋃ a ∈ T, range (F a.1 a.2).disc.disc.core) =
        ⋃ a : T, range (F a.1.1 a.1.2).disc.disc.core := by ext x; simp
    rw [hEq]
    exact hlfT.isClosed_iUnion fun a => (isCompact_range (F a.1.1 a.1.2).disc.disc.core.continuous).isClosed
  refine ⟨hcl_sub S, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro y hyK ⟨hyB, hy_nB⟩
    rcases mem_iUnion₂.mp hyK with ⟨⟨k, t⟩, hktS, ⟨u, rfl⟩⟩
    by_cases hkl : k = l
    · subst hkl
      have htne : t ≠ s := fun h => hs_notS (h ▸ hktS)
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : (F k t).disc.disc.core u = (F k t).disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          ((F k t).disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact hF_open_own k t u.1 hu (hcore ▸ hyB)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        let z : ℂ := complexToEuc2CLE_A8.symm u.1
        have hz_att : (z, (0 : ℂ)) ∈ attachingCircle :=
          attachingCircle_iff.mpr ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact hu1, rfl⟩
        have hcol := (F k t).collar.self_of_nhdsSet hz_att
        have h2 : complexTwoToEuc4CLE_A8 (z, 0) =
            handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
          simp [z, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
        change (C1.T6 k).Φ (((C1.T6 k).tower.terminalBoundary t).chart (z, 0)) =
          (F k t).disc.disc.extMap (complexTwoToEuc4CLE_A8 (z, 0)) at hcol
        rw [h2, (F k t).disc.disc.extMap_eq] at hcol
        exact hy_nB ⟨((C1.T6 k).tower.terminalBoundary t).chart (z, 0),
          mem_iUnion₂.mpr ⟨t, htne, ⟨(z, 0), hz_att, rfl⟩⟩, hcol⟩
    · exact Set.disjoint_left.mp (hF_foreign k t l (Ne.symm hkl)) (mem_range_self u) hyB
  · intro i₁ i₂ i₃ i₄ i₅ o ρ hρ
    let t_o : (C1.T6 l).tower.Terminal := (dec l).terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩
    let g := ((dec l).r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o
    have ha₁ : (Tower.attach (dec l).r₁ (dec l).h₁).Admissible := (dec l).eq₁ ▸ (C1.T6 l).admissible
    have ha₂ : (Tower.attach ((dec l).r₂ i₁) ((dec l).h₂ i₁)).Admissible := (dec l).eq₂ i₁ ▸ ha₁.sub i₁
    have ha₃ : (Tower.attach ((dec l).r₃ i₁ i₂) ((dec l).h₃ i₁ i₂)).Admissible := (dec l).eq₃ i₁ i₂ ▸ ha₂.sub i₂
    have ha₄ : (Tower.attach ((dec l).r₄ i₁ i₂ i₃) ((dec l).h₄ i₁ i₂ i₃)).Admissible := (dec l).eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
    have ha₅ : (Tower.attach ((dec l).r₅ i₁ i₂ i₃ i₄) ((dec l).h₅ i₁ i₂ i₃ i₄)).Admissible := (dec l).eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
    have ha₆ : (Tower.attach ((dec l).r₆ i₁ i₂ i₃ i₄ i₅) ((dec l).h₆ i₁ i₂ i₃ i₄ i₅)).Admissible :=
      (dec l).eq₆ i₁ i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
    have htb_supp : ((C1.T6 l).tower.terminalBoundary t_o).support = g.support := by
      rw [(dec l).terminalBoundary_symm ⟨i₁, i₂, i₃, i₄, i₅⟩ o]
      exact (ha₆.entry o).framedCircle_image_eq
    let K_other : Set M := ⋃ a ∈ S \ {⟨l, t_o⟩}, range (F a.1 a.2).disc.disc.core
    have hKother_cl : IsClosed K_other := hcl_sub (S \ {⟨l, t_o⟩})
    have hKother_disj : Disjoint K_other ((C1.T6 l).Φ '' g.support) := by
      rw [Set.disjoint_left]; rintro _ hmem ⟨y, hy, hye⟩
      rcases mem_iUnion₂.mp hmem with ⟨⟨k, t⟩, ⟨_, hne_to⟩, ⟨u, hEq⟩⟩
      by_cases hkl : k = l
      · subst hkl
        have htne : t ≠ t_o := fun h => hne_to (by subst h; rfl)
        by_cases hu : ‖(u : Euc2)‖ < 1
        · have hcore : (F k t).disc.disc.core u = (F k t).disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
            ((F k t).disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
          exact hF_open_own k t u.1 hu (hcore ▸ hEq ▸ hye ▸
            Or.inl ⟨y, Or.inl ((C1.T6 k).tower.outlet_subset t_o (htb_supp.symm ▸ hy)), rfl⟩)
        · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
          let z : ℂ := complexToEuc2CLE_A8.symm u.1
          have hz_att : (z, (0 : ℂ)) ∈ attachingCircle :=
            attachingCircle_iff.mpr ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact hu1, rfl⟩
          have hcol := (F k t).collar.self_of_nhdsSet hz_att
          have h2 : complexTwoToEuc4CLE_A8 (z, 0) =
              handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
            simp [z, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
          change (C1.T6 k).Φ (((C1.T6 k).tower.terminalBoundary t).chart (z, 0)) =
            (F k t).disc.disc.extMap (complexTwoToEuc4CLE_A8 (z, 0)) at hcol
          rw [h2, (F k t).disc.disc.extMap_eq] at hcol
          have hxW : ((C1.T6 k).tower.terminalBoundary t).chart (z, 0) ∈ (C1.T6 k).W :=
            (C1.T6 k).base_sub (Or.inl ((C1.T6 k).tower.outlet_subset t ⟨(z, 0), hz_att, rfl⟩))
          have hyW : y ∈ (C1.T6 k).W :=
            (C1.T6 k).base_sub (Or.inl ((C1.T6 k).tower.outlet_subset t_o (htb_supp.symm ▸ hy)))
          have hxy := (C1.T6 k).injective hxW hyW ((hcol.trans hEq).trans hye.symm)
          exact Set.disjoint_left.mp
            (p1bStep3_terminalBoundary_pw (C1.T6 k).admissible (C1.T6 k).levels
              (C1.T6 k).uncapped_nonempty htne)
            ⟨(z, 0), hz_att, rfl⟩ (hxy ▸ htb_supp.symm ▸ hy)
      · exact Set.disjoint_left.mp (hF_foreign k t l (Ne.symm hkl)) ⟨u, hEq⟩
          (Or.inl ⟨y, Or.inl ((C1.T6 l).tower.outlet_subset t_o (htb_supp.symm ▸ hy)), hye⟩)
    let V_oth : Set complexTwoSpace := (C1.T6 l).W ∩ (C1.T6 l).Φ ⁻¹' K_otherᶜ
    have hVoth_o : IsOpen V_oth :=
      (C1.T6 l).smooth.continuousOn.isOpen_inter_preimage (C1.T6 l).openW hKother_cl.isOpen_compl
    have hg_Voth : g.support ⊆ V_oth := fun y hy =>
      ⟨(C1.T6 l).base_sub (Or.inl ((C1.T6 l).tower.outlet_subset t_o (htb_supp.symm ▸ hy))),
        fun hK => Set.disjoint_left.mp hKother_disj hK ⟨y, hy, rfl⟩⟩
    obtain ⟨V_self, hVself_o, hg_Vself, hVself_prop⟩ :=
      p1bStep3_single_outletDisk_realNormalNearStage6 (C1.T6 l) (dec l) i₁ i₂ i₃ i₄ i₅ o
        (F l t_o) (hF_open_own l t_o) hρ
    refine ⟨V_oth ∩ V_self, hVoth_o.inter hVself_o, subset_inter hg_Voth hg_Vself, fun y hy hK => ?_⟩
    rcases mem_iUnion₂.mp hK with ⟨a, haS, haR⟩
    by_cases ha_eq : a = ⟨l, t_o⟩
    · subst ha_eq; exact hVself_prop y hy.2 haR
    · exact (hy.1.2 (mem_iUnion₂.mpr ⟨a, ⟨haS, ha_eq⟩, haR⟩)).elim

end RealNormalAndKProt

/-! ## Section 3 — Shared Unified 3-Pass Interfaces (`Engine` + `Driver`) & End-to-End Reduction -/

section Unified3PassInterfaces

/-- **Single Reusable Mode-I Clearing Engine (`P1BStep3ClearCapOffSideCapEngine`)**:
Clears ALL finite transverse simple crossings of a balanced `SwarmLevel4OutletDisk` `C` against
a target `SwarmLevel4OutletDisk` `G` (on terminal `s` of `C1.T6 l`, with Stage-2 index `(i₁, i₂)`)
by pushing off `G` (`Sub1E_02`), pushing down to Stage 3 `dec.r₃ l i₁ i₂` (`Step2_PushDownTower4D`),
and pair-tubing into the `baseCarrier`-clear & `K_prot`-clear Mode-I dual sphere `S_dual` on
`dec.h₂ l i₁ (p1bStep3_dualStage2Outlet (dec l) i₂)`.

Preserves exact `collar`, `balanced = 0`, `dp_fin`, `open_own`, `foreign_base`, `obs_clear`,
`Ω_room`-containment, `K_prot`-avoidance, and open-neighborhood `O_X`-invariance of all remaining
crossings `X_keep`! -/
def P1BStep3ClearCapOffSideCapEngine : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (_hCol : P1BStep3CollarAndLShrunk C1)
    (dec : ∀ m, SixLevelTowerDecomp (C1.T6 m).tower)
    {k : OG.κ} {t : (C1.T6 k).tower.Terminal}
    (C : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t))
    (_hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.disc.core p.1 = C.disc.disc.core p.2}.Finite)
    (_hC_open_own : ∀ u : Euc2, ‖u‖ < 1 →
      C.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 k).baseCarrier)
    (_hC_foreign : ∀ m, m ≠ k → Disjoint (range C.disc.disc.core) (C1.T6 m).baseCarrier)
    (_hC_obs : Disjoint (range C.disc.disc.core) OG.obstacleWExt)
    {l : OG.κ} {s : (C1.T6 l).tower.Terminal}
    (G : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 l).tower.terminalBoundary s) (C1.T6 l).Φ ((C1.T6 l).D_o s) ((C1.T6 l).U_mod s))
    (_hne : (⟨k, t⟩ : Σ m, (C1.T6 m).tower.Terminal) ≠ ⟨l, s⟩)
    (_hG_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ G.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite)
    (_hG_open_own : ∀ u : Euc2, ‖u‖ < 1 →
      G.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 l).baseCarrier)
    (_hG_foreign : ∀ m, m ≠ l → Disjoint (range G.disc.disc.core) (C1.T6 m).baseCarrier)
    (_hG_obs : Disjoint (range G.disc.disc.core) OG.obstacleWExt)
    (_hCG_fin : {p : ClosedD2 × ClosedD2 | C.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite)
    (_hCG_transv : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
      manifoldTransverseSign4D P.orient
        (discCoreMap4D C.disc.disc) (discCoreMap4D G.disc.disc) x.1 y.1 ≠ 0)
    (_hCG_simple_C : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ∀ v : ClosedD2, C.disc.disc.core v = C.disc.disc.core x → v = x)
    (_hCG_simple_G : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ∀ w : ClosedD2, G.disc.disc.core w = G.disc.disc.core y → w = y)
    {Ω_room K_prot X_keep : Set M}
    (_hΩ_open : IsOpen Ω_room)
    (_hG_Ω : range G.disc.disc.core ⊆ Ω_room)
    (_hU_Ω : H5.U l ⊆ Ω_room)
    (_hK_cl : IsClosed K_prot)
    (_hK_base : Disjoint K_prot ((C1.T6 l).baseCarrier \
      (C1.T6 l).Φ '' (⋃ (u : (C1.T6 l).tower.Terminal) (_ : u ≠ s),
        ((C1.T6 l).tower.terminalBoundary u).support)))
    (_hK_real : P1BStep3RealNormalNearStage6 (C1.T6 l) (dec l)
      ((dec l).terminalToSigma s).1.1
      (p1bStep3_dualStage2Outlet (dec l) ((dec l).terminalToSigma s).1.2.1) K_prot)
    (_hK_G_fin : {u : ClosedD2 | G.disc.disc.core u ∈ K_prot}.Finite)
    (_hK_disj_CG : Disjoint (range C.disc.disc.core ∩ range G.disc.disc.core) K_prot)
    (_hX_fin : X_keep.Finite)
    (_hX_disj_G : Disjoint X_keep (range G.disc.disc.core))
    (_hX_disj_base : Disjoint X_keep (C1.T6 l).baseCarrier),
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
        discCoreMap4D C'.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc.disc)

/-- **Countable Locally-Finite 3-Pass Enumeration Driver (`P1BStep3Unified3PassDriver`)**:
Given `P1BStep3ClearCapOffSideCapEngine` and collar+`L`-shrunk `(C1, S0)`, executes Passes 1–3
(`2 → 6 → 14 → 42 ≤ 47` hops) on unchanged `C1.T6` to emit globally pairwise core-disjoint
balanced Level-7 outlet disks `F7` within `m_rad ≤ 47` hops! -/
def P1BStep3Unified3PassDriver : Prop :=
  P1BStep3ClearCapOffSideCapEngine →
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (_hCol : P1BStep3CollarAndLShrunk C1),
    P1BStep3Stage0Data C1 →
    ∃ (F7 : ∀ k (t : (C1.T6 k).tower.Terminal),
        SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t))
      (m_rad : ℕ),
      m_rad ≤ 47 ∧
      (∀ k t (u : Euc2), ‖u‖ < 1 →
        (F7 k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 k).baseCarrier) ∧
      (∀ k t l, k ≠ l → Disjoint (range (F7 k t).disc.disc.core) (C1.T6 l).baseCarrier) ∧
      (∀ k t, Disjoint (range (F7 k t).disc.disc.core) OG.obstacleWExt) ∧
      (∀ k, Pairwise fun t s : (C1.T6 k).tower.Terminal =>
        Disjoint (range (F7 k t).disc.disc.core) (range (F7 k s).disc.disc.core)) ∧
      (∀ k l, k ≠ l → ∀ (t : (C1.T6 k).tower.Terminal) (s : (C1.T6 l).tower.Terminal),
        Disjoint (range (F7 k t).disc.disc.core) (range (F7 l s).disc.disc.core)) ∧
      (∀ k t, ∀ x ∈ range (F7 k t).disc.disc.core,
        P1BStep3SymEps1Chain r ε m_rad x ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt))

private theorem p1bStep3_unified_run_pipeline
    (hEng : P1BStep3ClearCapOffSideCapEngine)
    (hDrv : P1BStep3Unified3PassDriver)
    (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) :
    Nonempty (P1BDirectSeparatedSevenLevelPreData D H5) ∧
    Nonempty (P1BDirectStep3SeparatedCores D H5) := by
  obtain ⟨C1', hCol', _⟩ := p1bStep3_shrink_C1_collarAndL C1
  obtain ⟨S0⟩ := p1bStep3_build_stage0 C1'
  obtain ⟨F7, m_rad, hm_rad, hopen, hfor, hobs, hps, hpc, hhop⟩ :=
    hDrv hEng ε P OG D H5 C1' hCol' S0
  exact p1bStep3_separatedCores_of_hopRad C1'.T6 F7 hopen hfor hobs hps hpc hm_rad hhop

/-- **Unified 3-Pass Reduction to `P1B-3A` (Parametric Witness-Chain Form)**. -/
theorem p1bStep3_unified_step3Sub1Extra_of_engine_and_driver
    {Extra1 : P1BDirectV2Extra1Pred} {Extra2 : P1BDirectV2Extra2Pred}
    (hEng : P1BStep3ClearCapOffSideCapEngine)
    (hDrv : P1BStep3Unified3PassDriver) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate Extra1 Extra2 := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 _ _
  exact (p1bStep3_unified_run_pipeline hEng hDrv ε P OG D H5 C1).2

/-- **Unified 3-Pass Reduction to Literal `hP1B_3A` (`P1BDirectV2Step3Sub1_PrecontractAndSeparate True True`)**. -/
theorem p1bStep3_unified_step3Sub1_of_engine_and_driver
    (hEng : P1BStep3ClearCapOffSideCapEngine)
    (hDrv : P1BStep3Unified3PassDriver) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  p1bStep3_unified_step3Sub1Extra_of_engine_and_driver hEng hDrv

/-- **Unified 3-Pass Reduction to ALL of `P1BDirectV2Step3`**. -/
theorem p1bStep3_unified_step3_of_engine_and_driver
    (hEng : P1BStep3ClearCapOffSideCapEngine)
    (hDrv : P1BStep3Unified3PassDriver) :
    P1BDirectV2Step3 := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1
  exact (p1bStep3_unified_run_pipeline hEng hDrv ε P OG D H5 C1).1

/-- **Unified 3-Pass Reduction to Unconditional Frozen `Poincare4DModern.Core.hP1B_v3`**
(actively wiring unconditionally closed `swarm_p1b_step1_uncond` and `p1bStep2V2_step2_uncond`!). -/
theorem p1bStep3_unified_hP1B_v3_of_engine_and_driver
    (hEng : P1BStep3ClearCapOffSideCapEngine)
    (hDrv : P1BStep3Unified3PassDriver) :
    Poincare4DModern.Core.hP1B_v3 :=
  swarm_p1bDirectV2_hP1B_v3_of_steps123
    swarm_p1b_step1_uncond
    p1bStep2V2_step2_uncond
    (p1bStep3_unified_step3_of_engine_and_driver hEng hDrv)

end Unified3PassInterfaces

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_shrink_C1_collarAndL
#print axioms Poincare4DModern.Core.p1bStep3_single_outletDisk_realNormalNearStage6
#print axioms Poincare4DModern.Core.p1bStep3_single_cap_realNormalNearStage6
#print axioms Poincare4DModern.Core.p1bStep3_unified_Kprot_of_lf_caps
#print axioms Poincare4DModern.Core.p1bStep3_unified_step3Sub1_of_engine_and_driver
#print axioms Poincare4DModern.Core.p1bStep3_unified_step3_of_engine_and_driver
#print axioms Poincare4DModern.Core.p1bStep3_unified_hP1B_v3_of_engine_and_driver
