import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Stage6Graft4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_02_Prop181Interface4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_05_Step2Assembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_04A_Prop181Step0_CleanRooms4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Pi1NullFill4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Engine 04A0:
# `K_extra`-Preserving Stage-6 Grafting, `Stage2DualSphere` Transport, `cap7⁺` Retag & `F_cont`
(`OAI_SwarmP1BDirect_Step3_UniEng_P181_04A0_Stage6GraftExtra4D`)

Upgrades `Stage6Graft4D.p1bStep3_replace_minus_stage6_with_charts` with a compact extra preserved
set `K_extra ⊆ T6.W` (in Step 1: `T6.Φ ⁻¹' (⋃ i₁, (S_raw' k i₁).mvfClosedCarrier)`) so that:
1. **`p1bStep3_uniEng_replace_minus_stage6_with_Kextra`**: produces `T6' : P1BDirectRerootedSixLevel D H5.U k`
   with `T6'.collar = T6.collar` (definitionally), `K_extra ⊆ T6'.W`, `EqOn T6'.Φ T6.Φ (K_keep ∪ K_extra)`,
   `∀ x ∈ K_keep ∪ K_extra, T6'.Φ =ᶠ[𝓝 x] T6.Φ`, exact per-`i₁` `h₁` support localization inside
   `T6.Φ '' (dec.h₁ i₁).support ∪ ⋃_{j.1.1 = i₁} V_priv j`, and exact `(+)`-terminal retagging.
2. **`p1bStep3_uniEng_transport_stage2DualSphere`**: transports `P1BStep3Stage2DualSphere` across
   grafted `T6'` using `K_extra ⊆ T6'.W` and `EqOn T6'.Φ T6.Φ K_extra` (replacing `Δ0` with `Δ0_clean`).
3. **`p1bStep3_uniEng_retag_plus_cap7`**: retags any `(+)`-side `SwarmLevel4OutletDisk` from `T6`
   onto grafted `T6'` preserving `.disc` definitionally.
4. **`p1bStep3_uniEng_grafted_T6_clearances_and_Fcont`**: unconditionally discharges `collar_L_shrunk₁`,
   all four `T6₁_dual_*` clearances, and all of `F_cont` at `(1, 4)` from `P0.U_clean`!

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

open private p1bStep3_graft_glue_chart p1bStep3_graft_neg_models
  outletCastEquiv' outletCircle_outletCastEquiv' from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Stage6Graft4D

section Stage6GraftKExtra

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

private lemma u04A0_tower_attach_inj {r₁ r₁' : TowerStage .uncapped}
    {h₁ : r₁.Outlet → Tower} {h₁' : r₁'.Outlet → Tower}
    (hEq : Tower.attach r₁ h₁ = Tower.attach r₁' h₁') :
    ∃ hR : r₁ = r₁', ∀ i : r₁.Outlet, h₁ i = h₁' (hR ▸ i) := by
  injection hEq with _ hR hH
  refine ⟨hR, fun i => ?_⟩
  subst hR
  exact congrFun (eq_of_heq hH) i

private lemma u04A0_rebuilt_h1_support_sub_germ {T : Tower} (dec : SixLevelTowerDecomp T)
    (ha : T.Admissible)
    (r₆' : dec.Stage5Idx → TowerStage .partiallyCapped)
    (hGerm : ∀ j : dec.Stage5Idx,
      SameBoundaryGerm (r₆' j).surface.attachingBoundary.chart (dec.stage5OutletCircle j).chart)
    (i₁ : dec.r₁.Outlet) :
    ((p1bStep3_rebuiltDecomp dec r₆').h₁ i₁).support ⊆
      (dec.h₁ i₁).support ∪
        ⋃ (i₂ : (dec.r₂ i₁).Outlet) (i₃ : (dec.r₃ i₁ i₂).Outlet)
          (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet) (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet),
          (r₆' ⟨i₁, i₂, i₃, i₄, i₅⟩).interiorSupport := by
  have hr2 : (dec.r₂ i₁).support ⊆ (dec.h₁ i₁).support := dec.eq₂ i₁ ▸ Tower.stage (dec.h₂ i₁)
  have hh2 (i₂) : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support := dec.eq₂ i₁ ▸ Tower.child_subset (dec.h₂ i₁) i₂
  have hr3 (i₂) : (dec.r₃ i₁ i₂).support ⊆ (dec.h₁ i₁).support :=
    (dec.eq₃ i₁ i₂ ▸ Tower.stage (dec.h₃ i₁ i₂)).trans (hh2 i₂)
  have hh3 (i₂ i₃) : (dec.h₃ i₁ i₂ i₃).support ⊆ (dec.h₁ i₁).support :=
    (dec.eq₃ i₁ i₂ ▸ Tower.child_subset (dec.h₃ i₁ i₂) i₃).trans (hh2 i₂)
  have hr4 (i₂ i₃) : (dec.r₄ i₁ i₂ i₃).support ⊆ (dec.h₁ i₁).support :=
    (dec.eq₄ i₁ i₂ i₃ ▸ Tower.stage (dec.h₄ i₁ i₂ i₃)).trans (hh3 i₂ i₃)
  have hh4 (i₂ i₃ i₄) : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₁ i₁).support :=
    (dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset (dec.h₄ i₁ i₂ i₃) i₄).trans (hh3 i₂ i₃)
  have hr5 (i₂ i₃ i₄) : (dec.r₅ i₁ i₂ i₃ i₄).support ⊆ (dec.h₁ i₁).support :=
    (dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.stage (dec.h₅ i₁ i₂ i₃ i₄)).trans (hh4 i₂ i₃ i₄)
  have _ := ha
  intro x hx
  simp only [p1bStep3_rebuiltDecomp, Tower.support, mem_union, mem_iUnion] at hx
  rcases hx with hx2 | ⟨i₂, hx3 | ⟨i₃, hx4 | ⟨i₄, hx5 | ⟨i₅, hx6⟩⟩⟩⟩
  · exact Or.inl (hr2 hx2)
  · exact Or.inl (hr3 i₂ hx3)
  · exact Or.inl (hr4 i₂ i₃ hx4)
  · exact Or.inl (hr5 i₂ i₃ i₄ hx5)
  · simp only [Tower.singleStage, Tower.support, mem_union, mem_iUnion] at hx6
    have hx6' : x ∈ (r₆' ⟨i₁, i₂, i₃, i₄, i₅⟩).support := by
      rcases hx6 with h | ⟨o, ho⟩
      · exact h
      · exact (r₆' ⟨i₁, i₂, i₃, i₄, i₅⟩).nostrict ((r₆' ⟨i₁, i₂, i₃, i₄, i₅⟩).tips o ho)
    rw [(r₆' ⟨i₁, i₂, i₃, i₄, i₅⟩).support_eq_union, (hGerm ⟨i₁, i₂, i₃, i₄, i₅⟩).framedCircle_image_eq] at hx6'
    rcases hx6' with hint | hbdy
    · exact Or.inr (mem_iUnion.mpr ⟨i₂, mem_iUnion.mpr ⟨i₃, mem_iUnion.mpr ⟨i₄, mem_iUnion.mpr ⟨i₅, hint⟩⟩⟩⟩)
    · exact Or.inl (hr5 i₂ i₃ i₄ ((dec.r₅ i₁ i₂ i₃ i₄).nostrict ((dec.r₅ i₁ i₂ i₃ i₄).tips i₅ hbdy)))

set_option maxHeartbeats 2000000 in
/-- **Chart-Glued `(-)`-Side Stage-6 Grafting Preserving `K_extra` (`p1bStep3_uniEng_replace_minus_stage6_with_Kextra`)**:
Identical to `Stage6Graft4D.p1bStep3_replace_minus_stage6_with_charts`, except it ALSO preserves
an arbitrary compact set `K_extra ⊆ T6.W` (disjoint from `⋃ U_priv j`, with `T6.Φ '' K_extra`
disjoint from `⋃ V_priv j`) inside `T6'.W` with `EqOn T6'.Φ T6.Φ K_extra` and `T6'.collar = T6.collar`! -/
theorem p1bStep3_uniEng_replace_minus_stage6_with_Kextra
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    {t₀' : ℝ} {L_min K_extra : Set complexTwoSpace}
    (_ht₀_le : T6.t₀ ≤ t₀') (ht₀'_lt : t₀' < 1 / 2)
    (hLmin_cpt : IsCompact L_min) (hLmin_sub : L_min ⊆ T6.L)
    (hprod_min : ∀ p : outerCollarAnnulus, t₀' ≤ ‖(p.1.1 : Euc2)‖ → ‖(p.1.1 : Euc2)‖ ≤ 1 / 2 →
      let z := T6.tower.attachingBoundary.chart ((2 : ℝ) • oaiEuc2Iso p.1.1.1, T6.R • oaiEuc2Iso p.1.2.1)
      z ∈ L_min ∧ T6.Φ z = T6.collar.collarMap p)
    (hKextra_cpt : IsCompact K_extra) (hKextra_sub_W : K_extra ⊆ T6.W)
    (U_priv : {j : dec.Stage5Idx // dec.isPlus5 j = false} → Set complexTwoSpace)
    (U_mod' : {t : T6.tower.Terminal // dec.isPlusTerminal t = true} → Set complexTwoSpace)
    (hUpriv_open : ∀ j, IsOpen (U_priv j))
    (hUpriv_disj_keep : ∀ j, Disjoint (U_priv j)
      (dec.body5Support ∪ L_min ∪ (⋃ jP : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 jP.1).support) ∪ K_extra))
    (hUpriv_pw : Pairwise fun j₁ j₂ => Disjoint (U_priv j₁) (U_priv j₂))
    (hUmod'_open : ∀ t, IsOpen (U_mod' t))
    (hUmod'_sub : ∀ t, U_mod' t ⊆ T6.U_mod t.1)
    (hUmod'_disk : ∀ t, T6.D_o t.1 '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_mod' t)
    (hUpriv_disj_Umod' : ∀ j t, Disjoint (U_priv j) (U_mod' t))
    (V_priv : {j : dec.Stage5Idx // dec.isPlus5 j = false} → Set M)
    (hVpriv_open : ∀ j, IsOpen (V_priv j))
    (hVpriv_disj_keep : ∀ j, Disjoint (V_priv j)
      (T6.Φ '' (dec.body5Support ∪ L_min ∪
        (⋃ jP : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 jP.1).support) ∪ K_extra) ∪
        range T6.collar.collarMap))
    (hVpriv_pw : Pairwise fun j₁ j₂ => Disjoint (V_priv j₁) (V_priv j₂))
    (stage_new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    (W_new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → Set complexTwoSpace)
    (Φ_new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → complexTwoSpace → M)
    (D_st : ∀ j : {j : dec.Stage5Idx // dec.isPlus5 j = false}, (stage_new j).Outlet → ambientSelfMap)
    (hWn_open : ∀ j, IsOpen (W_new j))
    (hSn_sub_W : ∀ j, (stage_new j).support ⊆ W_new j)
    (hSn_int_U : ∀ j, (stage_new j).interiorSupport ⊆ U_priv j)
    (hΦn_cd : ∀ j, ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (Φ_new j) (W_new j))
    (hΦn_inj : ∀ j, InjOn (Φ_new j) (W_new j))
    (hΦn_bij : ∀ j, ∀ y ∈ W_new j, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_new j y) ∘ Φ_new j) y))
    (hΦn_H5 : ∀ j, Φ_new j '' W_new j ⊆ H5.U k)
    (hΦn_int_V : ∀ j, Φ_new j '' (stage_new j).interiorSupport ⊆ V_priv j)
    (hΦn_germ : ∀ j, Φ_new j =ᶠ[𝓝ˢ (dec.stage5OutletCircle j.1).support] T6.Φ)
    (hSn_germ : ∀ j, SameBoundaryGerm (stage_new j).surface.attachingBoundary.chart (dec.stage5OutletCircle j.1).chart)
    (hDst_dif : ∀ j o, DiffeoOn (D_st j o) (zeroSlice closedUnitDisk))
    (hDst_germ : ∀ j o, SameBoundaryGerm (D_st j o) ((stage_new j).outletCircle o).chart)
    (hDst_in_U : ∀ j o, D_st j o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv j)
    (hDst_avoid : ∀ j o, Disjoint (D_st j o '' zeroSlice (ball (0 : ℂ) 1)) (stage_new j).support)
    (hDst_pw : ∀ j, Pairwise fun o₁ o₂ =>
      Disjoint (D_st j o₁ '' zeroSlice (ball (0 : ℂ) 1)) (D_st j o₂ '' zeroSlice (ball (0 : ℂ) 1))) :
    let r₆' := dec.replaceMinusStage6 stage_new
    ∃ (T6' : P1BDirectRerootedSixLevel D H5.U k)
      (htow : T6'.tower = dec.rebuildTower r₆'),
      T6'.L = L_min ∧ T6'.t₀ = t₀' ∧ T6'.R = T6.R ∧
      T6'.innerBoundary = T6.innerBoundary ∧
      HEq T6'.collar T6.collar ∧
      T6'.collar.collarMap = T6.collar.collarMap ∧
      K_extra ⊆ T6'.W ∧
      EqOn T6'.Φ T6.Φ
        (dec.body5Support ∪ L_min ∪ (⋃ jP : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 jP.1).support) ∪ K_extra) ∧
      (∀ x ∈ (dec.body5Support ∪ L_min ∪ (⋃ jP : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 jP.1).support) ∪ K_extra),
        T6'.Φ =ᶠ[𝓝 x] T6.Φ) ∧
      (∀ j : {j : dec.Stage5Idx // dec.isPlus5 j = false}, EqOn T6'.Φ (Φ_new j) (stage_new j).support) ∧
      T6'.baseCarrier ⊆
        T6.Φ '' (dec.body5Support ∪ L_min ∪ ⋃ jP : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 jP.1).support) ∪
          (⋃ j : {j : dec.Stage5Idx // dec.isPlus5 j = false}, V_priv j) ∪ range T6.collar.collarMap ∧
      (∀ i₁ : dec.r₁.Outlet,
        T6'.Φ '' ((p1bStep3_rebuiltDecomp dec r₆').h₁ i₁).support ⊆
          T6.Φ '' (dec.h₁ i₁).support ∪
            ⋃ (j : {j : dec.Stage5Idx // dec.isPlus5 j = false}) (_ : j.1.1 = i₁), V_priv j) ∧
      (∀ (t' : T6'.tower.Terminal),
        (dec.isPlus5 (dec.rebuildTermEquiv r₆'
            (Equiv.cast (congrArg Tower.Terminal htow) t')).1 = true →
          ∃ t : {t : T6.tower.Terminal // dec.isPlusTerminal t = true},
            SameBoundaryGerm (T6'.tower.terminalBoundary t').chart (T6.tower.terminalBoundary t.1).chart ∧
            (T6'.tower.terminalBoundary t').support = (T6.tower.terminalBoundary t.1).support ∧
            T6'.Φ =ᶠ[𝓝ˢ (T6.tower.terminalBoundary t.1).support] T6.Φ ∧
            T6'.D_o t' = T6.D_o t.1 ∧
            T6'.U_mod t' = U_mod' t) ∧
        (∀ hneg : dec.isPlus5 (dec.rebuildTermEquiv r₆'
            (Equiv.cast (congrArg Tower.Terminal htow) t')).1 = false,
          T6'.Φ '' (T6'.tower.terminalBoundary t').support ⊆
            V_priv ⟨(dec.rebuildTermEquiv r₆'
              (Equiv.cast (congrArg Tower.Terminal htow) t')).1, hneg⟩)) := by
  classical
  let NegIdx := {j : dec.Stage5Idx // dec.isPlus5 j = false}
  let PosTerm := {t : T6.tower.Terminal // dec.isPlusTerminal t = true}
  let K_keep_base : Set complexTwoSpace :=
    dec.body5Support ∪ L_min ∪ ⋃ jP : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 jP.1).support
  let K_keep : Set complexTwoSpace := K_keep_base ∪ K_extra
  let r₆' := dec.replaceMinusStage6 stage_new
  have : Finite dec.Stage5Idx := dec.finite_stage5Idx
  have : Finite NegIdx := inferInstance
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ (i₁) : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ (i₁ i₂) : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ (ha₂ i₁).sub i₂
  have ha₄ (i₁ i₂ i₃) : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ (ha₃ i₁ i₂).sub i₃
  have ha₅ (i₁ i₂ i₃ i₄) : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible :=
    dec.eq₅ i₁ i₂ i₃ i₄ ▸ (ha₄ i₁ i₂ i₃).sub i₄
  have ha₆ (j : dec.Stage5Idx) : (Tower.attach (dec.stage6 j) (dec.h₆ j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2)).Admissible :=
    dec.eq₆ j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2 ▸ (ha₅ j.1 j.2.1 j.2.2.1 j.2.2.2.1).sub j.2.2.2.2
  have hr₆'_neg {j : dec.Stage5Idx} (h : dec.isPlus5 j = false) : r₆' j = stage_new ⟨j, h⟩ := dite_eq_left h
  have hr₆'_pos {j : dec.Stage5Idx} (h : ¬ dec.isPlus5 j = false) : r₆' j = dec.stage6 j := dite_eq_right h
  have hplus_germ (j : dec.Stage5Idx) :
      SameBoundaryGerm (dec.stage6 j).surface.attachingBoundary.chart (dec.stage5OutletCircle j).chart := by
    have h := (ha₅ j.1 j.2.1 j.2.2.1 j.2.2.2.1).entry j.2.2.2.2
    rw [dec.eq₆ j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2] at h; exact h
  have htip5 (j : dec.Stage5Idx) : (dec.stage5OutletCircle j).support ⊆ dec.body5Support :=
    ((dec.r₅ j.1 j.2.1 j.2.2.1 j.2.2.2.1).tips j.2.2.2.2).trans
      ((dec.r₅ j.1 j.2.1 j.2.2.1 j.2.2.2.1).nostrict.trans
        (fun _ hx => Or.inr (mem_iUnion.mpr ⟨j.1, mem_iUnion.mpr ⟨j.2.1,
          mem_iUnion.mpr ⟨j.2.2.1, mem_iUnion.mpr ⟨j.2.2.2.1, hx⟩⟩⟩⟩)))
  have hKkeep_base_sub_W : K_keep_base ⊆ T6.W := by
    rintro x ((hb | hL) | hpos)
    · exact T6.base_sub (Or.inl (dec.body5Support_subset hb))
    · exact T6.base_sub (Or.inr (hLmin_sub hL))
    · rcases mem_iUnion.mp hpos with ⟨jP, hjP⟩
      exact T6.base_sub (Or.inl (dec.stage6_subset jP.1 hjP))
  have hKkeep_sub_W : K_keep ⊆ T6.W := union_subset hKkeep_base_sub_W hKextra_sub_W
  have hst6_disj_body5 : ∀ j : dec.Stage5Idx, Disjoint (dec.stage6 j).interiorSupport dec.body5Support :=
    p1bStep3_stage6_disj_body5 dec T6.admissible
  have hst6_pw : Pairwise fun j₁ j₂ : dec.Stage5Idx =>
      Disjoint (dec.stage6 j₁).interiorSupport (dec.stage6 j₂).interiorSupport :=
    p1bStep3_stage6_pw dec T6.admissible
  let T' := dec.rebuildTower r₆'
  have hT'_adm : T'.Admissible := by
    refine dec.rebuildTower_admissible T6.admissible r₆' (fun j => ?_) (fun j => ?_) (fun j₁ j₂ hne => ?_)
    · by_cases h : dec.isPlus5 j = false
      · rw [hr₆'_neg h]; exact hSn_germ ⟨j, h⟩
      · rw [hr₆'_pos h]; exact hplus_germ j
    · by_cases h : dec.isPlus5 j = false
      · rw [hr₆'_neg h]
        exact (hUpriv_disj_keep ⟨j, h⟩).mono (hSn_int_U ⟨j, h⟩)
          (((subset_union_left.trans subset_union_left).trans subset_union_left))
      · rw [hr₆'_pos h]; exact hst6_disj_body5 j
    · dsimp only
      by_cases h1 : dec.isPlus5 j₁ = false <;> by_cases h2 : dec.isPlus5 j₂ = false
      · rw [hr₆'_neg h1, hr₆'_neg h2]
        exact (hUpriv_pw (fun heq => hne (congrArg Subtype.val heq))).mono (hSn_int_U _) (hSn_int_U _)
      · rw [hr₆'_neg h1, hr₆'_pos h2]
        exact (hUpriv_disj_keep ⟨j₁, h1⟩).mono (hSn_int_U _)
          ((((dec.stage6 j₂).nostrict.trans (subset_iUnion (fun jP : {j : dec.Stage5Idx // dec.isPlus5 j = true} =>
            (dec.stage6 jP.1).support) ⟨j₂, Bool.eq_true_of_not_eq_false h2⟩)).trans subset_union_right).trans subset_union_left)
      · rw [hr₆'_pos h1, hr₆'_neg h2]
        exact ((hUpriv_disj_keep ⟨j₂, h2⟩).mono (hSn_int_U _)
          ((((dec.stage6 j₁).nostrict.trans (subset_iUnion (fun jP : {j : dec.Stage5Idx // dec.isPlus5 j = true} =>
            (dec.stage6 jP.1).support) ⟨j₁, Bool.eq_true_of_not_eq_false h1⟩)).trans subset_union_right).trans subset_union_left)).symm
      · rw [hr₆'_pos h1, hr₆'_pos h2]; exact hst6_pw hne
  have hKtot_base_eq : T'.support ∪ L_min = K_keep_base ∪ ⋃ j : NegIdx, (stage_new j).interiorSupport := by
    rw [dec.rebuildTower_support]
    ext x; constructor
    · rintro ((hb | hst) | hL)
      · exact Or.inl (Or.inl (Or.inl hb))
      · rcases mem_iUnion.mp hst with ⟨j, hj⟩
        by_cases h : dec.isPlus5 j = false
        · rw [hr₆'_neg h, (stage_new ⟨j, h⟩).support_eq_union, (hSn_germ ⟨j, h⟩).framedCircle_image_eq] at hj
          rcases hj with hint | hbdy
          · exact Or.inr (mem_iUnion.mpr ⟨⟨j, h⟩, hint⟩)
          · exact Or.inl (Or.inl (Or.inl (htip5 j hbdy)))
        · rw [hr₆'_pos h] at hj
          exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j, Bool.eq_true_of_not_eq_false h⟩, hj⟩))
      · exact Or.inl (Or.inl (Or.inr hL))
    · rintro (((hb | hL) | hpos) | hneg)
      · exact Or.inl (Or.inl hb)
      · exact Or.inr hL
      · rcases mem_iUnion.mp hpos with ⟨jP, hjP⟩
        refine Or.inl (Or.inr (mem_iUnion.mpr ⟨jP.1, ?_⟩))
        rw [hr₆'_pos (by rw [jP.2]; decide)]; exact hjP
      · rcases mem_iUnion.mp hneg with ⟨j, hj⟩
        refine Or.inl (Or.inr (mem_iUnion.mpr ⟨j.1, ?_⟩))
        rw [hr₆'_neg j.2]; exact (stage_new j).nostrict hj
  have hKtot_eq : (T'.support ∪ L_min) ∪ K_extra = K_keep ∪ ⋃ j : NegIdx, (stage_new j).interiorSupport := by
    rw [hKtot_base_eq]; dsimp only [K_keep]; ext x; simp only [mem_union]; tauto
  obtain ⟨W', Φ_glued, chart', hW'_open, hV'_open, hchart'_eq, hΦ_glued_cd, hΦ_glued_bij, hΦ_glued_inj,
      hKtot_sub_W', hΦ_glued_H5, ⟨W_body_s, hW_body_s_open, hKkeep_sub_Wbs, hΦ_glued_eq_body⟩, hΦ_glued_eq_j⟩ :=
    p1bStep3_graft_glue_chart T6 dec hKkeep_sub_W
      ((subset_union_left.trans subset_union_left).trans subset_union_left)
      ((T'.compact_support.union hLmin_cpt).union hKextra_cpt)
      U_priv hUpriv_open hUpriv_disj_keep hUpriv_pw
      V_priv hVpriv_open hVpriv_disj_keep hVpriv_pw
      stage_new W_new Φ_new hWn_open hSn_sub_W hSn_int_U
      hΦn_cd hΦn_inj hΦn_bij hΦn_H5 hΦn_int_V hΦn_germ hSn_germ hKtot_eq
  have hUnew_ex : ∀ j : NegIdx, ∃ U_new : (stage_new j).Outlet → Set complexTwoSpace,
      (∀ o, IsOpen (U_new o)) ∧
      (∀ o, D_st j o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_new o) ∧
      (∀ o, U_new o ⊆ U_priv j) ∧
      (∀ o, Disjoint (U_new o) (stage_new j).support) ∧
      Pairwise (fun o₁ o₂ => Disjoint (U_new o₁) (U_new o₂)) := fun j =>
    p1bStep3_graft_neg_models (stage_new j) (U_priv j) (D_st j) (hUpriv_open j)
      (hDst_dif j) (hDst_germ j) (hDst_in_U j) (hDst_avoid j) (hDst_pw j)
  choose U_new hUnew_open hUnew_disk hUnew_sub_priv hUnew_avoid hUnew_pair using hUnew_ex
  let oldTermOf {j : dec.Stage5Idx} (h : ¬ dec.isPlus5 j = false) (o : (r₆' j).Outlet) : PosTerm :=
    ⟨dec.terminalToSigma.symm ⟨j, outletCastEquiv' (hr₆'_pos h) o⟩, by
      dsimp only [SixLevelTowerDecomp.isPlusTerminal]; rw [Equiv.apply_symm_apply]
      exact Bool.eq_true_of_not_eq_false h⟩
  have holdTerm_germ {j : dec.Stage5Idx} (h : ¬ dec.isPlus5 j = false) (o : (r₆' j).Outlet) :
      SameBoundaryGerm (T6.tower.terminalBoundary (oldTermOf h o).1).chart ((r₆' j).outletCircle o).chart := by
    set o' := outletCastEquiv' (hr₆'_pos h) o
    rw [← outletCircle_outletCastEquiv' (hr₆'_pos h) o,
      show T6.tower.terminalBoundary (oldTermOf h o).1 =
        (dec.h₆ j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2 o').attachingBoundary from
        dec.terminalBoundary_symm j o']
    exact (ha₆ j).entry o'
  let sigOf := dec.rebuildTermEquiv r₆'
  let D_o' : T'.Terminal → ambientSelfMap := fun t' =>
    let s := sigOf t'
    if h : dec.isPlus5 s.1 = false then D_st ⟨s.1, h⟩ (outletCastEquiv' (hr₆'_neg h) s.2)
    else T6.D_o (oldTermOf h s.2).1
  let U_mod_all' : T'.Terminal → Set complexTwoSpace := fun t' =>
    let s := sigOf t'
    if h : dec.isPlus5 s.1 = false then U_new ⟨s.1, h⟩ (outletCastEquiv' (hr₆'_neg h) s.2)
    else U_mod' (oldTermOf h s.2)
  have hBase'_clear : Disjoint (Φ_glued '' T'.interiorSupport) (T6.collar.collarMap '' outerCollarClosedHalf) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hcol
    have hxtot : x ∈ T'.support ∪ L_min := Or.inl hx.1
    rw [hKtot_base_eq] at hxtot
    rcases hxtot with hxkeep | hxneg
    · rw [hΦ_glued_eq_body (hKkeep_sub_Wbs (Or.inl hxkeep))] at hcol
      have hx_in_T6int : x ∈ T6.tower.interiorSupport := by
        refine ⟨?_, by rw [← dec.rebuildTower_attachingBoundary r₆']; exact hx.2⟩
        rcases hxkeep with (hb | hL) | hpos
        · exact dec.body5Support_subset hb
        · have hx1 : x ∈ T'.support := hx.1
          rw [dec.rebuildTower_support] at hx1
          rcases hx1 with hb5 | hst
          · exact dec.body5Support_subset hb5
          · rcases mem_iUnion.mp hst with ⟨j, hj⟩
            by_cases h : dec.isPlus5 j = false
            · rw [hr₆'_neg h, (stage_new ⟨j, h⟩).support_eq_union, (hSn_germ ⟨j, h⟩).framedCircle_image_eq] at hj
              rcases hj with hint | hbdy
              · exact (Set.disjoint_left.mp (hUpriv_disj_keep ⟨j, h⟩) (hSn_int_U _ hint) (Or.inl (Or.inl (Or.inr hL)))).elim
              · exact dec.body5Support_subset (htip5 j hbdy)
            · rw [hr₆'_pos h] at hj; exact dec.stage6_subset j hj
        · rcases mem_iUnion.mp hpos with ⟨jP, hjP⟩; exact dec.stage6_subset jP.1 hjP
      exact Set.disjoint_left.mp T6.base_clear ⟨x, hx_in_T6int, rfl⟩ hcol
    · rcases mem_iUnion.mp hxneg with ⟨j, hxj⟩
      rw [hΦ_glued_eq_j j ((stage_new j).nostrict hxj)] at hcol
      have hcol_rng : Φ_new j x ∈ range T6.collar.collarMap := by
        rcases hcol with ⟨p, -, hp⟩; exact ⟨p, hp⟩
      exact Set.disjoint_left.mp (hVpriv_disj_keep j) (hΦn_int_V j ⟨x, hxj, rfl⟩) (Or.inr hcol_rng)
  have hU'_avoid (t' : T'.Terminal) : Disjoint (U_mod_all' t') (T'.support ∪ L_min) := by
    rw [hKtot_base_eq]
    dsimp only [U_mod_all']; split_ifs with h
    · set j₀ : NegIdx := ⟨(sigOf t').1, h⟩
      set o₀ := outletCastEquiv' (hr₆'_neg h) (sigOf t').2
      refine Disjoint.union_right ((hUpriv_disj_keep j₀).mono (hUnew_sub_priv j₀ o₀) subset_union_left)
        (disjoint_iUnion_right.mpr fun j => ?_)
      by_cases hj : j = j₀
      · subst hj; exact (hUnew_avoid j₀ o₀).mono_right (stage_new j₀).nostrict
      · exact (hUpriv_pw (Ne.symm hj)).mono (hUnew_sub_priv j₀ o₀) (hSn_int_U j)
    · refine Disjoint.union_right ?_ (disjoint_iUnion_right.mpr fun j =>
        (hUpriv_disj_Umod' j (oldTermOf h _)).symm.mono_right (hSn_int_U j))
      refine (T6.model_avoid _).mono (hUmod'_sub _) ?_
      rintro x ((hb | hL) | hpos)
      · exact Or.inl (dec.body5Support_subset hb)
      · exact Or.inr (hLmin_sub hL)
      · rcases mem_iUnion.mp hpos with ⟨jP, hjP⟩
        exact Or.inl (dec.stage6_subset jP.1 hjP)
  have hU'_pair : Pairwise fun t₁ t₂ : T'.Terminal => Disjoint (U_mod_all' t₁) (U_mod_all' t₂) := by
    intro t₁ t₂ hne
    have hsig_ne : sigOf t₁ ≠ sigOf t₂ := sigOf.injective.ne hne
    dsimp only [U_mod_all']
    generalize sigOf t₁ = s₁ at hsig_ne ⊢
    generalize sigOf t₂ = s₂ at hsig_ne ⊢
    rcases s₁ with ⟨j₁, o₁⟩; rcases s₂ with ⟨j₂, o₂⟩
    by_cases h1 : dec.isPlus5 j₁ = false <;> by_cases h2 : dec.isPlus5 j₂ = false
    · simp only [dite_eq_left h1, dite_eq_left h2]
      by_cases hj : j₁ = j₂
      · subst hj
        exact hUnew_pair ⟨j₁, h1⟩ (fun heq => hsig_ne (Sigma.ext rfl
          (heq_of_eq ((outletCastEquiv' (hr₆'_neg h1)).injective heq))))
      · exact (hUpriv_pw (fun heq => hj (congrArg Subtype.val heq))).mono (hUnew_sub_priv _ _) (hUnew_sub_priv _ _)
    · simp only [dite_eq_left h1, dite_eq_right h2]
      exact (hUpriv_disj_Umod' ⟨j₁, h1⟩ (oldTermOf h2 o₂)).mono_left (hUnew_sub_priv _ _)
    · simp only [dite_eq_right h1, dite_eq_left h2]
      exact ((hUpriv_disj_Umod' ⟨j₂, h2⟩ (oldTermOf h1 o₁)).mono_left (hUnew_sub_priv _ _)).symm
    · simp only [dite_eq_right h1, dite_eq_right h2]
      refine (T6.model_pair ?_).mono (hUmod'_sub _) (hUmod'_sub _)
      intro heq
      have hinv := dec.terminalToSigma.symm.injective heq
      have hj : j₁ = j₂ := congrArg Sigma.fst hinv; subst hj
      have ho := eq_of_heq (Sigma.mk.inj hinv).2
      exact hsig_ne (Sigma.ext rfl (heq_of_eq ((outletCastEquiv' (hr₆'_pos h1)).injective ho)))
  let T6' : P1BDirectRerootedSixLevel D H5.U k :=
    { tower := T', admissible := hT'_adm,
      levels := dec.rebuildTower_hasLevels r₆',
      uncapped_nonempty := dec.rebuildTower_uncappedNonempty r₆',
      W := W', Φ := Φ_glued, chart := chart', openW := hW'_open, openV := hV'_open,
      chart_eq := fun z => (congrArg Subtype.val (hchart'_eq z)).symm,
      smooth := hΦ_glued_cd,
      regular := hΦ_glued_bij,
      injective := hΦ_glued_inj,
      L := L_min, compactL := hLmin_cpt, base_sub := subset_union_left.trans hKtot_sub_W',
      image_sub := hΦ_glued_H5,
      innerBoundary := T6.innerBoundary, collar := T6.collar, collar_sub_stage1 := T6.collar_sub_stage1,
      R := T6.R, R_pos := T6.R_pos, t₀ := t₀', t₀_lt := ht₀'_lt,
      product_eq := fun p hlo hhi => by
        rw [dec.rebuildTower_attachingBoundary r₆']
        have hp := hprod_min p hlo hhi
        exact ⟨hp.1, (hΦ_glued_eq_body (hKkeep_sub_Wbs (Or.inl (Or.inl (Or.inr hp.1))))).trans hp.2⟩,
      old_inner_far := T6.old_inner_far, base_clear := hBase'_clear,
      D_o := D_o', U_mod := U_mod_all',
      D_diffeo := fun t' => by
        dsimp only [D_o']
        by_cases h : dec.isPlus5 (sigOf t').1 = false
        · rw [dite_eq_left h]; exact hDst_dif _ _
        · rw [dite_eq_right h]; exact T6.D_diffeo _,
      D_germ := fun t' => by
        rw [dec.rebuildTerm_boundary r₆' t']; dsimp only [D_o', sigOf]
        by_cases h : dec.isPlus5 (dec.rebuildTermEquiv r₆' t').1 = false
        · rw [dite_eq_left h, ← outletCircle_outletCastEquiv' (hr₆'_neg h)]; exact hDst_germ _ _
        · rw [dite_eq_right h]; exact (T6.D_germ _).trans (holdTerm_germ h _),
      model_open := fun t' => by
        dsimp only [U_mod_all']
        by_cases h : dec.isPlus5 (sigOf t').1 = false
        · rw [dite_eq_left h]; exact hUnew_open _ _
        · rw [dite_eq_right h]; exact hUmod'_open _,
      model_disk := fun t' => by
        dsimp only [D_o', U_mod_all']
        by_cases h : dec.isPlus5 (sigOf t').1 = false
        · rw [dite_eq_left h, dite_eq_left h]; exact hUnew_disk _ _
        · rw [dite_eq_right h, dite_eq_right h]; exact hUmod'_disk _,
      model_avoid := hU'_avoid, model_pair := hU'_pair }
  have hT6'_base : T6'.baseCarrier ⊆
      T6.Φ '' K_keep_base ∪ (⋃ j : NegIdx, V_priv j) ∪ range T6.collar.collarMap := by
    rintro m (⟨x, hx, rfl⟩ | hcol)
    · rw [hKtot_base_eq] at hx
      rcases hx with hxkeep | hxneg
      · exact Or.inl (Or.inl ⟨x, hxkeep, (hΦ_glued_eq_body (hKkeep_sub_Wbs (Or.inl hxkeep))).symm⟩)
      · rcases mem_iUnion.mp hxneg with ⟨j, hxj⟩
        refine Or.inl (Or.inr (mem_iUnion.mpr ⟨j, ?_⟩))
        change Φ_glued x ∈ V_priv j
        rw [hΦ_glued_eq_j j ((stage_new j).nostrict hxj)]
        exact hΦn_int_V j ⟨x, hxj, rfl⟩
    · exact Or.inr hcol
  have hh1_sub : ∀ i₁ : dec.r₁.Outlet,
      T6'.Φ '' ((p1bStep3_rebuiltDecomp dec r₆').h₁ i₁).support ⊆
        T6.Φ '' (dec.h₁ i₁).support ∪
          ⋃ (j : NegIdx) (_ : j.1.1 = i₁), V_priv j := by
    intro i₁
    rintro _ ⟨x, hx, rfl⟩
    have hGerm_all : ∀ j : dec.Stage5Idx,
        SameBoundaryGerm (r₆' j).surface.attachingBoundary.chart (dec.stage5OutletCircle j).chart := fun j => by
      by_cases h : dec.isPlus5 j = false
      · rw [hr₆'_neg h]; exact hSn_germ ⟨j, h⟩
      · rw [hr₆'_pos h]; exact hplus_germ j
    have hxh1 := u04A0_rebuilt_h1_support_sub_germ dec T6.admissible r₆' hGerm_all i₁ hx
    rcases hxh1 with hxold | hxint
    · -- `x ∈ (dec.h₁ i₁).support` AND `x ∈ T'.support`
      have hxT' : x ∈ T'.support ∪ L_min := Or.inl (Tower.child_subset _ i₁ hx)
      rw [hKtot_base_eq] at hxT'
      rcases hxT' with hxkeep | hxneg
      · exact Or.inl ⟨x, hxold, (hΦ_glued_eq_body (hKkeep_sub_Wbs (Or.inl hxkeep))).symm⟩
      · rcases mem_iUnion.mp hxneg with ⟨j, hxj⟩
        -- Since `x ∈ (dec.h₁ i₁).support` and `x ∈ (stage_new j).interiorSupport ⊆ U_priv j`, wait:
        -- we can just check if `j.1.1 = i₁`; actually `hxint` handles `r₆'` interior!
        -- Wait: `x ∈ ((p1bStep3_rebuiltDecomp dec r₆').h₁ i₁).support` implies if `x ∈ (stage_new j).interiorSupport`
        -- then `j.1.1 = i₁` because `(stage_new j).interiorSupport ⊆ U_priv j` is disjoint from `body5` and `stage6(j')` for `j' ≠ j`!
        have hj_eq : j.1.1 = i₁ := by
          have hx_in_r : x ∈ ((p1bStep3_rebuiltDecomp dec r₆').h₁ i₁).support := hx
          -- Since `U_priv j` is disjoint from `dec.body5Support`, `x` cannot be in `r₂..r₅` of `h₁ i₁`!
          simp only [p1bStep3_rebuiltDecomp, Tower.support, mem_union, mem_iUnion] at hx_in_r
          rcases hx_in_r with h2 | ⟨i₂, h3 | ⟨i₃, h4 | ⟨i₄, h5 | ⟨i₅, h6⟩⟩⟩⟩
          · have hb5 : x ∈ dec.body5Support := by
              unfold SixLevelTowerDecomp.body5Support
              exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁, h2⟩))))
            exact (Set.disjoint_left.mp (hUpriv_disj_keep j) (hSn_int_U j hxj) (Or.inl (Or.inl (Or.inl hb5)))).elim
          · have hb5 : x ∈ dec.body5Support := by
              unfold SixLevelTowerDecomp.body5Support
              exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁, mem_iUnion.mpr ⟨i₂, h3⟩⟩)))
            exact (Set.disjoint_left.mp (hUpriv_disj_keep j) (hSn_int_U j hxj) (Or.inl (Or.inl (Or.inl hb5)))).elim
          · have hb5 : x ∈ dec.body5Support := by
              unfold SixLevelTowerDecomp.body5Support
              exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁, mem_iUnion.mpr ⟨i₂, mem_iUnion.mpr ⟨i₃, h4⟩⟩⟩))
            exact (Set.disjoint_left.mp (hUpriv_disj_keep j) (hSn_int_U j hxj) (Or.inl (Or.inl (Or.inl hb5)))).elim
          · have hb5 : x ∈ dec.body5Support := by
              unfold SixLevelTowerDecomp.body5Support
              exact Or.inr (mem_iUnion.mpr ⟨i₁, mem_iUnion.mpr ⟨i₂, mem_iUnion.mpr ⟨i₃, mem_iUnion.mpr ⟨i₄, h5⟩⟩⟩⟩)
            exact (Set.disjoint_left.mp (hUpriv_disj_keep j) (hSn_int_U j hxj) (Or.inl (Or.inl (Or.inl hb5)))).elim
          · simp only [Tower.singleStage, Tower.support, mem_union, mem_iUnion] at h6
            let j' : dec.Stage5Idx := ⟨i₁, i₂, i₃, i₄, i₅⟩
            have h6' : x ∈ (r₆' j').support := by
              rcases h6 with h | ⟨o, ho⟩; exact h; exact (r₆' j').nostrict ((r₆' j').tips o ho)
            by_cases hneg' : dec.isPlus5 j' = false
            · rw [hr₆'_neg hneg', (stage_new ⟨j', hneg'⟩).support_eq_union, (hSn_germ ⟨j', hneg'⟩).framedCircle_image_eq] at h6'
              rcases h6' with hint' | hbdy'
              · by_contra hne1
                have hne : j ≠ ⟨j', hneg'⟩ := fun heq => hne1 (congrArg (fun a : NegIdx => a.1.1) heq)
                exact Set.disjoint_left.mp (hUpriv_pw hne) (hSn_int_U j hxj) (hSn_int_U ⟨j', hneg'⟩ hint')
              · exact (Set.disjoint_left.mp (hUpriv_disj_keep j) (hSn_int_U j hxj)
                  (Or.inl (Or.inl (Or.inl (htip5 j' hbdy'))))).elim
            · rw [hr₆'_pos hneg'] at h6'
              exact (Set.disjoint_left.mp (hUpriv_disj_keep j) (hSn_int_U j hxj)
                (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j', Bool.eq_true_of_not_eq_false hneg'⟩, h6'⟩)))).elim
        refine Or.inr (mem_iUnion₂.mpr ⟨j, hj_eq, ?_⟩)
        change Φ_glued x ∈ V_priv j
        rw [hΦ_glued_eq_j j ((stage_new j).nostrict hxj)]
        exact hΦn_int_V j ⟨x, hxj, rfl⟩
    · rcases mem_iUnion.mp hxint with ⟨i₂, hi₂⟩
      rcases mem_iUnion.mp hi₂ with ⟨i₃, hi₃⟩
      rcases mem_iUnion.mp hi₃ with ⟨i₄, hi₄⟩
      rcases mem_iUnion.mp hi₄ with ⟨i₅, hi₅⟩
      let j : dec.Stage5Idx := ⟨i₁, i₂, i₃, i₄, i₅⟩
      by_cases hneg : dec.isPlus5 j = false
      · rw [hr₆'_neg hneg] at hi₅
        refine Or.inr (mem_iUnion₂.mpr ⟨⟨j, hneg⟩, rfl, ?_⟩)
        change Φ_glued x ∈ V_priv ⟨j, hneg⟩
        rw [hΦ_glued_eq_j ⟨j, hneg⟩ ((stage_new ⟨j, hneg⟩).nostrict hi₅)]
        exact hΦn_int_V ⟨j, hneg⟩ ⟨x, hi₅, rfl⟩
      · rw [hr₆'_pos hneg] at hi₅
        have hx_pos : x ∈ (dec.stage6 j).support := (dec.stage6 j).nostrict hi₅
        have hx_h1 : x ∈ (dec.h₁ i₁).support := by
          have h65 : (dec.stage6 j).support ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).support :=
            dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ Tower.stage _
          have h54 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support :=
            dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.child_subset _ i₅
          have h43 : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₃ i₁ i₂ i₃).support :=
            dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ i₄
          have h32 : (dec.h₃ i₁ i₂ i₃).support ⊆ (dec.h₂ i₁ i₂).support :=
            dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃
          have h21 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support :=
            dec.eq₂ i₁ ▸ Tower.child_subset _ i₂
          exact h21 (h32 (h43 (h54 (h65 hx_pos))))
        have hxkeep : x ∈ K_keep := Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j, Bool.eq_true_of_not_eq_false hneg⟩, hx_pos⟩))
        exact Or.inl ⟨x, hx_h1, (hΦ_glued_eq_body (hKkeep_sub_Wbs hxkeep)).symm⟩
  have hT6'_term : ∀ (t' : T'.Terminal),
      (∀ hpos : dec.isPlus5 (dec.rebuildTermEquiv r₆' t').1 = true,
        ∃ t : PosTerm,
          SameBoundaryGerm (T'.terminalBoundary t').chart (T6.tower.terminalBoundary t.1).chart ∧
          (T'.terminalBoundary t').support = (T6.tower.terminalBoundary t.1).support ∧
          Φ_glued =ᶠ[𝓝ˢ (T6.tower.terminalBoundary t.1).support] T6.Φ ∧
          D_o' t' = T6.D_o t.1 ∧
          U_mod_all' t' = U_mod' t) ∧
      (∀ hneg : dec.isPlus5 (dec.rebuildTermEquiv r₆' t').1 = false,
        Φ_glued '' (T'.terminalBoundary t').support ⊆
          V_priv ⟨(dec.rebuildTermEquiv r₆' t').1, hneg⟩) := by
    intro t'
    let s := dec.rebuildTermEquiv r₆' t'
    constructor
    · intro hpos
      have hnot_f : ¬ dec.isPlus5 s.1 = false := by rw [hpos]; decide
      refine ⟨oldTermOf hnot_f s.2, ?_, ?_, ?_, ?_, ?_⟩
      · rw [dec.rebuildTerm_boundary r₆' t']; exact (holdTerm_germ hnot_f s.2).symm
      · rw [dec.rebuildTerm_boundary r₆' t']; exact (holdTerm_germ hnot_f s.2).framedCircle_image_eq.symm
      · refine Filter.eventually_of_mem (hW_body_s_open.mem_nhdsSet.mpr ?_) fun _ hy => hΦ_glued_eq_body hy
        have hsub_st : (T6.tower.terminalBoundary (oldTermOf hnot_f s.2).1).support ⊆ (dec.stage6 s.1).support := by
          rw [(holdTerm_germ hnot_f s.2).framedCircle_image_eq]
          have h1 : (r₆' s.1).outletCircle s.2 = (dec.stage6 s.1).outletCircle (outletCastEquiv' (hr₆'_pos hnot_f) s.2) :=
            (outletCircle_outletCastEquiv' (hr₆'_pos hnot_f) s.2).symm
          rw [h1]; exact ((dec.stage6 s.1).tips _).trans (dec.stage6 s.1).nostrict
        exact ((hsub_st.trans ((subset_iUnion (fun jP : {j : dec.Stage5Idx // dec.isPlus5 j = true} =>
          (dec.stage6 jP.1).support) ⟨s.1, hpos⟩).trans subset_union_right)).trans subset_union_left).trans hKkeep_sub_Wbs
      · dsimp only [D_o', sigOf]; exact dite_eq_right hnot_f
      · dsimp only [U_mod_all', sigOf]; exact dite_eq_right hnot_f
    · intro hneg
      rintro _ ⟨x, hx, rfl⟩
      rw [dec.rebuildTerm_boundary r₆' t'] at hx
      have h1 : (r₆' s.1).outletCircle s.2 = (stage_new ⟨s.1, hneg⟩).outletCircle (outletCastEquiv' (hr₆'_neg hneg) s.2) :=
        (outletCircle_outletCastEquiv' (hr₆'_neg hneg) s.2).symm
      rw [h1] at hx
      have hxint : x ∈ (stage_new ⟨s.1, hneg⟩).interiorSupport := (stage_new ⟨s.1, hneg⟩).tips _ hx
      rw [hΦ_glued_eq_j ⟨s.1, hneg⟩ ((stage_new _).nostrict hxint)]
      exact hΦn_int_V _ ⟨x, hxint, rfl⟩
  refine ⟨T6', rfl, rfl, rfl, rfl, rfl, HEq.rfl, rfl,
    subset_union_right.trans hKtot_sub_W',
    fun _ hx => hΦ_glued_eq_body (hKkeep_sub_Wbs hx),
    fun x hx => Filter.eventually_of_mem (hW_body_s_open.mem_nhds (hKkeep_sub_Wbs hx))
      fun _ hy => hΦ_glued_eq_body hy,
    fun j _ hx => hΦ_glued_eq_j j hx, hT6'_base, hh1_sub, hT6'_term⟩

/-- **Stage-2 Dual Sphere Transport onto Grafted `T6₁` (`p1bStep3_uniEng_transport_stage2DualSphere`)**:
Transports `(F_patch, z_patch, M0, V_seam)` from `(C1.T6 k, S0.dec k)` to grafted `(T6₁, dec₁)`
(without requiring `T6₁.W = T6.W` or `T6₁.Φ = T6.Φ`!), replacing `Δ0` with `Δ0_clean`! -/
def p1bStep3_uniEng_transport_stage2DualSphere
    {k : OG.κ} {T6 T6₁ : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {dec₁ : SixLevelTowerDecomp T6₁.tower}
    (hr1_eq : dec₁.r₁ = dec.r₁)
    (hr2_eq : ∀ i₁ : dec₁.r₁.Outlet, dec₁.r₂ i₁ = dec.r₂ (hr1_eq ▸ i₁))
    (hΦ_r2 : ∀ i₁ : dec₁.r₁.Outlet, EqOn T6₁.Φ T6.Φ (dec.r₂ (hr1_eq ▸ i₁)).surface.image)
    (i₁ : dec₁.r₁.Outlet)
    (SR : P1BStep3Stage2DualSphere T6 dec (hr1_eq ▸ i₁))
    (hMVF_sub_W1 : SR.mvfClosedCarrier ⊆ T6₁.Φ '' T6₁.W)
    (U_diff : Set M)
    (hbase_sub : T6₁.baseCarrier ⊆ T6.baseCarrier ∪ U_diff)
    (hUdiff_disj_SR : Disjoint U_diff SR.closedCarrier)
    (Δ0_clean : SmoothCap4D SR.b_m)
    (hΔ_open_disj_M : Disjoint
      (Δ0_clean.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (SR.M0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}))
    (hΔ_sign : ∀ x y : ClosedD2, x ≠ y → Δ0_clean.disc.core x = Δ0_clean.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D Δ0_clean.disc) (discCoreMap4D Δ0_clean.disc) x.1 y.1 ≠ 0)
    (hΔ_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Δ0_clean.disc.core p.1 = Δ0_clean.disc.core p.2}.Finite)
    (hΔ_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      Δ0_clean.disc.core x = Δ0_clean.disc.core y → Δ0_clean.disc.core x ≠ Δ0_clean.disc.core z)
    (hΔ_bal : discSelfInterSignSum P.orient Δ0_clean.disc = 0)
    (hΔ_obs : Disjoint (range Δ0_clean.disc.framing) OG.obstacleWExt)
    (hΔ_disj_base1 : Disjoint (range Δ0_clean.disc.framing) T6₁.baseCarrier) :
    P1BStep3Stage2DualSphere T6₁ dec₁ i₁ where
  b_F := SR.b_F
  F_patch := SR.F_patch
  z_patch := SR.z_patch
  b_m := SR.b_m
  Δ0 := Δ0_clean
  M0 := SR.M0
  V_seam := SR.V_seam
  x_end := SR.x_end
  r_hit := SR.r_hit
  r_z := SR.r_z
  x_safe := SR.x_safe
  F_inj := SR.F_inj
  F_bij := SR.F_bij
  F_range_sub := subset_union_right.trans hMVF_sub_W1
  F_disj_other_base := by
    refine Set.disjoint_left.mpr fun y hyF ⟨hyB, hyNotR2⟩ => ?_
    rcases hbase_sub hyB with hyOld | hyU
    · refine Set.disjoint_left.mp SR.F_disj_other_base hyF ⟨hyOld, fun hyR2 => hyNotR2 ?_⟩
      rcases hyR2 with ⟨x, hx, rfl⟩
      rw [hr2_eq i₁]
      exact ⟨x, hx, hΦ_r2 i₁ hx⟩
    · exact Set.disjoint_left.mp hUdiff_disj_SR hyU (Or.inr hyF)
  z_cont := SR.z_cont
  z_inj := SR.z_inj
  z_open_img := SR.z_open_img
  z_props := fun x => by
    have hzp := SR.z_props x
    refine ⟨by rw [hr2_eq i₁]; exact hzp.1, ?_⟩
    rw [hr2_eq i₁]
    have hmem : (dec.r₂ (hr1_eq ▸ i₁)).surface.parametrization
        ((dec.r₂ (hr1_eq ▸ i₁)).surface.sites.planeInclusion (SR.z_patch x)) ∈
        (dec.r₂ (hr1_eq ▸ i₁)).surface.image := by
      have hz_src : SR.z_patch x ∈ (dec.r₂ (hr1_eq ▸ i₁)).surface.sites.planeChartSource := by
        rw [HandleSites.planeChartSource, (dec.r₂ (hr1_eq ▸ i₁)).surface.sites.remainingPlane_iff]
        intro p hp hm
        exact (dec.r₂ (hr1_eq ▸ i₁)).surface.sites.remainingPlane_iff.mp hzp.1.2 p hp
          (closedDisk_mem.mpr ((closedDisk_mem.mp hm).trans (by norm_num)))
      have hz_surf : (dec.r₂ (hr1_eq ▸ i₁)).surface.sites.planeInclusion (SR.z_patch x) ∈
          (dec.r₂ (hr1_eq ▸ i₁)).surface.sites.surface :=
        ((dec.r₂ (hr1_eq ▸ i₁)).surface.sites.planeInclusion_mem_surface_iff hz_src).mpr
          (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hzp.1.1).le)
      exact ⟨_, hz_surf, rfl⟩
    exact hzp.2.trans (hΦ_r2 i₁ hmem).symm
  M_clV_sub_W := subset_union_left.trans hMVF_sub_W1
  V_seam_open := SR.V_seam_open
  V_seam_bdy := SR.V_seam_bdy
  V_seam_cpt_cl := SR.V_seam_cpt_cl
  V_seam_cl_obs := SR.V_seam_cl_obs
  M0_inj := SR.M0_inj
  Δ_open_disj_M := hΔ_open_disj_M
  Δ_sign := hΔ_sign
  Δ_fin := hΔ_fin
  Δ_nt := hΔ_nt
  Δ_bal := hΔ_bal
  Δ_obs := hΔ_obs
  Δ_clV_disj_base := Disjoint.union_left hΔ_disj_base1
    (Disjoint.mono_right hbase_sub (Disjoint.union_right
      (SR.Δ_clV_disj_base.mono_left subset_union_right)
      (hUdiff_disj_SR.symm.mono_left (fun _ hx => Or.inl (Or.inr hx)))))
  M_col_disj_base := Disjoint.mono_right hbase_sub (Disjoint.union_right SR.M_col_disj_base
    (hUdiff_disj_SR.symm.mono_left ((image_subset_range _ _).trans
      (fun _ hx => Or.inl (Or.inl (Or.inr hx))))))
  hr_hit := SR.hr_hit
  hr_z := SR.hr_z
  x_end_open := SR.x_end_open
  M_hit_eq := SR.M_hit_eq
  M_hit_transv := SR.M_hit_transv
  M_hit_uniq := SR.M_hit_uniq
  M_base_loc := fun p hp => by
    rcases hbase_sub hp with hyOld | hyU
    · exact SR.M_base_loc p hyOld
    · exact (Set.disjoint_left.mp hUdiff_disj_SR hyU (Or.inl (Or.inl (Or.inr ⟨p, rfl⟩)))).elim
  z_ball_sub := by rw [hr2_eq i₁]; exact SR.z_ball_sub
  z_ball_cover := SR.z_ball_cover
  hx_safe_open := SR.hx_safe_open
  hx_safe_out := SR.hx_safe_out

/-- **Retag `(+)`-Side `SwarmLevel4OutletDisk` Across Grafted `T6₁` (`p1bStep3_uniEng_retag_plus_cap7`)**:
Preserves `.b` and `.disc` definitionally! -/
def p1bStep3_uniEng_retag_plus_cap7
    {orient : SmoothOrientation4D M} {K_obs : Set M}
    {g g' : FramedCircle} {Φ Φ' : complexTwoSpace → M}
    {D_o : ambientSelfMap} {U_mod U_mod' : Set complexTwoSpace}
    (C : SwarmLevel4OutletDisk orient K_obs g Φ D_o U_mod)
    (hGerm : SameBoundaryGerm g'.chart g.chart)
    (hΦ : Φ' =ᶠ[𝓝ˢ g.support] Φ)
    (hU'_open : IsOpen U_mod')
    (hU'_disk : D_o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_mod') :
    SwarmLevel4OutletDisk orient K_obs g' Φ' D_o U_mod' where
  b := C.b
  disc := C.disc
  dp_open := C.dp_open
  transverse := C.transverse
  no_triple := C.no_triple
  balanced := C.balanced
  collar := by
    have h1 : (Φ' ∘ g'.chart) =ᶠ[𝓝ˢ attachingCircle] (Φ' ∘ g.chart) := hGerm.fun_comp Φ'
    have h2 : (Φ' ∘ g.chart) =ᶠ[𝓝ˢ attachingCircle] (Φ ∘ g.chart) := by
      obtain ⟨V, hV_nhd, hV_eq⟩ := Filter.eventually_iff_exists_mem.mp hΦ
      obtain ⟨V', hV'_o, hS_V', hV'_V⟩ := _root_.mem_nhdsSet_iff_exists.mp hV_nhd
      have hpre : g.chart ⁻¹' V' ∈ 𝓝ˢ attachingCircle := by
        rw [mem_nhdsSet_iff_forall]
        intro x hx
        exact (g.diffeoOn.localDiffeoAt x hx).smoothAt.continuousAt.preimage_mem_nhds
          (hV'_o.mem_nhds (hS_V' ⟨x, hx, rfl⟩))
      exact Filter.eventually_of_mem hpre fun w hw => hV_eq _ (hV'_V hw)
    exact (h1.trans h2).trans C.collar
  D_diffeo := C.D_diffeo
  D_germ := C.D_germ.trans hGerm.symm
  model_open := hU'_open
  model_disk := hU'_disk

/-- **Unconditional `collar_L_shrunk₁`, `T6₁_dual_*`, and `F_cont` at `(1, 4)` for Grafted `T6₁`**
(no `T6₁.W = T6.W` or `T6₁.Φ = T6.Φ` hypothesis needed!). -/
theorem p1bStep3_uniEng_grafted_T6_clearances_and_Fcont
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0)
    (T6₁ : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    (dec₁ : ∀ k, SixLevelTowerDecomp (T6₁ k).tower)
    (hL_sub : ∀ k, (T6₁ k).L ⊆ (C1.T6 k).L)
    (hΦ_L : ∀ k, EqOn (T6₁ k).Φ (C1.T6 k).Φ (T6₁ k).L)
    (hCol_eq : ∀ k, (T6₁ k).collar.collarMap = (C1.T6 k).collar.collarMap)
    (hr1_eq : ∀ k, (dec₁ k).r₁ = (S0.dec k).r₁)
    (hΦ_r1 : ∀ k, EqOn (T6₁ k).Φ (C1.T6 k).Φ (S0.dec k).r₁.support)
    (h1_sub : ∀ k (i₁ : (dec₁ k).r₁.Outlet),
      (T6₁ k).Φ '' ((dec₁ k).h₁ i₁).support ⊆
        (C1.T6 k).Φ '' ((S0.dec k).h₁ (hr1_eq k ▸ i₁)).support ∪ P0.U_clean k (hr1_eq k ▸ i₁))
    (hbase_sub : ∀ k, (T6₁ k).baseCarrier ⊆ (C1.T6 k).baseCarrier ∪ ⋃ i₁, P0.U_clean k i₁)
    (hminus_term_sub : ∀ k (t : {t : (T6₁ k).tower.Terminal // (dec₁ k).isPlusTerminal t = false}),
      (T6₁ k).Φ '' ((T6₁ k).tower.terminalBoundary t.1).support ⊆ ⋃ i₁, P0.U_clean k i₁) :
    (∀ k (dec : SixLevelTowerDecomp (T6₁ k).tower) (i₁ : dec.r₁.Outlet),
      Disjoint (range (T6₁ k).collar.collarMap ∪ (T6₁ k).Φ '' (T6₁ k).L)
        ((T6₁ k).Φ '' (dec.h₁ i₁).support)) ∧
    (∀ k l, k ≠ l → Disjoint (range (D.Q.dual k).framing) (T6₁ l).baseCarrier) ∧
    (∀ k, Disjoint (range (D.Q.dual k).framing) (range (T6₁ k).collar.collarMap)) ∧
    (∀ k, Disjoint ((D.Q.dual k).framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range (D.Q.patch k)})
      ((T6₁ k).Φ '' ((T6₁ k).tower.support ∪ (T6₁ k).L))) ∧
    (∀ k (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
      (T6₁ k).tower = Tower.attach r₁ h₁ →
      ∀ i : r₁.Outlet, Disjoint (range (D.Q.dual k).framing) ((T6₁ k).Φ '' (h₁ i).support)) ∧
    ∃ F_cont : ∀ k, {t : (T6₁ k).tower.Terminal // (dec₁ k).isPlusTerminal t = false} → C(ClosedD2, M),
      (∀ k t (z : BoundaryS1), F_cont k t (boundaryS1ToD2 z) =
        (T6₁ k).Φ (((T6₁ k).tower.terminalBoundary t.1).chart (complexToEuc2CLE_A8.symm z.1, 0))) ∧
      (∀ k t, Disjoint (range (F_cont k t)) OG.obstacleWExt) ∧
      (∀ k t, Disjoint (range (F_cont k t))
        ((T6₁ k).Φ '' ((dec₁ k).r₁.support ∪ (T6₁ k).L) ∪ range (T6₁ k).collar.collarMap)) ∧
      (∀ k t l, k ≠ l → Disjoint (range (F_cont k t)) (T6₁ l).baseCarrier) ∧
      (∀ k t, ∀ x ∈ range (F_cont k t),
        P1BStep3MixedChain r ε 1 4 x ((T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
  classical
  have hΦL_sub (k : OG.κ) : (T6₁ k).Φ '' (T6₁ k).L ⊆ (C1.T6 k).Φ '' (C1.T6 k).L := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hL_sub k hx, (hΦ_L k hx).symm⟩
  have hUclean_disj_colL (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) :
      Disjoint (range (T6₁ k).collar.collarMap ∪ (T6₁ k).Φ '' (T6₁ k).L) (P0.U_clean k i₁) := by
    rw [hCol_eq k]
    refine (P0.U_clean_disj_r1_L_col k i₁).symm.mono ?_ subset_closure
    rintro x (hxC | hxL)
    · exact Or.inr hxC
    · exact Or.inl (image_mono subset_union_right (hΦL_sub k hxL))
  have hColShrunk₁ : ∀ k (dec : SixLevelTowerDecomp (T6₁ k).tower) (i₁ : dec.r₁.Outlet),
      Disjoint (range (T6₁ k).collar.collarMap ∪ (T6₁ k).Φ '' (T6₁ k).L)
        ((T6₁ k).Φ '' (dec.h₁ i₁).support) := by
    intro k dec i₁
    obtain ⟨hR, hH⟩ := u04A0_tower_attach_inj (dec.eq₁.symm.trans (dec₁ k).eq₁)
    rw [hH i₁]
    refine Disjoint.mono_right (h1_sub k (hR ▸ i₁)) (Disjoint.union_right ?_ (hUclean_disj_colL k _))
    refine (hCol k (S0.dec k) _).mono_left ?_
    rw [hCol_eq k]
    exact union_subset_union Subset.rfl (hΦL_sub k)
  have hDual_foreign : ∀ k l, k ≠ l → Disjoint (range (D.Q.dual k).framing) (T6₁ l).baseCarrier := fun k l hne =>
    Disjoint.mono_right (hbase_sub l) (Disjoint.union_right (C1.T6_dual_foreign_clear k l hne)
      (disjoint_iUnion_right.mpr fun i₁ => (P0.U_clean_disj_Qdual l i₁ k).symm.mono_right subset_closure))
  have hDual_collar : ∀ k, Disjoint (range (D.Q.dual k).framing) (range (T6₁ k).collar.collarMap) := fun k => by
    rw [hCol_eq k]; exact C1.T6_dual_collar_clear k
  have hDual_outside : ∀ k,
      Disjoint ((D.Q.dual k).framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range (D.Q.patch k)})
        ((T6₁ k).Φ '' ((T6₁ k).tower.support ∪ (T6₁ k).L)) := fun k => by
    refine Set.disjoint_left.mpr fun x hxD hxT => ?_
    have hxB : x ∈ (T6₁ k).baseCarrier := Or.inl hxT
    rcases hbase_sub k hxB with (hxOld | hxCol) | hxU
    · exact Set.disjoint_left.mp (C1.T6_dual_outside_patch_clear k) hxD hxOld
    · exact Set.disjoint_left.mp (C1.T6_dual_collar_clear k) (image_subset_range _ _ hxD) hxCol
    · rcases mem_iUnion.mp hxU with ⟨i₁, hi₁⟩
      exact Set.disjoint_left.mp (P0.U_clean_disj_Qdual k i₁ k) (subset_closure hi₁) (image_subset_range _ _ hxD)
  have hDual_higher : ∀ k (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
      (T6₁ k).tower = Tower.attach r₁ h₁ →
      ∀ i : r₁.Outlet, Disjoint (range (D.Q.dual k).framing) ((T6₁ k).Φ '' (h₁ i).support) := by
    intro k r₁ h₁ hEq i
    obtain ⟨hR, hH⟩ := u04A0_tower_attach_inj (hEq.symm.trans (dec₁ k).eq₁)
    rw [hH i]
    refine Disjoint.mono_right (h1_sub k (hR ▸ i)) (Disjoint.union_right ?_
      ((P0.U_clean_disj_Qdual k _ k).symm.mono_right subset_closure))
    exact C1.T6_dual_higher_clear k (S0.dec k).r₁ (S0.dec k).h₁ (S0.dec k).eq₁ _
  have hFcont_ex : ∀ k (t : {t : (T6₁ k).tower.Terminal // (dec₁ k).isPlusTerminal t = false}),
      ∃ F : C(ClosedD2, M),
        range F ⊆ P0.W_pi1_clean k ∧
        ∀ z : BoundaryS1, F (boundaryS1ToD2 z) =
          (T6₁ k).Φ (((T6₁ k).tower.terminalBoundary t.1).chart (complexToEuc2CLE_A8.symm z.1, 0)) := by
    intro k t
    have hIness_all : InessentialIn (P0.W_pi1_clean k) (⋃ i₁, P0.U_clean k i₁) :=
      routeB_inessentialIn_disjoint_open_iUnion (P0.U_clean_open k)
        (fun i₁ i₁' hne => (P0.U_clean_pw k hne).mono subset_closure subset_closure)
        (P0.U_clean_iness k)
    exact p1bStep3_exists_continuousFill_of_inessential hIness_all
      (iUnion_subset (P0.U_clean_sub_W_pi1 k))
      (T6₁ k).smooth.continuousOn ((T6₁ k).tower.terminalBoundary t.1)
      (((T6₁ k).tower.outlet_subset t.1).trans
        (subset_union_left.trans (T6₁ k).base_sub))
      (hminus_term_sub k t)
  choose F_cont hFcont_W hFcont_bdy using hFcont_ex
  have hr1L_sub (k : OG.κ) :
      (T6₁ k).Φ '' ((dec₁ k).r₁.support ∪ (T6₁ k).L) ∪ range (T6₁ k).collar.collarMap ⊆
        (C1.T6 k).Φ '' ((S0.dec k).r₁.support ∪ (C1.T6 k).L) ∪ range (C1.T6 k).collar.collarMap := by
    rw [hCol_eq k]
    refine union_subset_union ?_ Subset.rfl
    rintro _ ⟨x, hxR | hxL, rfl⟩
    · rw [hr1_eq k] at hxR
      exact ⟨x, Or.inl hxR, (hΦ_r1 k hxR).symm⟩
    · exact ⟨x, Or.inr (hL_sub k hxL), (hΦ_L k hxL).symm⟩
  exact ⟨hColShrunk₁, hDual_foreign, hDual_collar, hDual_outside, hDual_higher,
    F_cont, hFcont_bdy,
    fun k t => (P0.W_pi1_clean_obs k).mono_left (hFcont_W k t),
    fun k t => (P0.W_pi1_clean_disj_r1 k).mono (hFcont_W k t) (hr1L_sub k),
    fun k t l hne => (P0.W_pi1_clean_disj_foreign k l hne).mono (hFcont_W k t)
      ((hbase_sub l).trans (union_subset_union_right _ (iUnion_mono fun _ => subset_closure))),
    fun k t x hx => by rw [hCol_eq k]; exact P0.W_pi1_clean_mixed k x (hFcont_W k t hx)⟩

end Stage6GraftKExtra

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniEng_replace_minus_stage6_with_Kextra
#print axioms Poincare4DModern.Core.p1bStep3_uniEng_transport_stage2DualSphere
#print axioms Poincare4DModern.Core.p1bStep3_uniEng_retag_plus_cap7
#print axioms Poincare4DModern.Core.p1bStep3_uniEng_grafted_T6_clearances_and_Fcont
