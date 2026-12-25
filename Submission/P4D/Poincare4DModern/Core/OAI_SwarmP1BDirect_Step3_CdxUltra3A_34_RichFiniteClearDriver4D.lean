import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_33_RichSlotProtection4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Finite no-cascade driver for rich Piece 3-pre

The remaining local geometric obligation is indexed by a single positive
handle, with the explicit live slot and all exterior duals protected.
This module proves the finite orchestration, control room and final assembly
from that local obligation.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private close3A_locallyFinite_finite_inter_compact from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A3_CloseP3AndAssemblyK2_4D

section RichFiniteDriver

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

def cdxUltra3A_termHandle
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (a : CdxUltra3APlusTerm P1) : CdxUltra3ARichHdl P1 :=
  ⟨a.1, ((P1.dec₁ a.1).terminalToSigma a.2.1).1.1,
    ⟨((P1.dec₁ a.1).terminalToSigma a.2.1).1.2.1, a.2.2⟩⟩

/-- The finite induction state keeps every previously cleared cap and every
unhit cap clear, and protects unused slots until their respective handles
are processed. The full slot itself is not presumed reusable afterwards. -/
def CdxUltra3ARichCapLoopState
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    {k : OG.κ} {i₁ : (S0.dec k).r₁.Outlet}
    (Ω : Set M) (todo : Finset (CdxUltra3ARichHdl P1))
    (C : SmoothCap4D (P1.S_raw_thin k i₁).b_m) : Prop :=
  C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ Ω ∧
  P1BStep2GenericCap P.orient C ∧
  discSelfInterSignSum P.orient C.disc = 0 ∧
  (∀ l, Disjoint (range C.disc.core) (P1.T6₁ l).baseCarrier) ∧
  (∀ h, Disjoint (range C.disc.core) (closure (P1.U_A1 h))) ∧
  (∀ h, Disjoint (range C.disc.core) (range (P1.D_pos3 h).disc.core)) ∧
  (∀ a : CdxUltra3APlusTerm P1, cdxUltra3A_termHandle P1 a ∉ todo →
    Disjoint (range C.disc.core) (range (P1.cap7_pos a.1 a.2).disc.disc.core)) ∧
  (∀ h ∈ todo, Disjoint (range C.disc.core) (P1.slot_r3 h).closedCarrier)

/-- One handle's local core-surgery kernel, with the explicit protected
objects and the exact static induction invariant as its interface. -/
def CdxUltra3ARichOneHandleClear
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) : Prop :=
  ∀ (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet)
    (Ω : Set M) (h : CdxUltra3ARichHdl P1) (todo : Finset (CdxUltra3ARichHdl P1))
    (C : SmoothCap4D (P1.S_raw_thin k i₁).b_m),
    IsOpen Ω → Disjoint Ω OG.obstacleWExt →
    h ∉ todo →
    (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ Ω →
    P1.W_h h ⊆ Ω →
    (∀ a : CdxUltra3APlusTerm P1, cdxUltra3A_termHandle P1 a = h →
      range (P1.cap7_pos a.1 a.2).disc.disc.core ⊆ Ω) →
    CdxUltra3ARichCapLoopState P1 Ω (insert h todo) C →
    ∃ C' : SmoothCap4D (P1.S_raw_thin k i₁).b_m,
      CdxUltra3ARichCapLoopState P1 Ω todo C'

/-- The initial sphere is already generic, including the exclusion of
double points on its attaching boundary. -/
theorem cdxUltra3A_stage2Delta_generic
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet}
    (SR : P1BStep3Stage2DualSphere T6 dec i₁) :
    P1BStep2GenericCap P.orient SR.Δ0 :=
      { dp_open := fun u hu v hv hne hEq => by
          have hcore : SR.Δ0.disc.core ⟨u, hu⟩ = SR.Δ0.disc.core ⟨v, hv⟩ := by
            rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]
          have hnot1 : ∀ a (ha : a ∈ ClosedD2) b (hb : b ∈ ClosedD2), a ≠ b →
              SR.Δ0.disc.core ⟨a, ha⟩ = SR.Δ0.disc.core ⟨b, hb⟩ → ‖a‖ < 1 := by
            intro a ha b hb hab hEq'
            refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp ha) fun ha1 => ?_
            let pa : attachingRegion := ⟨(⟨a, ha⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr ha1⟩
            have hba : SR.Δ0.disc.core ⟨a, ha⟩ = SR.b_m.map pa := SR.Δ0.disc.agrees_boundary pa
            by_cases hb1 : ‖b‖ < 1
            · exact disjoint_left.mp SR.Δ0.open_disj_bdy
                ⟨(⟨b, hb⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hb1, rfl⟩
                ⟨pa, (hEq'.symm.trans hba).symm⟩
            · have hb_eq1 : ‖b‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hb) (not_lt.mp hb1)
              let pb : attachingRegion := ⟨(⟨b, hb⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hb_eq1⟩
              have hpa_pb := SR.b_m.isEmbedding.injective (hba.symm.trans (hEq'.trans (SR.Δ0.disc.agrees_boundary pb)))
              exact hab (congrArg (fun q : attachingRegion => (q.1.1 : Euc2)) hpa_pb)
          exact ⟨hnot1 u hu v hv hne hcore, hnot1 v hv u hu hne.symm hcore.symm⟩
        transverse := fun u hu v hv hne hEq =>
          (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp
            (SR.Δ_sign ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Subtype.val h))
              (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]))
        no_triple := fun u hu v hv w hw h12 h13 => by
          by_contra hnot; push Not at hnot
          exact SR.Δ_nt ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
            (fun h => hnot.1 (congrArg Subtype.val h))
            (fun h => hnot.2.1 (congrArg Subtype.val h))
            (fun h => hnot.2.2 (congrArg Subtype.val h))
            (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])
            (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])
        dp_fin := SR.Δ_fin }

/-- Initial open cap framing misses the entire meridian framing, not only its
open part, by boundary matching and the cap's open-boundary clearance. -/
theorem cdxUltra3A_stage2Delta_disj_M_full
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet}
    (SR : P1BStep3Stage2DualSphere T6 dec i₁) :
    Disjoint (SR.Δ0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (range SR.M0.disc.framing) := by
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hqEq⟩
  by_cases hqo : (q.1 : Euc2) ∈ OpenD2
  · exact disjoint_left.mp SR.Δ_open_disj_M ⟨p, hp, rfl⟩ ⟨q, hqo, hqEq⟩
  · have hq1 : ‖(q.1 : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp fun h => hqo (mem_ball_zero_iff.mpr h))
    let qa : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩
    exact disjoint_left.mp SR.Δ0.open_disj_bdy ⟨p, hp, rfl⟩ ⟨qa, (hqEq.symm.trans (SR.M0.disc.agrees_boundary qa)).symm⟩

set_option maxHeartbeats 2400000 in
/-- Finite orchestration of the single-handle kernel within the exact (4,6)
control region, with no cascade to newly hit handles. -/
theorem cdxUltra3A_richCleanCap_of_oneHandleClear
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hLocal : CdxUltra3ARichOneHandleClear P1)
    (k : OG.κ) (i₁ : (P1.dec₁ k).r₁.Outlet) :
    Nonempty (CdxUltra3ARichCleanCapData P1 k i₁) := by
  let i₁' := P1.hr1_eq k ▸ i₁
  let SR := P1.S_raw_thin k i₁'
  let anchor_k : M := (P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt
  let Ω : Set M := ({x | P1BStep3MixedChain r ε 4 6 x anchor_k} ∩ OG.obstacleWExtᶜ) \ range SR.M0.disc.framing
  have hΩ_open : IsOpen Ω :=
    ((p1bStep3_mixedChain_isOpen_left P.continuous_r (Or.inl (by omega)) anchor_k).inter
      OG.isClosed_obstacleWExt.isOpen_compl).sdiff (isCompact_range SR.M0.disc.framing.continuous).isClosed
  have hΩ_obs : Disjoint Ω OG.obstacleWExt := disjoint_left.mpr fun _ hx hy => hx.1.2 hy
  have hSR_mixed : ∀ x ∈ SR.closedCarrier, P1BStep3MixedChain r ε 1 4 x anchor_k := by
    intro x hx; dsimp only [anchor_k]; rw [P1.hCol_eq k]
    exact P0.S_raw_mixed k i₁' x (P1.hSraw_thin_car k i₁' hx)
  have hΔ_SR : range SR.Δ0.disc.framing ⊆ SR.closedCarrier :=
    subset_union_left.trans (subset_union_left.trans subset_union_left)
  have hM_MVF : range SR.M0.disc.framing ⊆ SR.mvfClosedCarrier := subset_union_left.trans subset_union_left
  have hM_SR : range SR.M0.disc.framing ⊆ SR.closedCarrier :=
    hM_MVF.trans (cdxS1_mvfSubsetClosedCarrier SR)
  have hM_raw_MVF : range SR.M0.disc.framing ⊆ (P0.S_raw k i₁').mvfClosedCarrier :=
    hM_MVF.trans (P1.hSraw_thin_mvf k i₁')
  have hΔ_open_Ω : SR.Δ0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ Ω := by
    intro x hx
    have hxΔ := image_subset_range _ _ hx
    exact ⟨⟨p1bStep3_mixedChain_mono (by omega) (by omega) (hSR_mixed x (hΔ_SR hxΔ)),
      disjoint_left.mp SR.Δ_obs hxΔ⟩, disjoint_left.mp (cdxUltra3A_stage2Delta_disj_M_full SR) hx⟩
  have hLF : LocallyFinite (fun a : CdxUltra3APlusTerm P1 => range (P1.cap7_pos a.1 a.2).disc.disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 1) (m_del := 1) (by omega) (by omega)
      _ (cdxUltra3A_richCap7_mixed P1)
  let hitTerms : Set (CdxUltra3APlusTerm P1) := {a |
      (range (P1.cap7_pos a.1 a.2).disc.disc.core ∩ range SR.Δ0.disc.framing).Nonempty}
  have hHit_fin : hitTerms.Finite :=
    close3A_locallyFinite_finite_inter_compact hLF (isCompact_range SR.Δ0.disc.framing.continuous)
  let hitHdl : Set (CdxUltra3ARichHdl P1) := cdxUltra3A_termHandle P1 '' hitTerms
  have hHdl_fin : hitHdl.Finite := hHit_fin.image _
  let H : Finset (CdxUltra3ARichHdl P1) := hHdl_fin.toFinset
  have hAnchor : ∀ h ∈ H,
      P1BStep3MixedChain r ε 2 5 ((P1.T6₁ h.1).collar.collarMap p1bStep3_t6_anchorCollarPt) anchor_k := by
    intro h hh
    obtain ⟨a, ⟨x, hxC, hxΔ⟩, rfl⟩ := hHdl_fin.mem_toFinset.mp hh
    exact p1bStep3_mixedChain_trans
      (p1bStep3_mixedChain_symm (cdxUltra3A_richCap7_mixed P1 a.1 a.2 x hxC))
      (hSR_mixed x (hΔ_SR hxΔ))
  have hWΩ : ∀ h ∈ H, P1.W_h h ⊆ Ω := by
    intro h hh x hx
    have hxU := P1.hWh_sub_H5U h hx
    exact ⟨⟨p1bStep3_mixedChain_mono (by omega) (by omega)
      (p1bStep3_mixedChain_trans (p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ h.1) hxU) (hAnchor h hh)),
      H5.U_sub_ext h.1 hxU⟩,
      fun hM => disjoint_left.mp (P1.hWh_disj_Sraw h k i₁') hx (hM_SR hM)⟩
  have hH2Ω : ∀ h ∈ H,
      (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ Ω := by
    intro h hh x hx
    have hsub₁ : ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ ((P1.dec₁ h.1).h₁ h.2.1).support :=
      congrArg Tower.support ((P1.dec₁ h.1).eq₂ h.2.1) ▸ Tower.child_subset _ h.2.2.1
    have hsub₂ : ((P1.dec₁ h.1).h₁ h.2.1).support ⊆ (P1.T6₁ h.1).tower.support :=
      congrArg Tower.support ((P1.dec₁ h.1).eq₁) ▸ Tower.child_subset _ h.2.1
    have hxU : x ∈ H5.U h.1 :=
      (P1.T6₁ h.1).image_sub (image_mono ((hsub₁.trans hsub₂).trans (subset_union_left.trans (P1.T6₁ h.1).base_sub)) hx)
    refine ⟨⟨p1bStep3_mixedChain_mono (by omega) (by omega)
      (p1bStep3_mixedChain_trans (p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ h.1) hxU) (hAnchor h hh)),
      H5.U_sub_ext h.1 hxU⟩, ?_⟩
    intro hM
    rcases h with ⟨l,j₁,j₂⟩
    dsimp only at hx
    rw [P1.hPlus_h2_img_eq l j₁ j₂.1 j₂.2] at hx
    by_cases hkl : l = k
    · subst hkl
      exact disjoint_left.mp (P0.S_raw_MVF_disj_h2 l i₁' _ _) (hM_raw_MVF hM) hx
    · apply disjoint_left.mp (P0.S_raw_foreign_base k i₁' l (Ne.symm hkl))
        (cdxS1_mvfSubsetClosedCarrier _ (hM_raw_MVF hM))
      rcases hx with ⟨z,hz,rfl⟩
      have hz₁ : z ∈ ((S0.dec l).h₁ (P1.hr1_eq l ▸ j₁)).support := by
        rw [(S0.dec l).eq₂ (P1.hr1_eq l ▸ j₁)]
        exact Tower.child_subset _ (P1.hr2_eq l j₁ ▸ j₂.1) hz
      have hzT : z ∈ (C1.T6 l).tower.support := by
        rw [(S0.dec l).eq₁]; exact Tower.child_subset _ (P1.hr1_eq l ▸ j₁) hz₁
      exact Or.inl ⟨z, Or.inl hzT, rfl⟩
  have hCapΩ : ∀ h ∈ H, ∀ a : CdxUltra3APlusTerm P1, cdxUltra3A_termHandle P1 a = h →
      range (P1.cap7_pos a.1 a.2).disc.disc.core ⊆ Ω := by
    intro h hh a ha
    subst h
    intro x hx
    refine ⟨⟨p1bStep3_mixedChain_mono (by omega) (by omega)
      (p1bStep3_mixedChain_trans (cdxUltra3A_richCap7_mixed P1 a.1 a.2 x hx) (hAnchor _ hh)),
      disjoint_left.mp ((P1.cap7_pos a.1 a.2).disc.disc.disjoint_K.mono_left
        (P1.cap7_pos a.1 a.2).disc.disc.range_core_subset) hx⟩, ?_⟩
    intro hM
    have hEq : range (P1.cap7_pos a.1 a.2).disc.disc.core =
        range (S0.cap7_gp a.1 (P1.ePlusTerm a.1 a.2).1).disc.disc.core := by
      ext y; simp [P1.hcap7_pos_core]
    exact disjoint_left.mp (P0.S_raw_MVF_disj_cap7 k i₁' a.1 _) (hM_raw_MVF hM) (hEq ▸ hx)
  obtain ⟨hB,hU,hD⟩ := cdxUltra3A_richThin_initial_clear_except_caps P1 k i₁'
  have hInit : CdxUltra3ARichCapLoopState P1 Ω H SR.Δ0 :=
    ⟨hΔ_open_Ω, cdxUltra3A_stage2Delta_generic SR, SR.Δ_bal,
      fun l => (hB l).mono_left SR.Δ0.disc.range_core_subset,
      fun h => (hU h).mono_left SR.Δ0.disc.range_core_subset,
      fun h => (hD h).mono_left SR.Δ0.disc.range_core_subset,
      fun a ha => disjoint_left.mpr fun x hxΔ hxC =>
        ha (hHdl_fin.mem_toFinset.mpr ⟨a, ⟨x,hxC,SR.Δ0.disc.range_core_subset hxΔ⟩,rfl⟩),
      fun h _ => ((cdxUltra3A_richSlot_static P1).1 h k i₁').symm.mono_left
        (SR.Δ0.disc.range_core_subset.trans hΔ_SR)⟩
  have hLoop : ∀ todo : Finset (CdxUltra3ARichHdl P1), todo ⊆ H →
      ∀ C : SmoothCap4D SR.b_m, CdxUltra3ARichCapLoopState P1 Ω todo C →
      ∃ C' : SmoothCap4D SR.b_m, CdxUltra3ARichCapLoopState P1 Ω ∅ C' := by
    intro todo
    induction todo using Finset.induction_on with
    | empty => intro _ C hC; exact ⟨C,hC⟩
    | @insert h todo hnot ih =>
      intro hSub C hC
      have hh : h ∈ H := hSub (Finset.mem_insert_self _ _)
      obtain ⟨C', hC'⟩ := hLocal k i₁' Ω h todo C hΩ_open hΩ_obs hnot
        (hH2Ω h hh) (hWΩ h hh) (hCapΩ h hh) hC
      exact ih (fun x hx => hSub (Finset.mem_insert_of_mem hx)) C' hC'
  obtain ⟨C_fin, hFinOpen,hFinGen,hFinBal,hFinB,hFinUA,hFinD,hFinCap,_⟩ := hLoop H Subset.rfl SR.Δ0 hInit
  have hClear : Disjoint (range C_fin.disc.core) (cdxUltra3A_richClearObstacle P1) :=
    (((disjoint_iUnion_right.mpr hFinB).union_right
      (disjoint_iUnion_right.mpr fun a => hFinCap a (Finset.notMem_empty _))).union_right
      (disjoint_iUnion_right.mpr hFinUA)).union_right (disjoint_iUnion_right.mpr hFinD)
  exact cdxUltra3A_richCleanCap_of_core P1 k i₁ C_fin hFinGen hFinBal hClear
    (fun x hx => ⟨(hFinOpen hx).1.1, (hFinOpen hx).2⟩)

/-- The one-handle core-surgery kernel is sufficient for all of rich
Piece 3-pre on the given Piece 1 data. -/
theorem cdxUltra3A_richClear_of_oneHandleClear
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hLocal : CdxUltra3ARichOneHandleClear P1) :
    ∃ S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁,
      (∀ k i₁ l, k ≠ l → Disjoint (S_clean k i₁).closedCarrier (P1.T6₁ l).baseCarrier) ∧
      (∀ k i₁ l t, Disjoint (S_clean k i₁).closedCarrier (range (P1.cap7_pos l t).disc.disc.core)) ∧
      (∀ k i₁ h, Disjoint (S_clean k i₁).closedCarrier (closure (P1.U_A1 h))) ∧
      (∀ k i₁ h, Disjoint (S_clean k i₁).closedCarrier (range (P1.D_pos3 h).disc.core)) ∧
      (∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
        P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) :=
  cdxUltra3A_richClear_of_capData P1 (fun k i₁ =>
    Classical.choice (cdxUltra3A_richCleanCap_of_oneHandleClear P1 hLocal k i₁))

end RichFiniteDriver
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_stage2Delta_generic
#print axioms Poincare4DModern.Core.cdxUltra3A_stage2Delta_disj_M_full
#print axioms Poincare4DModern.Core.cdxUltra3A_richCleanCap_of_oneHandleClear
#print axioms Poincare4DModern.Core.cdxUltra3A_richClear_of_oneHandleClear
