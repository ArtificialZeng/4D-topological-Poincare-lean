import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_17_LocalStage12Guard4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_20_GuardedStep0Sphere4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Guarded precontract data with exact raw-sphere retention

The existing Step-0 room assembly returns a merely inhabited packet. To
retain a newly chosen raw-sphere family definitionally, shrink its clean
rooms about the compact negative Stage-2 children and explicitly replace its
sphere fields. The retained pi1 room is unchanged.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section GuardedPrecontractData

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 1800000 in
/-- Assemble Step-0 rooms with the prescribed sphere family retained exactly.
No reduction rule for the prior room-existence theorem is needed. -/
theorem cdxUltra3A_step0_of_Sraw_exact
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (S_raw : ∀ k (i₁ : (S0.dec k).r₁.Outlet), P1BStep3Stage2DualSphere (C1.T6 k) (S0.dec k) i₁)
    (hFor : ∀ k i₁ l, k ≠ l → Disjoint (S_raw k i₁).closedCarrier (C1.T6 l).baseCarrier)
    (hCap7 : ∀ k i₁ l t, Disjoint (S_raw k i₁).mvfClosedCarrier (range (S0.cap7_gp l t).disc.disc.core))
    (hH2 : ∀ k i₁ i₁' i₂, Disjoint (S_raw k i₁).mvfClosedCarrier ((C1.T6 k).Φ '' ((S0.dec k).h₂ i₁' i₂).support))
    (hMix : ∀ k i₁, ∀ x ∈ (S_raw k i₁).closedCarrier,
      P1BStep3MixedChain r ε 1 4 x ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt))
    (hMinus : ∀ k i₁ l j₁ i₂, (S0.dec l).isPlus2 i₂ = false →
      Disjoint (S_raw k i₁).closedCarrier ((C1.T6 l).Φ '' ((S0.dec l).h₂ j₁ i₂).support)) :
    ∃ P0 : P1BStep3Prop181Step0Data C1 S0, P0.S_raw = S_raw := by
  classical
  obtain ⟨old⟩ := routeB_prop181_step0_of_Sraw C1 hCol S0 S_raw hFor hCap7 hH2 hMix hMinus
  let Z : Set M := ⋃ a : Σ l : OG.κ, (S0.dec l).r₁.Outlet, (S_raw a.1 a.2).closedCarrier
  have hZcl : IsClosed Z := by
    have hlf : LocallyFinite (fun a : Σ l : OG.κ, (S0.dec l).r₁.Outlet => (S_raw a.1 a.2).closedCarrier) :=
      p1bStep3_mixedRad_finitePerK_locallyFinite C1.T6 (m_eps := 1) (m_del := 4) (by omega) (by omega)
        (fun l j₁ => (S_raw l j₁).closedCarrier) hMix
    exact hlf.isClosed_iUnion fun a => (S_raw a.1 a.2).isCompact_closedCarrier.isClosed
  let N (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) := {i₂ : ((S0.dec k).r₂ i₁).Outlet // (S0.dec k).isPlus2 i₂ = false}
  let A (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) : Set M :=
    ⋃ i₂ : N k i₁, (C1.T6 k).Φ '' ((S0.dec k).h₂ i₁ i₂.1).support
  have hEach (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) :
      ∃ U : Set M, IsOpen U ∧ A k i₁ ⊆ U ∧ closure U ⊆ old.U_clean k i₁ \ Z := by
    have hAcompact : IsCompact (A k i₁) := by
      have : Finite (N k i₁) := by dsimp [N]; infer_instance
      refine isCompact_iUnion fun i₂ => ((S0.dec k).h₂ i₁ i₂.1).compact_support.image_of_continuousOn ?_
      refine (C1.T6 k).smooth.continuousOn.mono ?_
      have h₁ : ((S0.dec k).h₁ i₁).support ⊆ (C1.T6 k).tower.support :=
        congrArg Tower.support (S0.dec k).eq₁ ▸ Tower.child_subset _ i₁
      have h₂ : ((S0.dec k).h₂ i₁ i₂.1).support ⊆ (C1.T6 k).tower.support :=
        (congrArg Tower.support ((S0.dec k).eq₂ i₁) ▸ Tower.child_subset _ i₂.1).trans h₁
      exact h₂.trans (subset_union_left.trans (C1.T6 k).base_sub)
    have hAold : A k i₁ ⊆ old.U_clean k i₁ :=
      iUnion_subset fun i₂ => old.U_clean_contains_minus k i₁ i₂.1 i₂.2
    have hAZ : Disjoint (A k i₁) Z := by
      refine disjoint_iUnion_left.mpr fun i₂ => disjoint_iUnion_right.mpr fun a => ?_
      exact (hMinus a.1 a.2 k i₁ i₂.1 i₂.2).symm
    obtain ⟨δ,hδ,hThick⟩ := hAcompact.exists_thickening_subset_open
      ((old.U_clean_open k i₁).sdiff hZcl) (subset_sdiff.mpr ⟨hAold,hAZ⟩)
    exact ⟨thickening (δ / 2) (A k i₁), isOpen_thickening,
      self_subset_thickening (half_pos hδ) _,
      (closure_thickening_subset_cthickening _ _).trans
        ((cthickening_subset_thickening' hδ (half_lt_self hδ) _).trans hThick)⟩
  choose U hUo hAU hUcl using hEach
  have hClOld (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) : closure (U k i₁) ⊆ closure (old.U_clean k i₁) :=
    (hUcl k i₁).trans (sdiff_subset.trans subset_closure)
  have hUOld (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) : U k i₁ ⊆ old.U_clean k i₁ :=
    subset_closure.trans ((hUcl k i₁).trans sdiff_subset)
  let result : P1BStep3Prop181Step0Data C1 S0 := {
    old with
    S_raw := S_raw
    S_raw_foreign_base := hFor
    S_raw_MVF_disj_cap7 := hCap7
    S_raw_MVF_disj_h2 := hH2
    S_raw_mixed := hMix
    U_clean := U
    U_clean_open := hUo
    U_clean_cl_sub_H5U := fun k i₁ => (hClOld k i₁).trans (old.U_clean_cl_sub_H5U k i₁)
    U_clean_contains_minus := fun k i₁ i₂ hi₂ =>
      (subset_iUnion (fun i₂ : N k i₁ => (C1.T6 k).Φ '' ((S0.dec k).h₂ i₁ i₂.1).support) ⟨i₂,hi₂⟩).trans (hAU k i₁)
    U_clean_pw := fun k i₁ i₁' hne => (old.U_clean_pw k hne).mono (hClOld k i₁) (hClOld k i₁')
    U_clean_disj_Sraw := fun k i₁ l j₁ => disjoint_left.mpr fun _ hy hS =>
      (hUcl k i₁ hy).2 (mem_iUnion.mpr ⟨⟨l,j₁⟩,hS⟩)
    U_clean_disj_for_cap7 := fun k i₁ l hkl t => (old.U_clean_disj_for_cap7 k i₁ l hkl t).mono_left (hClOld k i₁)
    U_clean_disj_own_plus_cap7 := fun k i₁ t ht => (old.U_clean_disj_own_plus_cap7 k i₁ t ht).mono_left (hClOld k i₁)
    U_clean_disj_r1_L_col := fun k i₁ => (old.U_clean_disj_r1_L_col k i₁).mono_left (hClOld k i₁)
    U_clean_disj_plus_stage6 := fun k i₁ jP => (old.U_clean_disj_plus_stage6 k i₁ jP).mono_left (hClOld k i₁)
    U_clean_disj_Qdual := fun k i₁ l => (old.U_clean_disj_Qdual k i₁ l).mono_left (hClOld k i₁)
    W_pi1_clean_disj_foreign := fun k l hkl => (old.W_pi1_clean_disj_foreign k l hkl).mono_right
      (union_subset_union_right _ (iUnion_mono fun j₁ => hClOld l j₁))
    U_clean_sub_W_pi1 := fun k i₁ => (hUOld k i₁).trans (old.U_clean_sub_W_pi1 k i₁)
    U_clean_iness := fun k i₁ => InessentialIn.restrict (old.U_clean_iness k i₁) Subset.rfl (hUOld k i₁) }
  exact ⟨result,rfl⟩

set_option maxHeartbeats 1800000 in
/-- Fresh Step-0 witnesses whose protected source domain misses every
original negative parent model disk, for the subsequent Stage-6 graft. -/
theorem cdxUltra3A_fresh_guarded_precontractData
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1) :
    ∃ P0 : P1BStep3Prop181Step0Data C1 S0,
      ∀ k j, Disjoint (S0.D_parent k j '' zeroSlice (ball (0 : ℂ) 1))
        (cdxS1_protectedDomain P0 k) := by
  classical
  choose U hUo hU1 hU2 hUcpt hUclW hUclZ hΦUo hPull using cdxUltra3A_guarded_stage12_room S0
  let Z (k : OG.κ) : Set M := ((C1.T6 k).Φ '' U k)ᶜ
  have hSphere (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) :=
    cdxUltra3A_step0_build_guarded_dualSphere C1 hCol S0 k i₁ (Z k) (hΦUo k).isClosed_compl
      (disjoint_left.mpr fun _ hx hy => hx (image_mono (hU1 k) hy))
      (disjoint_left.mpr fun _ hx hy => hx (image_mono (hU2 k i₁) hy))
  choose S_raw hS_room hS_for hS_mvf hS_guard using hSphere
  have hFor (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) (l : OG.κ) (hkl : k ≠ l) :
      Disjoint (S_raw k i₁).closedCarrier (C1.T6 l).baseCarrier :=
    (hS_for k i₁).mono_right (subset_iUnion_of_subset ⟨l, hkl.symm⟩ Subset.rfl)
  have hCap7 (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) (l : OG.κ) (t : (C1.T6 l).tower.Terminal) :
      Disjoint (S_raw k i₁).mvfClosedCarrier (range (S0.cap7_gp l t).disc.disc.core) :=
    (hS_mvf k i₁).mono_right (fun _ hy => Or.inl (mem_iUnion.mpr ⟨⟨l, t⟩, hy⟩))
  have hH2 (k : OG.κ) (i₁ i₁' : (S0.dec k).r₁.Outlet) (i₂ : ((S0.dec k).r₂ i₁').Outlet) :
      Disjoint (S_raw k i₁).mvfClosedCarrier ((C1.T6 k).Φ '' ((S0.dec k).h₂ i₁' i₂).support) :=
    (hS_mvf k i₁).mono_right (fun _ hy => Or.inr (mem_iUnion.mpr ⟨i₁', mem_iUnion.mpr ⟨i₂, hy⟩⟩))
  have hMix (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) : ∀ x ∈ (S_raw k i₁).closedCarrier,
      P1BStep3MixedChain r ε 1 4 x ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt) :=
    fun _ hx => hS_room k i₁ hx
  have hMinus (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) (l : OG.κ) (j₁ : (S0.dec l).r₁.Outlet)
      (i₂ : ((S0.dec l).r₂ j₁).Outlet) (_ : (S0.dec l).isPlus2 i₂ = false) :
      Disjoint (S_raw k i₁).closedCarrier ((C1.T6 l).Φ '' ((S0.dec l).h₂ j₁ i₂).support) := by
    have hh2_base : (C1.T6 l).Φ '' ((S0.dec l).h₂ j₁ i₂).support ⊆ (C1.T6 l).baseCarrier := by
      rintro _ ⟨x, hx, rfl⟩
      exact Or.inl ⟨x, Or.inl (by
        rw [(S0.dec l).eq₁]
        exact Tower.child_subset _ j₁ (by rw [(S0.dec l).eq₂ j₁]; exact Tower.child_subset _ i₂ hx)), rfl⟩
    by_cases hkl : k = l
    · subst l
      rw [Set.disjoint_left]; rintro y (((hΔ | hM) | hV) | hF) hy2
      · exact Set.disjoint_left.mp (S_raw k i₁).Δ_clV_disj_base (Or.inl hΔ) (hh2_base hy2)
      · exact Set.disjoint_left.mp (hH2 k i₁ j₁ i₂) (Or.inl (Or.inl hM)) hy2
      · exact Set.disjoint_left.mp (S_raw k i₁).Δ_clV_disj_base (Or.inr hV) (hh2_base hy2)
      · exact Set.disjoint_left.mp (hH2 k i₁ j₁ i₂) (Or.inr hF) hy2
    · exact (hFor k i₁ l hkl).mono_right hh2_base
  obtain ⟨P0,hEq⟩ := cdxUltra3A_step0_of_Sraw_exact C1 hCol S0 S_raw hFor hCap7 hH2 hMix hMinus
  refine ⟨P0,fun k => cdxUltra3A_source_guard_of_stage12_room S0 P0 k
    (subset_closure.trans (hUclW k)) ((hUclZ k).mono_left subset_closure) ?_⟩
  intro i₁ y hy
  rw [hEq] at hy
  by_contra hn
  exact disjoint_left.mp (hS_guard k i₁) hy hn

end GuardedPrecontractData
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_step0_of_Sraw_exact
#print axioms Poincare4DModern.Core.cdxUltra3A_fresh_guarded_precontractData
