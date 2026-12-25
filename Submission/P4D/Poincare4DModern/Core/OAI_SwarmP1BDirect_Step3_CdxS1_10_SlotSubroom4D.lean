import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_09_RichSlotGuard4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_P181_04_CloseProp181Step34D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_04A2b_ClearHandleGuardBall4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Concrete live-slot subroom for the compiled guard-ball surgery

Unlike the earlier arbitrary-obstacle interface, this factory is only
invoked when the obstacle misses an open room containing a genuine slot.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private p181BaseMinusRegInt p181BaseMinusRegInt_props from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_P181_04_CloseProp181Step34D
open private ft02c2_rem34_sub_chart ft02c2_rem2_sub_rem34 ft02c2_isOpen_rem2 from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_02C2_SurfaceClear4D

section Subroom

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

/-- Splitting needs only an open neighborhood of the actual slot.
The entire original dual environment need not lie inside this neighborhood. -/
theorem cdxS1_slot_split_in_subroom
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet}
    {i₂ : (dec.r₂ i₁).Outlet} {W : Set M}
    {env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W}
    (S : P1BStep3UniDualHandleSlot env)
    {U Z : Set M} (hU : IsOpen U) (hUobs : Disjoint U OG.obstacleWExt)
    (hSU : S.closedCarrier ⊆ U) (hZ : IsClosed Z) (hUZ : Disjoint U Z)
    (N : ℕ) :
    Nonempty (P1BStep3SurfaceDualSpheres P.orient OG.obstacleWExt
      (dec.r₃ i₁ i₂).surface T6.Φ U Z N) := by
  have hS3_base : T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆ T6.baseCarrier := by
    rintro _ ⟨x,hx,rfl⟩
    refine Or.inl ⟨x,Or.inl ?_,rfl⟩
    rw [dec.eq₁]
    refine Tower.child_subset _ i₁ ?_
    rw [dec.eq₂ i₁]
    refine Tower.child_subset _ i₂ ?_
    rw [dec.eq₃ i₁ i₂]
    exact (dec.r₃ i₁ i₂).body.trans (Tower.stage _) hx
  exact p1bStep3_p181_slot_split_surfaceDualSpheres T6 (dec.r₃ i₁ i₂).surface env.hr₃_W
    hU hUobs hZ env.TM.S₂' env.TM.j' env.TM.S_B
    env.TM.hε0 env.TM.hρext0 env.TM.hρext32 env.TM.hΛc0 env.TM.hδB8 env.TM.hδB'4
    env.TM.hlam0 env.TM.hlam1.le env.TM.D_ext env.TM.hDext_r3_to_SB env.TM.hDext_formula
    env.TM.hDext_hits env.TM.hSB_collar_r3 env.TM.huInv_open env.TM.hOff_core
    S.hα_slot S.hρ_slot0 S.hρ_slot32 S.T_slot S.D_slot S.hD_inj S.hD_rng S.hD_fr
    S.hD_open_disj_T S.hT_open_disj_D
    (fun _ hy => ⟨hSU (Or.inl hy),fun hbad => hbad.elim
      (disjoint_left.mp hUZ (hSU (Or.inl hy)))
      (fun hr3 => (S.hT_UZ hy).2 (hS3_base hr3))⟩)
    (fun _ hy => ⟨hSU (Or.inr hy),disjoint_left.mp hUZ (hSU (Or.inr hy))⟩) N

/-- The nonregular part of the base is actually closed; this exact
identity permits open slot neighborhoods without any phantom clearance. -/
theorem cdxS1_base_nonReg_closed
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i : dec.r₁.Outlet) (o : (dec.r₂ i).Outlet)
    (hCol : Disjoint (range T6.collar.collarMap ∪ T6.Φ '' T6.L)
      (T6.Φ '' (dec.h₁ i).support)) :
    IsClosed (T6.baseCarrier \ T6.Φ '' ((dec.r₃ i o).surface.parametrization ''
      (dec.r₃ i o).surface.sites.regularInterior)) := by
  let S := (dec.r₃ i o).surface
  let B := p181BaseMinusRegInt T6 dec i o
  obtain ⟨hBcl,hBcover,hBreg⟩ := p181BaseMinusRegInt_props T6 dec i o hCol
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i) (dec.h₂ i)).Admissible := dec.eq₂ i ▸ ha₁.sub i
  have hs1 (a : dec.r₁.Outlet) : (dec.h₁ a).support ⊆ T6.tower.support :=
    congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ a
  have hs2 (a : (dec.r₂ i).Outlet) : (dec.h₂ i a).support ⊆ T6.tower.support :=
    (dec.eq₂ i ▸ Tower.child_subset (dec.h₂ i) a).trans (hs1 i)
  have hs3 (a : (dec.r₃ i o).Outlet) : (dec.h₃ i o a).support ⊆ T6.tower.support :=
    (dec.eq₃ i o ▸ Tower.child_subset (dec.h₃ i o) a).trans (hs2 o)
  have hr2 : (dec.r₂ i).surface.image ⊆ T6.tower.support :=
    ((dec.r₂ i).body.trans (dec.eq₂ i ▸ Tower.stage _)).trans (hs1 i)
  have hr3 : S.image ⊆ T6.tower.support :=
    ((dec.r₃ i o).body.trans (dec.eq₃ i o ▸ Tower.stage _)).trans (hs2 o)
  have himg : T6.Φ '' T6.tower.support ⊆ T6.baseCarrier :=
    (image_mono subset_union_left).trans subset_union_left
  have hRest : uniDual_baseRest T6 dec i o ⊆ T6.baseCarrier := by
    rintro x ((hL | hC) | ⟨y,hy,rfl⟩)
    · exact Or.inl (image_mono subset_union_right hL)
    · exact Or.inr hC
    · apply himg
      refine ⟨y,?_,rfl⟩
      rcases hy with ((h1 | h2) | h3) | h4
      · exact (congrArg Tower.support dec.eq₁ ▸ Tower.stage dec.h₁) h1
      · obtain ⟨a,_,ha⟩ := mem_iUnion₂.mp h2
        exact hs1 a ha
      · obtain ⟨a,_,ha⟩ := mem_iUnion₂.mp h3
        exact hs2 a ha
      · obtain ⟨a,ha⟩ := mem_iUnion.mp h4
        exact hs3 a ha
  have hBsub : B ⊆ T6.baseCarrier :=
    union_subset (union_subset (union_subset hRest ((image_mono (hs2 _)).trans himg))
      ((image_mono hr2).trans himg))
      ((image_mono ((image_mono (fun _ hx => (S.sites.axisCircles_subset_interior hx).1)).trans hr3)).trans himg)
  have hEq : T6.baseCarrier \ T6.Φ '' (S.parametrization '' S.sites.regularInterior) = B := by
    apply subset_antisymm
    · rintro x ⟨hx,hn⟩
      by_cases hs : x ∈ T6.Φ '' S.image
      · obtain ⟨_,⟨a,ha,rfl⟩,rfl⟩ := hs
        by_cases hax : a ∈ S.sites.axisCircles
        · exact Or.inr ⟨_,⟨a,hax,rfl⟩,rfl⟩
        · have hnint : a ∉ S.sites.interior := fun hi =>
            hn ⟨_,⟨a,⟨hi,hax⟩,rfl⟩,rfl⟩
          have hb : S.parametrization a ∈ S.attachingBoundary.support := by
            by_contra hnb
            have hint : S.parametrization a ∈ S.interiorImage := ⟨⟨a,ha,rfl⟩,hnb⟩
            rw [S.interiorImage_eq_image] at hint
            obtain ⟨a',ha',he⟩ := hint
            exact hnint ((S.embeddingOn_parametrization.injOn ha ha'.1 he.symm) ▸ ha')
          have hg : SameBoundaryGerm S.attachingBoundary.chart ((dec.r₂ i).outletCircle o).chart := by
            have h := ha₂.entry o
            rw [dec.eq₃ i o,Tower.attachingBoundary] at h
            exact h
          have h2 : S.parametrization a ∈ (dec.r₂ i).surface.image :=
            ((dec.r₂ i).surface.outgoingBoundary_subset_interior o.1).trans sdiff_subset
              (hg.framedCircle_image_eq ▸ hb)
          exact Or.inl (Or.inr ⟨_,h2,rfl⟩)
      · exact hBcover ⟨hx,hs⟩
    · intro x hx
      exact ⟨hBsub hx,disjoint_left.mp hBreg hx⟩
  rw [hEq]
  exact hBcl

variable (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
variable (h : P181S3PlusHdl P1.T6₁ P1.dec₁)

theorem cdxS1_rich_grafted_col (hCol : P1BStep3CollarAndLShrunk C1)
    (k : OG.κ) (i : (P1.dec₁ k).r₁.Outlet) :
    Disjoint (range (P1.T6₁ k).collar.collarMap ∪ (P1.T6₁ k).Φ '' (P1.T6₁ k).L)
      ((P1.T6₁ k).Φ '' ((P1.dec₁ k).h₁ i).support) := by
  have hCL_sub : range (P1.T6₁ k).collar.collarMap ∪ (P1.T6₁ k).Φ '' (P1.T6₁ k).L ⊆
      range (C1.T6 k).collar.collarMap ∪ (C1.T6 k).Φ '' (C1.T6 k).L :=
    union_subset (P1.hCol_eq k ▸ subset_union_left) ((P1.hL_img_sub k).trans subset_union_right)
  refine Disjoint.mono hCL_sub (P1.h1_sub k i) (Disjoint.union_right
    (hCol k (S0.dec k) (P1.hr1_eq k ▸ i)) ?_)
  refine (P0.U_clean_disj_r1_L_col k (P1.hr1_eq k ▸ i)).symm.mono ?_ subset_closure
  rintro x (hxC | hxL)
  · exact Or.inr hxC
  · exact Or.inl (image_mono subset_union_right hxL)

/-- A compact slot is contained in a precompact open subroom avoiding
the entire nonregular base plus any genuinely disjoint closed protection. -/
theorem cdxS1_rich_slot_subroom
    (hCol : P1BStep3CollarAndLShrunk C1)
    {Z Ω : Set M} (hZ : IsClosed Z) (hΩ : IsOpen Ω)
    (hDisj : Disjoint (P1.slot_r3 h).closedCarrier Z)
    (hSΩ : (P1.slot_r3 h).closedCarrier ⊆ Ω) :
    ∃ U : Set M, IsOpen U ∧ (P1.slot_r3 h).closedCarrier ⊆ U ∧
      IsCompact (closure U) ∧ closure U ⊆ P1.W_h h ∩ Ω ∧
      Disjoint (closure U) Z ∧
      Disjoint (closure U) ((P1.T6₁ h.1).baseCarrier \
        (P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
          ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.regularInterior)) := by
  let B := (P1.T6₁ h.1).baseCarrier \ (P1.T6₁ h.1).Φ ''
    (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
      ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.regularInterior)
  have hB : IsClosed B := cdxS1_base_nonReg_closed (P1.T6₁ h.1) (P1.dec₁ h.1)
    h.2.1 h.2.2.1 (cdxS1_rich_grafted_col P1 hCol h.1 h.2.1)
  have hSB : Disjoint (P1.slot_r3 h).closedCarrier B :=
    p1bStep3_uniDual_03D2_slot_disj_base_nonReg (P1.slot_r3 h)
  let O := (P1.W_h h ∩ Ω) \ (Z ∪ B)
  have hO : IsOpen O := ((P1.hWh_open h).inter hΩ).sdiff (hZ.union hB)
  have hSO : (P1.slot_r3 h).closedCarrier ⊆ O := fun x hx =>
    ⟨⟨(P1.slot_r3 h).closedCarrier_sub_U hx,hSΩ hx⟩,
      disjoint_left.mp (hDisj.union_right hSB) hx⟩
  obtain ⟨U,hU,hSU,hC,hsub⟩ := routeB_exists_open_closure_subset
    (P1.slot_r3 h).isCompact_closedCarrier hO hSO
  exact ⟨U,hU,hSU,hC,hsub.trans sdiff_subset,
    disjoint_left.mpr fun x hx hz => (hsub hx).2 (Or.inl hz),
    disjoint_left.mpr fun x hx hb => (hsub hx).2 (Or.inr hb)⟩

end Subroom

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_slot_split_in_subroom
#print axioms Poincare4DModern.Core.cdxS1_base_nonReg_closed
#print axioms Poincare4DModern.Core.cdxS1_rich_grafted_col
#print axioms Poincare4DModern.Core.cdxS1_rich_slot_subroom
