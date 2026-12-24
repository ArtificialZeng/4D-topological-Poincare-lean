import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_04_InitialRooms4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_12_ThinPrecontractData4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_04A2C1_Stage2LiftAndConeRooms4D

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

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}

def cdxUltra3A_Zraw (P0 : P1BStep3Prop181Step0Data C1 S0) : Set M :=
  ⋃ a : Σ k : OG.κ, (S0.dec k).r₁.Outlet, (P0.S_raw a.1 a.2).closedCarrier

lemma cdxUltra3A_Zraw_closed (P0 : P1BStep3Prop181Step0Data C1 S0) :
    IsClosed (cdxUltra3A_Zraw P0) := by
  have : ∀ k : OG.κ, Finite (S0.dec k).r₁.Outlet := fun _ => inferInstance
  exact (p1bStep3_mixedRad_finitePerK_locallyFinite C1.T6
    (I := fun k => (S0.dec k).r₁.Outlet) (m_eps := 1) (m_del := 4)
    (by omega) (by omega) (fun k i => (P0.S_raw k i).closedCarrier)
    (fun k i _ hx => P0.S_raw_mixed k i _ hx)).isClosed_iUnion
    (fun a => (P0.S_raw a.1 a.2).isCompact_closedCarrier.isClosed)

def cdxUltra3A_Krest (h : CdxUltra3AHandleIdx S0) : Set M :=
  uniDual_baseRest (C1.T6 h.1) (S0.dec h.1) h.2.1 h.2.2.1

def cdxUltra3A_minusRoom {P0 : P1BStep3Prop181Step0Data C1 S0}
    (R : CdxUltra3AInitialRooms P0) (h : CdxUltra3AHandleIdx S0) : Set M :=
  R.U_minus h ∩ (cdxUltra3A_Krest h)ᶜ

lemma cdxUltra3A_Zraw_disj_h2 (P0 : P1BStep3Prop181Step0Data C1 S0)
    (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) (i₂ : ((S0.dec k).r₂ i₁).Outlet) :
    Disjoint (cdxUltra3A_Zraw P0) ((C1.T6 k).Φ '' ((S0.dec k).h₂ i₁ i₂).support) := by
  have hbase : (C1.T6 k).Φ '' ((S0.dec k).h₂ i₁ i₂).support ⊆ (C1.T6 k).baseCarrier :=
    (image_mono ((cdxUltra3A_h2_sub_tower (S0.dec k) i₁ i₂).trans subset_union_left)).trans subset_union_left
  apply disjoint_iUnion_left.mpr
  intro a
  by_cases he : a.1 = k
  · rcases a with ⟨l, j⟩
    dsimp at he
    subst l
    let hS := P0.S_raw k j
    have hd := hS.Δ_clV_disj_base.mono (subset_union_left : range hS.Δ0.disc.framing ⊆ _) hbase
    have hm := P0.S_raw_MVF_disj_h2 k j i₁ i₂
    exact (Disjoint.union_left hd hm).mono_left (by
      rintro x (((hx | hx) | hx) | hx)
      · exact Or.inl hx
      · exact Or.inr (Or.inl (Or.inl hx))
      · exact Or.inr (Or.inl (Or.inr hx))
      · exact Or.inr (Or.inr hx))
  · exact (P0.S_raw_foreign_base a.1 a.2 k he).mono_right hbase

structure CdxUltra3AStage2LiftInputs
    (P0 : P1BStep3Prop181Step0Data C1 S0) (R : CdxUltra3AInitialRooms P0) where
  hKrest_cl : ∀ h : CdxUltra3AHandleIdx S0, IsClosed (cdxUltra3A_Krest h)
  hUminus_o : ∀ h : CdxUltra3AHandleIdx S0, IsOpen (cdxUltra3A_minusRoom R h)
  hUminus_sub : ∀ h : CdxUltra3AHandleIdx S0, cdxUltra3A_minusRoom R h ⊆ R.U_room h
  hUminus_h2d : ∀ h : CdxUltra3AHandleIdx S0,
    (C1.T6 h.1).Φ '' ((S0.dec h.1).h₂ h.2.1
      (p1bStep3_dualStage2Outlet (S0.dec h.1) h.2.2.1)).support ⊆ cdxUltra3A_minusRoom R h
  hKtor_disj_tor : ∀ h : CdxUltra3AHandleIdx S0, Disjoint (cdxUltra3A_Krest h)
    ((C1.T6 h.1).Φ '' cdxUltra3A_torusModel (S0.dec h.1) h.2.1 h.2.2.1)
  hKtor_disj_Uminus : ∀ h : CdxUltra3AHandleIdx S0, Disjoint (cdxUltra3A_Krest h) (cdxUltra3A_minusRoom R h)
  hZ_cl : IsClosed (cdxUltra3A_Zraw P0)
  hZ_disj_Uminus : ∀ h : CdxUltra3AHandleIdx S0, Disjoint (cdxUltra3A_Zraw P0) (cdxUltra3A_minusRoom R h)
  hZ_disj_r3 : ∀ h : CdxUltra3AHandleIdx S0, Disjoint (cdxUltra3A_Zraw P0)
    ((C1.T6 h.1).Φ '' ((S0.dec h.1).r₃ h.2.1 h.2.2.1).surface.image)
  hZ_disj_farTor : ∀ h : CdxUltra3AHandleIdx S0, Disjoint (cdxUltra3A_Zraw P0)
    ((C1.T6 h.1).Φ '' (((S0.dec h.1).r₂ h.2.1).surface.chart ''
      ((((S0.dec h.1).r₂ h.2.1).surface.sites.torusInclusion h.2.2.1.1.1.1 ''
        (diskInTorus '' ball (0 : ℂ) (4 / 3))ᶜ) ×ˢ ({(0 : ℂ)} : Set ℂ))))

theorem cdxUltra3A_stage2Lift_inputs
    (hCol : P1BStep3CollarAndLShrunk C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0)
    (R : CdxUltra3AInitialRooms P0)
    (hThin : ∀ k i₁ l j₁, Disjoint (P0.S_raw k i₁).closedCarrier
        (cdxUltra3A_farTori (C1.T6 l) (S0.dec l) j₁)) :
    Nonempty (CdxUltra3AStage2LiftInputs P0 R) := by
  have hrest (h : CdxUltra3AHandleIdx S0) :=
    uniDual_baseRest_props (C1.T6 h.1) (S0.dec h.1) h.2.1 h.2.2.1 (hCol h.1 (S0.dec h.1) h.2.1)
  refine ⟨{
    hKrest_cl := fun h => (hrest h).1
    hUminus_o := fun h => (R.hMinus_open h).inter (hrest h).1.isOpen_compl
    hUminus_sub := fun h => inter_subset_left.trans (R.hMinus_sub h)
    hUminus_h2d := fun h => subset_inter (R.hMinus_h2 h) ((hrest h).2.2.1.symm.subset_compl_right)
    hKtor_disj_tor := fun h => (hrest h).2.1
    hKtor_disj_Uminus := fun h => disjoint_left.mpr fun _ hx hy => hy.2 hx
    hZ_cl := cdxUltra3A_Zraw_closed P0
    hZ_disj_Uminus := fun h => disjoint_iUnion_left.mpr fun a =>
      ((P0.U_clean_disj_Sraw h.1 h.2.1 a.1 a.2).symm.mono_right
        ((inter_subset_left.trans (R.hMinus_clean h)).trans subset_closure))
    hZ_disj_r3 := fun h => (cdxUltra3A_Zraw_disj_h2 P0 h.1 h.2.1 h.2.2.1).mono_right
      (image_mono (((S0.dec h.1).r₃ h.2.1 h.2.2.1).body.trans
        ((S0.dec h.1).eq₃ h.2.1 h.2.2.1 ▸ Tower.stage _)))
    hZ_disj_farTor := fun h => disjoint_iUnion_left.mpr fun a =>
      (hThin a.1 a.2 h.1 h.2.1).mono_right
        (subset_iUnion₂_of_subset h.2.2.1.1.1.1 h.2.2.1.1.1.2 Subset.rfl) }⟩

/-- The full Stage-2 model lift with individually clean cone rooms follows
from the globally prepared initial rooms and normal-thinned spheres. -/
theorem cdxUltra3A_stage2Lift_actual
    {P0 : P1BStep3Prop181Step0Data C1 S0} {R : CdxUltra3AInitialRooms P0}
    (H : CdxUltra3AStage2LiftInputs P0 R) (h : CdxUltra3AHandleIdx S0) :
    Nonempty (UniEngStage2BaseLiftPkg (C1.T6 h.1) (S0.dec h.1) h.2.1 h.2.2.1
      (R.U_room h) (cdxUltra3A_minusRoom R h) (cdxUltra3A_Krest h) (cdxUltra3A_Zraw P0) ∅) :=
  p1bStep3_uniEng_build_stage2_baseLift (C1.T6 h.1) (S0.dec h.1) h.2.1 h.2.2.1
    (R.hRoom_open h) (H.hUminus_o h) (H.hUminus_sub h) (H.hUminus_h2d h)
    ((image_mono subset_union_right).trans (R.hRoom_core h))
    (H.hKrest_cl h) (H.hKtor_disj_tor h) (H.hKtor_disj_Uminus h)
    H.hZ_cl (H.hZ_disj_Uminus h) (H.hZ_disj_farTor h)
    isCompact_empty (empty_subset _) (by simp)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_Zraw_closed
#print axioms Poincare4DModern.Core.cdxUltra3A_Zraw_disj_h2
#print axioms Poincare4DModern.Core.cdxUltra3A_stage2Lift_inputs
#print axioms Poincare4DModern.Core.cdxUltra3A_stage2Lift_actual
