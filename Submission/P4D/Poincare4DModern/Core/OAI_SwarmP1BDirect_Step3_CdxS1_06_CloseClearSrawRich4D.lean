import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S1_01_RichStep1Assembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_01_ProtectedStage2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Rich Step 1 clearance: final cap-to-sphere transport

The internal meridian, seam and planar patch of the normal-thinned sphere
are retained. Only its complementary cap must be replaced. This file
separates the cap surgery from the exact rich clearance output and shows
that all the additional protection fields follow after cap clearance.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section RichClear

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

variable (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)

theorem cdxS1_rich_raw_disj_cleanRoom (k : OG.κ) (i : (S0.dec k).r₁.Outlet)
    (h : P181S3PlusHdl P1.T6₁ P1.dec₁) :
    Disjoint (P1.S_raw_thin k i).closedCarrier (closure (P1.U_A1 h)) :=
  (P1.hWh_disj_Sraw h k i).symm.mono_right
    ((P1.hUA1_cl_sub h).trans sdiff_subset)

theorem cdxS1_rich_raw_disj_posDisc (k : OG.κ) (i : (S0.dec k).r₁.Outlet)
    (h : P181S3PlusHdl P1.T6₁ P1.dec₁) :
    Disjoint (P1.S_raw_thin k i).closedCarrier (range (P1.D_pos3 h).disc.core) :=
  (P1.hWh_disj_Sraw h k i).symm.mono_right
    ((P1.D_pos3 h).disc.range_core_subset.trans
      ((P1.hDpos3_sub_Vext h).trans (P1.hVext_sub_W h)))

theorem cdxS1_rich_raw_disj_slot (k : OG.κ) (i : (S0.dec k).r₁.Outlet)
    (h : P181S3PlusHdl P1.T6₁ P1.dec₁) :
    Disjoint (P1.S_raw_thin k i).closedCarrier (P1.slot_r3 h).closedCarrier :=
  (P1.hWh_disj_Sraw h k i).symm.mono_right (P1.slot_r3 h).closedCarrier_sub_U

theorem cdxS1_rich_mvf_disj_cap7 (k : OG.κ) (i : (S0.dec k).r₁.Outlet)
    (l : OG.κ) (t : {t : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal t = true}) :
    Disjoint (P1.S_raw_thin k i).mvfClosedCarrier (range (P1.cap7_pos l t).disc.disc.core) := by
  have heq : range (P1.cap7_pos l t).disc.disc.core =
      range (S0.cap7_gp l (P1.ePlusTerm l t).1).disc.disc.core := by
    ext y
    simp [P1.hcap7_pos_core l t]
  rw [heq]
  exact (P0.S_raw_MVF_disj_cap7 k i l (P1.ePlusTerm l t).1).mono_left
    (P1.hSraw_thin_mvf k i)

theorem cdxS1_rich_raw_disj_foreign (k : OG.κ) (i : (S0.dec k).r₁.Outlet)
    (l : OG.κ) (hne : k ≠ l) :
    Disjoint (P1.S_raw_thin k i).closedCarrier (P1.T6₁ l).baseCarrier :=
  Disjoint.mono (P1.hSraw_thin_car k i) (P1.hbase_sub l) <|
    Disjoint.union_right (P0.S_raw_foreign_base k i l hne)
      (disjoint_iUnion_right.mpr fun j =>
        (P0.U_clean_disj_Sraw l j k i).symm.mono_right subset_closure)

theorem cdxS1_rich_rawDelta_disj_base (k : OG.κ) (i : (S0.dec k).r₁.Outlet)
    (l : OG.κ) :
    Disjoint (range (P1.S_raw_thin k i).Δ0.disc.framing) (P1.T6₁ l).baseCarrier := by
  let SR := P1.S_raw_thin k i
  have hsub : range SR.Δ0.disc.framing ⊆ SR.closedCarrier :=
    subset_union_left.trans (subset_union_left.trans subset_union_left)
  by_cases h : k = l
  · subst l
    refine Disjoint.mono_right (P1.hbase_sub k) (Disjoint.union_right
      (SR.Δ_clV_disj_base.mono_left subset_union_left) (disjoint_iUnion_right.mpr fun j => ?_))
    exact (P0.U_clean_disj_Sraw k j k i).symm.mono
      (hsub.trans (P1.hSraw_thin_car k i)) subset_closure
  · exact (cdxS1_rich_raw_disj_foreign P1 k i l h).mono_left hsub

/-- Replacement cap with all exact clearance and balance conditions.
No arbitrary obstacle factory is used in this interface. -/
structure CdxS1RichCleanCap (k : OG.κ) (i : (P1.dec₁ k).r₁.Outlet) where
  cap : SmoothCap4D (P1.S_raw_thin k (P1.hr1_eq k ▸ i)).b_m
  hOpenM : Disjoint
    (cap.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    ((P1.S_raw_thin k (P1.hr1_eq k ▸ i)).M0.disc.framing ''
      {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
  hSign : ∀ x y : ClosedD2, x ≠ y → cap.disc.core x = cap.disc.core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D cap.disc) (discCoreMap4D cap.disc) x.1 y.1 ≠ 0
  hFin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ cap.disc.core p.1 = cap.disc.core p.2}.Finite
  hNT : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
    cap.disc.core x = cap.disc.core y → cap.disc.core x ≠ cap.disc.core z
  hBal : discSelfInterSignSum P.orient cap.disc = 0
  hObs : Disjoint (range cap.disc.framing) OG.obstacleWExt
  hBase : ∀ l, Disjoint (range cap.disc.framing) (P1.T6₁ l).baseCarrier
  hCap7 : ∀ l t, Disjoint (range cap.disc.framing) (range (P1.cap7_pos l t).disc.disc.core)
  hUA1 : ∀ h, Disjoint (range cap.disc.framing) (closure (P1.U_A1 h))
  hDpos3 : ∀ h, Disjoint (range cap.disc.framing) (range (P1.D_pos3 h).disc.core)
  hMix : ∀ x ∈ range cap.disc.framing,
    P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)

def cdxS1_richTransport (k : OG.κ) (i : (P1.dec₁ k).r₁.Outlet)
    (C : CdxS1RichCleanCap P1 k i) :
    P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i :=
  p1bStep3_uniEng_transport_stage2DualSphere (P1.hr1_eq k) (P1.hr2_eq k)
    (fun j => (P1.hΦ_eqOn_r1r2 k).mono (fun _ hx =>
      Or.inr (mem_iUnion.mpr ⟨P1.hr1_eq k ▸ j, hx⟩))) i
    (P1.S_raw_thin k (P1.hr1_eq k ▸ i))
    (by
      intro x hx
      rcases hx with (hM | hV) | hF
      · exact P1.hSraw_thin_in_W k _ (Or.inl (Or.inr hM))
      · exact P1.hSraw_thin_in_W k _ (Or.inr hV)
      · exact P1.hSraw_thin_in_W k _ (Or.inl (Or.inl hF)))
    (⋃ j, P0.U_clean k j) (P1.hbase_sub k)
    (disjoint_iUnion_left.mpr fun j =>
      (P0.U_clean_disj_Sraw k j k _).mono subset_closure (P1.hSraw_thin_car k _))
    C.cap C.hOpenM C.hSign C.hFin C.hNT C.hBal C.hObs (C.hBase k)

theorem cdxS1_richTransport_carrier (k : OG.κ) (i : (P1.dec₁ k).r₁.Outlet)
    (C : CdxS1RichCleanCap P1 k i) :
    (cdxS1_richTransport P1 k i C).closedCarrier =
      range C.cap.disc.framing ∪ (P1.S_raw_thin k (P1.hr1_eq k ▸ i)).mvfClosedCarrier := by
  dsimp [cdxS1_richTransport, p1bStep3_uniEng_transport_stage2DualSphere,
    P1BStep3Stage2DualSphere.closedCarrier, P1BStep3Stage2DualSphere.mvfClosedCarrier]
  rw [union_assoc, union_assoc, union_assoc]

/-- Cap-to-sphere assembly for the exact conclusion of rich P3.
The only remaining constructor is the complementary cap family. -/
theorem cdxS1_rich_clear_of_caps
    (C : ∀ k i, CdxS1RichCleanCap P1 k i) :
    ∃ S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁,
      (∀ k i₁ l, k ≠ l → Disjoint (S_clean k i₁).closedCarrier (P1.T6₁ l).baseCarrier) ∧
      (∀ k i₁ l t, Disjoint (S_clean k i₁).closedCarrier (range (P1.cap7_pos l t).disc.disc.core)) ∧
      (∀ k i₁ h, Disjoint (S_clean k i₁).closedCarrier (closure (P1.U_A1 h))) ∧
      (∀ k i₁ h, Disjoint (S_clean k i₁).closedCarrier (range (P1.D_pos3 h).disc.core)) ∧
      (∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
        P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
  refine ⟨fun k i => cdxS1_richTransport P1 k i (C k i), ?_, ?_, ?_, ?_, ?_⟩
  · intro k i l hne
    rw [cdxS1_richTransport_carrier]
    exact (C k i).hBase l |>.union_left
      ((cdxS1_rich_raw_disj_foreign P1 k _ l hne).mono_left (cdxS1_mvfSubsetClosedCarrier _))
  · intro k i l t
    rw [cdxS1_richTransport_carrier]
    exact (C k i).hCap7 l t |>.union_left (cdxS1_rich_mvf_disj_cap7 P1 k _ l t)
  · intro k i h
    rw [cdxS1_richTransport_carrier]
    exact (C k i).hUA1 h |>.union_left
      ((cdxS1_rich_raw_disj_cleanRoom P1 k _ h).mono_left (cdxS1_mvfSubsetClosedCarrier _))
  · intro k i h
    rw [cdxS1_richTransport_carrier]
    exact (C k i).hDpos3 h |>.union_left
      ((cdxS1_rich_raw_disj_posDisc P1 k _ h).mono_left (cdxS1_mvfSubsetClosedCarrier _))
  · intro k i x hx
    rw [cdxS1_richTransport_carrier] at hx
    rcases hx with hC | hS
    · exact (C k i).hMix x hC
    · rw [P1.hCol_eq k]
      exact p1bStep3_mixedChain_mono (by omega) (by omega)
        (P0.S_raw_mixed k _ x (P1.hSraw_thin_car k _
          (cdxS1_mvfSubsetClosedCarrier _ hS)))

/-- In the zero-hit case no surgery is required, even with the extra rich
protections. This is a genuine specialization of the exact P3 conclusion. -/
theorem cdxS1_rich_cleanCap_of_no_hits
    (k : OG.κ) (i : (P1.dec₁ k).r₁.Outlet)
    (hNoHit : ∀ l t, Disjoint (range (P1.S_raw_thin k (P1.hr1_eq k ▸ i)).Δ0.disc.framing)
      (range (P1.cap7_pos l t).disc.disc.core)) :
    Nonempty (CdxS1RichCleanCap P1 k i) := by
  let j : (S0.dec k).r₁.Outlet := P1.hr1_eq k ▸ i
  let SR := P1.S_raw_thin k j
  have hsub : range SR.Δ0.disc.framing ⊆ SR.closedCarrier :=
    subset_union_left.trans (subset_union_left.trans subset_union_left)
  refine ⟨{
    cap := SR.Δ0, hOpenM := SR.Δ_open_disj_M, hSign := SR.Δ_sign
    hFin := SR.Δ_fin, hNT := SR.Δ_nt, hBal := SR.Δ_bal, hObs := SR.Δ_obs
    hBase := cdxS1_rich_rawDelta_disj_base P1 k j
    hCap7 := hNoHit
    hUA1 := fun h => (cdxS1_rich_raw_disj_cleanRoom P1 k j h).mono_left hsub
    hDpos3 := fun h => (cdxS1_rich_raw_disj_posDisc P1 k j h).mono_left hsub
    hMix := fun x hx => by
      rw [P1.hCol_eq k]
      exact p1bStep3_mixedChain_mono (by omega) (by omega)
        (P0.S_raw_mixed k j x (P1.hSraw_thin_car k j (hsub hx))) }⟩

end RichClear

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_rich_raw_disj_cleanRoom
#print axioms Poincare4DModern.Core.cdxS1_rich_raw_disj_posDisc
#print axioms Poincare4DModern.Core.cdxS1_rich_raw_disj_slot
#print axioms Poincare4DModern.Core.cdxS1_rich_mvf_disj_cap7
#print axioms Poincare4DModern.Core.cdxS1_rich_raw_disj_foreign
#print axioms Poincare4DModern.Core.cdxS1_rich_rawDelta_disj_base
#print axioms Poincare4DModern.Core.cdxS1_richTransport_carrier
#print axioms Poincare4DModern.Core.cdxS1_rich_clear_of_caps
#print axioms Poincare4DModern.Core.cdxS1_rich_cleanCap_of_no_hits
