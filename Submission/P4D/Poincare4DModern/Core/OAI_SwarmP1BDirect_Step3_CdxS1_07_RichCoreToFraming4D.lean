import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_06_CloseClearSrawRich4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_04A_Prop181Step0_CleanRooms4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Rich Step 1 clearance: locally finite obstacle and final normal thinning

The entire protected family is closed, even when the tower index is infinite.
Thus only core clearance needs to be proved in the surgery loop; one final
normal thinning achieves the full-framing clearance simultaneously.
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

section RichCore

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

abbrev CdxS1RichPlusTerm :=
  Σ l : OG.κ, {t : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal t = true}

def cdxS1_richCapProtect : Set M :=
  (⋃ l, (P1.T6₁ l).baseCarrier) ∪
    (⋃ a : CdxS1RichPlusTerm P1, range (P1.cap7_pos a.1 a.2).disc.disc.core) ∪
    (⋃ h : P181S3PlusHdl P1.T6₁ P1.dec₁, closure (P1.U_A1 h)) ∪
    (⋃ h : P181S3PlusHdl P1.T6₁ P1.dec₁, range (P1.D_pos3 h).disc.core)

theorem cdxS1_richCap7_core_mixed (a : CdxS1RichPlusTerm P1) :
    ∀ x ∈ range (P1.cap7_pos a.1 a.2).disc.disc.core,
      P1BStep3MixedChain r ε 1 1 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt) := by
  intro x hx
  have heq : range (P1.cap7_pos a.1 a.2).disc.disc.core =
      range (S0.cap7_gp a.1 (P1.ePlusTerm a.1 a.2).1).disc.disc.core := by
    ext y
    simp [P1.hcap7_pos_core a.1 a.2]
  rw [P1.hCol_eq]
  exact routeB_cap7_gp_mixedChain_1_1 S0 a.1 (P1.ePlusTerm a.1 a.2).1 (heq ▸ hx)

theorem cdxS1_richCapProtect_closed :
    IsClosed (cdxS1_richCapProtect P1) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hbase : LocallyFinite (fun l => (P1.T6₁ l).baseCarrier) :=
    p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1)
      (by omega) (by omega) _ fun l _ hx => p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ l) hx
  have hcap : LocallyFinite (fun a : CdxS1RichPlusTerm P1 => range (P1.cap7_pos a.1 a.2).disc.disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 1) (m_del := 1)
      (by omega) (by omega) _ fun l t => cdxS1_richCap7_core_mixed P1 ⟨l, t⟩
  have hroom : LocallyFinite (fun h : P181S3PlusHdl P1.T6₁ P1.dec₁ => closure (P1.U_A1 h)) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1)
      (by omega) (by omega) (fun l p => closure (P1.U_A1 ⟨l,p⟩))
      (fun l p _ hx => p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ l)
        (P1.hWh_sub_H5U ⟨l,p⟩ (P1.hUA1_cl_sub ⟨l,p⟩ hx).1))
  have hdisc : LocallyFinite (fun h : P181S3PlusHdl P1.T6₁ P1.dec₁ => range (P1.D_pos3 h).disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1)
      (by omega) (by omega) (fun l p => range (P1.D_pos3 ⟨l,p⟩).disc.core)
      (fun l p _ hx => p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ l)
        (P1.hWh_sub_H5U ⟨l,p⟩ (P1.hVext_sub_W ⟨l,p⟩
          (P1.hDpos3_sub_Vext ⟨l,p⟩ ((P1.D_pos3 ⟨l,p⟩).disc.range_core_subset hx)))))
  exact (((hbase.isClosed_iUnion fun l => (P1.T6₁ l).isCompact_baseCarrier.isClosed).union
    (hcap.isClosed_iUnion fun a => (isCompact_range (P1.cap7_pos a.1 a.2).disc.disc.core.continuous).isClosed)).union
    (hroom.isClosed_iUnion fun h => (P1.hUA1_cpt h).isClosed)).union
    (hdisc.isClosed_iUnion fun h => (isCompact_range (P1.D_pos3 h).disc.core.continuous).isClosed)

/-- The full attaching framing is already clear of every protected set.
This is stronger than clearance of the attaching circle alone. -/
theorem cdxS1_richCap_bdy_clear (k : OG.κ) (i : (S0.dec k).r₁.Outlet) :
    Disjoint (range (P1.S_raw_thin k i).b_m.map) (cdxS1_richCapProtect P1) := by
  let S := P1.S_raw_thin k i
  have hb_mvf : range S.b_m.map ⊆ S.mvfClosedCarrier :=
    S.V_seam_bdy.trans (subset_closure.trans (subset_union_right.trans subset_union_left))
  have hb_raw : range S.b_m.map ⊆ S.closedCarrier :=
    hb_mvf.trans (cdxS1_mvfSubsetClosedCarrier S)
  have hb_Δ : range S.b_m.map ⊆ range S.Δ0.disc.framing := by
    rintro _ ⟨p, rfl⟩
    exact ⟨p.1, S.Δ0.disc.agrees_boundary p⟩
  rw [disjoint_left]
  intro x hx hZ
  change x ∈ (((⋃ l, (P1.T6₁ l).baseCarrier) ∪
    (⋃ a : CdxS1RichPlusTerm P1, range (P1.cap7_pos a.1 a.2).disc.disc.core)) ∪
    (⋃ h : P181S3PlusHdl P1.T6₁ P1.dec₁, closure (P1.U_A1 h))) ∪
    (⋃ h : P181S3PlusHdl P1.T6₁ P1.dec₁, range (P1.D_pos3 h).disc.core) at hZ
  rcases hZ with ((hB | hC) | hU) | hD
  · obtain ⟨l, hl⟩ := mem_iUnion.mp hB
    exact disjoint_left.mp (cdxS1_rich_rawDelta_disj_base P1 k i l) (hb_Δ hx) hl
  · obtain ⟨a, ha⟩ := mem_iUnion.mp hC
    exact disjoint_left.mp (cdxS1_rich_mvf_disj_cap7 P1 k i a.1 a.2) (hb_mvf hx) ha
  · obtain ⟨h, hh⟩ := mem_iUnion.mp hU
    exact disjoint_left.mp (cdxS1_rich_raw_disj_cleanRoom P1 k i h) (hb_raw hx) hh
  · obtain ⟨h, hh⟩ := mem_iUnion.mp hD
    exact disjoint_left.mp (cdxS1_rich_raw_disj_posDisc P1 k i h) (hb_raw hx) hh

/-- A core-cleared cap with generic, balanced self-intersections and
controlled open framing yields the full clean-cap packet. -/
theorem cdxS1_rich_cleanCap_of_core
    (k : OG.κ) (i : (P1.dec₁ k).r₁.Outlet)
    (C : SmoothCap4D (P1.S_raw_thin k (P1.hr1_eq k ▸ i)).b_m)
    (hCore : Disjoint (range C.disc.core) (cdxS1_richCapProtect P1))
    (hOpenM : Disjoint
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      ((P1.S_raw_thin k (P1.hr1_eq k ▸ i)).M0.disc.framing ''
        {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}))
    (hSign : ∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) x.1 y.1 ≠ 0)
    (hFin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite)
    (hNT : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      C.disc.core x = C.disc.core y → C.disc.core x ≠ C.disc.core z)
    (hBal : discSelfInterSignSum P.orient C.disc = 0)
    (hMix : ∀ x ∈ range C.disc.framing,
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) :
    Nonempty (CdxS1RichCleanCap P1 k i) := by
  classical
  obtain ⟨C', hV, hSub, hOpenSub, hCoreEq, hCmEq, _, _⟩ :=
    p1bStep3_thinNormal_into_open_of_core_and_bdy C (cdxS1_richCapProtect_closed P1).isOpen_compl
      hCore.subset_compl_right (cdxS1_richCap_bdy_clear P1 k _).subset_compl_right
  have hD : Disjoint (range C'.disc.framing) (cdxS1_richCapProtect P1) :=
    disjoint_left.mpr fun _ hx hy => hV hx hy
  have hFin' : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2}.Finite := by
    simpa only [hCoreEq] using hFin
  have heq_cm : discCoreMap4D C'.disc = discCoreMap4D C.disc := funext hCmEq
  refine ⟨{
    cap := C', hOpenM := hOpenM.mono_left hOpenSub
    hSign := by simpa only [heq_cm, hCoreEq] using hSign
    hFin := hFin'
    hNT := by simpa only [hCoreEq] using hNT
    hBal := ?_
    hObs := C'.disc.disjoint_K
    hBase := fun l => disjoint_left.mpr fun x hx hb =>
      disjoint_left.mp hD hx (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨l,hb⟩))))
    hCap7 := fun l t => disjoint_left.mpr fun x hx hc =>
      disjoint_left.mp hD hx (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr
        ⟨(⟨l,t⟩ : CdxS1RichPlusTerm P1),hc⟩))))
    hUA1 := fun h => disjoint_left.mpr fun x hx hu =>
      disjoint_left.mp hD hx (Or.inl (Or.inr (mem_iUnion.mpr ⟨h,hu⟩)))
    hDpos3 := fun h => disjoint_left.mpr fun x hx hd =>
      disjoint_left.mp hD hx (Or.inr (mem_iUnion.mpr ⟨h,hd⟩))
    hMix := fun x hx => hMix x (hSub hx) }⟩
  exact (fab2_selfInterSignSum_eq_of_engine_equiv P.orient hFin hFin'
    (Equiv.subtypeEquivRight fun p => by
      change (p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2) ↔
        (p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2)
      simp only [hCoreEq])
    (fun p => by simp only [heq_cm]; rfl)).symm.trans hBal

/-- If the initial cap *core* misses the retagged cap cores, no
intersection surgery is required. Framing intersections may be present. -/
theorem cdxS1_rich_cleanCap_of_no_core_hits
    (k : OG.κ) (i : (P1.dec₁ k).r₁.Outlet)
    (hNoHit : ∀ l t, Disjoint (range (P1.S_raw_thin k (P1.hr1_eq k ▸ i)).Δ0.disc.core)
      (range (P1.cap7_pos l t).disc.disc.core)) :
    Nonempty (CdxS1RichCleanCap P1 k i) := by
  let j : (S0.dec k).r₁.Outlet := P1.hr1_eq k ▸ i
  let S := P1.S_raw_thin k j
  have hsub : range S.Δ0.disc.framing ⊆ S.closedCarrier :=
    subset_union_left.trans (subset_union_left.trans subset_union_left)
  have hcore : range S.Δ0.disc.core ⊆ S.closedCarrier :=
    S.Δ0.disc.range_core_subset.trans hsub
  refine cdxS1_rich_cleanCap_of_core P1 k i S.Δ0
    ?_ S.Δ_open_disj_M S.Δ_sign S.Δ_fin S.Δ_nt S.Δ_bal ?_
  · rw [disjoint_left]
    intro x hx hz
    change x ∈ (((⋃ l, (P1.T6₁ l).baseCarrier) ∪
      (⋃ a : CdxS1RichPlusTerm P1, range (P1.cap7_pos a.1 a.2).disc.disc.core)) ∪
      (⋃ h : P181S3PlusHdl P1.T6₁ P1.dec₁, closure (P1.U_A1 h))) ∪
      (⋃ h : P181S3PlusHdl P1.T6₁ P1.dec₁, range (P1.D_pos3 h).disc.core) at hz
    rcases hz with ((hB | hC) | hU) | hD
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hB
      exact disjoint_left.mp (cdxS1_rich_rawDelta_disj_base P1 k j l) (S.Δ0.disc.range_core_subset hx) hl
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hC
      exact disjoint_left.mp (hNoHit a.1 a.2) hx ha
    · obtain ⟨h,hh⟩ := mem_iUnion.mp hU
      exact disjoint_left.mp (cdxS1_rich_raw_disj_cleanRoom P1 k j h) (hcore hx) hh
    · obtain ⟨h,hh⟩ := mem_iUnion.mp hD
      exact disjoint_left.mp (cdxS1_rich_raw_disj_posDisc P1 k j h) (hcore hx) hh
  · intro x hx
    rw [P1.hCol_eq]
    exact p1bStep3_mixedChain_mono (by omega) (by omega)
      (P0.S_raw_mixed k j x (P1.hSraw_thin_car k j (hsub hx)))

end RichCore

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_richCap7_core_mixed
#print axioms Poincare4DModern.Core.cdxS1_richCapProtect_closed
#print axioms Poincare4DModern.Core.cdxS1_richCap_bdy_clear
#print axioms Poincare4DModern.Core.cdxS1_rich_cleanCap_of_core
#print axioms Poincare4DModern.Core.cdxS1_rich_cleanCap_of_no_core_hits
