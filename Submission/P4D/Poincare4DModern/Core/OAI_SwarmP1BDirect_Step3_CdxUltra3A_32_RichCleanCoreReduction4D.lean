import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_31_RichStage2Assembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A2_ClearOneCap7Pos4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Core-only reduction for Piece 3-pre

The union of all forbidden carriers is closed, by controlled local finiteness.
Once the immersed cap core is cleared of that union, normal thinning supplies
full framing clearance without changing its core or intersection invariants.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section RichCleanCoreReduction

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

abbrev CdxUltra3APlusTerm (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) :=
  Σ k : OG.κ, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}

def cdxUltra3A_richClearObstacle (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) : Set M :=
  (⋃ l, (P1.T6₁ l).baseCarrier) ∪
  (⋃ a : CdxUltra3APlusTerm P1, range (P1.cap7_pos a.1 a.2).disc.disc.core) ∪
  (⋃ h, closure (P1.U_A1 h)) ∪
  (⋃ h, range (P1.D_pos3 h).disc.core)

theorem cdxUltra3A_richCap7_mixed
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (l : OG.κ) (t : {t : (P1.T6₁ l).tower.Terminal // (P1.dec₁ l).isPlusTerminal t = true})
    (x : M) (hx : x ∈ range (P1.cap7_pos l t).disc.disc.core) :
      P1BStep3MixedChain r ε 1 1 x ((P1.T6₁ l).collar.collarMap p1bStep3_t6_anchorCollarPt) := by
  let z1 : BoundaryS1 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp⟩
  let y_bdy : M := (P1.cap7_pos l t).disc.disc.core (boundaryS1ToD2 z1)
  have hx_fr : x ∈ range (S0.cap7_gp l (P1.ePlusTerm l t).1).disc.disc.framing :=
    P1.hcap7_pos_fr l t ▸ (P1.cap7_pos l t).disc.disc.range_core_subset hx
  have hyb_fr : y_bdy ∈ range (S0.cap7_gp l (P1.ePlusTerm l t).1).disc.disc.framing :=
    P1.hcap7_pos_fr l t ▸ (P1.cap7_pos l t).disc.disc.range_core_subset (mem_range_self _)
  have hyb_U : y_bdy ∈ H5.U l := by
    have hmem : y_bdy ∈ (P1.T6₁ l).Φ '' ((P1.T6₁ l).tower.terminalBoundary t.1).support := by
      rw [← p1bStep3_outletDisk_core_bdy_eq (P1.cap7_pos l t)]
      exact ⟨boundaryS1ToD2 z1, by simp [boundaryS1ToD2, z1, EuclideanSpace.norm_eq], rfl⟩
    rcases hmem with ⟨z, hz, hzEq⟩
    rw [← hzEq]
    exact (P1.T6₁ l).image_sub ⟨z, (P1.T6₁ l).base_sub (Or.inl ((P1.T6₁ l).tower.outlet_subset t.1 hz)), rfl⟩
  exact p1bStep3_mixedChain_trans
    (p1bStep3_mixedChain_singleEps
      (S0.cap7_small l (P1.ePlusTerm l t).1 x hx_fr y_bdy hyb_fr)
      (S0.cap7_small l (P1.ePlusTerm l t).1 y_bdy hyb_fr x hx_fr))
    (p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ l) hyb_U)

theorem cdxUltra3A_richClearObstacle_closed
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) :
    IsClosed (cdxUltra3A_richClearObstacle P1) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hBase_lf : LocallyFinite (fun l => (P1.T6₁ l).baseCarrier) :=
    p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega)
      _ fun l x hx => p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ l) hx
  have hCap_lf : LocallyFinite (fun a : CdxUltra3APlusTerm P1 => range (P1.cap7_pos a.1 a.2).disc.disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 1) (m_del := 1) (by omega) (by omega)
      _ (cdxUltra3A_richCap7_mixed P1)
  have hUA_lf : LocallyFinite (fun h => closure (P1.U_A1 h)) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁
      (I := fun l => Σ i₁ : (P1.dec₁ l).r₁.Outlet, {i₂ : ((P1.dec₁ l).r₂ i₁).Outlet // (P1.dec₁ l).isPlus2 i₂ = true})
      (m_eps := 0) (m_del := 1) (by omega) (by omega)
      (fun l p => closure (P1.U_A1 ⟨l,p⟩)) (fun l p x hx =>
        p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ l)
          (P1.hWh_sub_H5U ⟨l,p⟩ (P1.hUA1_cl_sub ⟨l,p⟩ hx).1))
  have hD_lf : LocallyFinite (fun h => range (P1.D_pos3 h).disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁
      (I := fun l => Σ i₁ : (P1.dec₁ l).r₁.Outlet, {i₂ : ((P1.dec₁ l).r₂ i₁).Outlet // (P1.dec₁ l).isPlus2 i₂ = true})
      (m_eps := 0) (m_del := 1) (by omega) (by omega)
      (fun l p => range (P1.D_pos3 ⟨l,p⟩).disc.core) (fun l p x hx =>
        p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ l)
          (P1.hWh_sub_H5U ⟨l,p⟩ (P1.hVext_sub_W ⟨l,p⟩
            (P1.hDpos3_sub_Vext ⟨l,p⟩ ((P1.D_pos3 ⟨l,p⟩).disc.range_core_subset hx)))))
  exact (((hBase_lf.isClosed_iUnion fun l => (P1.T6₁ l).isCompact_baseCarrier.isClosed).union
      (hCap_lf.isClosed_iUnion fun a => (isCompact_range (P1.cap7_pos a.1 a.2).disc.disc.core.continuous).isClosed)).union
      (hUA_lf.isClosed_iUnion fun _ => isClosed_closure)).union
      (hD_lf.isClosed_iUnion fun h => (isCompact_range (P1.D_pos3 h).disc.core.continuous).isClosed)

/-- The initial immersed-cap framing already avoids every new base and every
positive handle room. Only the positive terminal caps can intersect it. -/
theorem cdxUltra3A_richThin_initial_clear_except_caps
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) :
    (∀ l, Disjoint (range (P1.S_raw_thin k i₁).Δ0.disc.framing) (P1.T6₁ l).baseCarrier) ∧
    (∀ h, Disjoint (range (P1.S_raw_thin k i₁).Δ0.disc.framing) (closure (P1.U_A1 h))) ∧
    (∀ h, Disjoint (range (P1.S_raw_thin k i₁).Δ0.disc.framing) (range (P1.D_pos3 h).disc.core)) := by
  let SR := P1.S_raw_thin k i₁
  have hΔ_SR : range SR.Δ0.disc.framing ⊆ SR.closedCarrier :=
    subset_union_left.trans (subset_union_left.trans subset_union_left)
  refine ⟨fun l => ?_, fun h => ?_, fun h => ?_⟩
  · refine Disjoint.mono_right (P1.hbase_sub l) (Disjoint.union_right ?_
      (disjoint_iUnion_right.mpr fun j₁ =>
        (P0.U_clean_disj_Sraw l j₁ k i₁).symm.mono (hΔ_SR.trans (P1.hSraw_thin_car k i₁)) subset_closure))
    by_cases hkl : l = k
    · subst hkl; exact SR.Δ_clV_disj_base.mono_left subset_union_left
    · exact (P0.S_raw_foreign_base k i₁ l (Ne.symm hkl)).mono_left (hΔ_SR.trans (P1.hSraw_thin_car k i₁))
  · exact (P1.hWh_disj_Sraw h k i₁).symm.mono hΔ_SR ((P1.hUA1_cl_sub h).trans sdiff_subset)
  · exact (P1.hWh_disj_Sraw h k i₁).symm.mono hΔ_SR
      ((P1.D_pos3 h).disc.range_core_subset.trans ((P1.hDpos3_sub_Vext h).trans (P1.hVext_sub_W h)))

/-- The seam boundary can be protected from the whole global obstacle
throughout cap clearing. -/
theorem cdxUltra3A_richThin_bdy_clear
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) :
    Disjoint (range (P1.S_raw_thin k i₁).b_m.map) (cdxUltra3A_richClearObstacle P1) := by
  let SR := P1.S_raw_thin k i₁
  have hbΔ : range SR.b_m.map ⊆ range SR.Δ0.disc.framing := by
    rintro _ ⟨p, rfl⟩
    exact ⟨p.1, SR.Δ0.disc.agrees_boundary p⟩
  have hbMVF : range SR.b_m.map ⊆ SR.mvfClosedCarrier :=
    SR.V_seam_bdy.trans (subset_closure.trans (subset_union_right.trans subset_union_left))
  obtain ⟨hb, hUA, hD⟩ := cdxUltra3A_richThin_initial_clear_except_caps P1 k i₁
  refine (((disjoint_iUnion_right.mpr fun l => (hb l).mono_left hbΔ).union_right
    (disjoint_iUnion_right.mpr fun a => ?_)).union_right
    (disjoint_iUnion_right.mpr fun h => (hUA h).mono_left hbΔ)).union_right
    (disjoint_iUnion_right.mpr fun h => (hD h).mono_left hbΔ)
  have hEq : range (P1.cap7_pos a.1 a.2).disc.disc.core =
      range (S0.cap7_gp a.1 (P1.ePlusTerm a.1 a.2).1).disc.disc.core := by
    ext y; simp [P1.hcap7_pos_core]
  rw [hEq]
  exact (P0.S_raw_MVF_disj_cap7 k i₁ a.1 _).mono_left (hbMVF.trans (P1.hSraw_thin_mvf k i₁))

/-- The exact initial cap is already sufficient on a handle configuration
for which its framing misses every positive terminal cap. -/
theorem cdxUltra3A_richCleanCap_of_noHit
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (k : OG.κ) (i₁ : (P1.dec₁ k).r₁.Outlet)
    (hNoHit : ∀ l t, Disjoint
      (range (P1.S_raw_thin k (P1.hr1_eq k ▸ i₁)).Δ0.disc.framing)
      (range (P1.cap7_pos l t).disc.disc.core)) :
    Nonempty (CdxUltra3ARichCleanCapData P1 k i₁) := by
  let SR := P1.S_raw_thin k (P1.hr1_eq k ▸ i₁)
  obtain ⟨hB, hU, hD⟩ := cdxUltra3A_richThin_initial_clear_except_caps P1 k (P1.hr1_eq k ▸ i₁)
  exact ⟨{
    Δ := SR.Δ0, hΔ_open_M := SR.Δ_open_disj_M, hΔ_sign := SR.Δ_sign,
    hΔ_fin := SR.Δ_fin, hΔ_nt := SR.Δ_nt, hΔ_bal := SR.Δ_bal, hΔ_obs := SR.Δ_obs,
    hΔ_base := hB, hΔ_cap7 := hNoHit, hΔ_UA1 := hU, hΔ_Dpos3 := hD,
    hΔ_mixed := fun x hx => by
      rw [P1.hCol_eq k]
      exact p1bStep3_mixedChain_mono (by omega) (by omega)
        (P0.S_raw_mixed k _ x (P1.hSraw_thin_car k _ (Or.inl (Or.inl (Or.inl hx))))) }⟩

/-- After core clearance, put the full framing into the complement of the
global static obstacle, keeping the exact boundary, core and sign sum. -/
theorem cdxUltra3A_richCleanCap_of_core
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (k : OG.κ) (i₁ : (P1.dec₁ k).r₁.Outlet)
    (C : SmoothCap4D (P1.S_raw_thin k (P1.hr1_eq k ▸ i₁)).b_m)
    (hGen : P1BStep2GenericCap P.orient C)
    (hBal : discSelfInterSignSum P.orient C.disc = 0)
    (hClear : Disjoint (range C.disc.core) (cdxUltra3A_richClearObstacle P1))
    (hOpen : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      {x | P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)} \
        range (P1.S_raw_thin k (P1.hr1_eq k ▸ i₁)).M0.disc.framing) :
    Nonempty (CdxUltra3ARichCleanCapData P1 k i₁) := by
  let SR := P1.S_raw_thin k (P1.hr1_eq k ▸ i₁)
  have hbClear := cdxUltra3A_richThin_bdy_clear P1 k (P1.hr1_eq k ▸ i₁)
  obtain ⟨C', hV, _, hOpen', hCore, hCm, _, _⟩ :=
    p1bStep3_thinNormal_into_open_of_core_and_bdy C
      (cdxUltra3A_richClearObstacle_closed P1).isOpen_compl
      hClear.subset_compl_right hbClear.subset_compl_right
  have hCmEq : discCoreMap4D C'.disc = discCoreMap4D C.disc := funext hCm
  have hFin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2}.Finite := by
    simpa only [hCore] using hGen.dp_fin
  have hBoundaryMix : ∀ x ∈ range SR.b_m.map,
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt) := by
    intro x hx
    have hb_sub : range SR.b_m.map ⊆ SR.closedCarrier :=
      SR.V_seam_bdy.trans (subset_closure.trans (subset_union_right.trans subset_union_left))
    rw [P1.hCol_eq k]
    exact p1bStep3_mixedChain_mono (by omega) (by omega)
      (P0.S_raw_mixed k _ x (P1.hSraw_thin_car k _ (hb_sub hx)))
  refine ⟨{
    Δ := C'
    hΔ_open_M := Set.disjoint_left.mpr fun _ hx hy => (hOpen (hOpen' hx)).2 (image_subset_range _ _ hy)
    hΔ_sign := fun x y hne hEq => ?_
    hΔ_fin := hFin
    hΔ_nt := fun x y z h12 h13 h23 hEq12 hEq13 => ?_
    hΔ_bal := ?_
    hΔ_obs := C'.disc.disjoint_K
    hΔ_base := fun l => Set.disjoint_left.mpr fun _ hx hy => hV hx (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨l, hy⟩))))
    hΔ_cap7 := fun l t => Set.disjoint_left.mpr fun _ hx hy => hV hx (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l,t⟩, hy⟩))))
    hΔ_UA1 := fun h => Set.disjoint_left.mpr fun _ hx hy => hV hx (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, hy⟩)))
    hΔ_Dpos3 := fun h => Set.disjoint_left.mpr fun _ hx hy => hV hx (Or.inr (mem_iUnion.mpr ⟨h, hy⟩))
    hΔ_mixed := ?_ }⟩
  · rw [hCmEq]
    have hEq_m : discCoreMap4D C.disc x.1 = discCoreMap4D C.disc y.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core, ← hCore, ← hCore]; exact hEq
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_m).mpr
      (hGen.transverse x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h)) hEq_m)
  · have h1 := hGen.no_triple x.1 x.2 y.1 y.2 z.1 z.2
      (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core, ← hCore, ← hCore]; exact hEq12)
      (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core, ← hCore, ← hCore]; exact hEq13)
    rcases h1 with h | h | h
    · exact h12 (Subtype.ext h)
    · exact h13 (Subtype.ext h)
    · exact h23 (Subtype.ext h)
  · exact (fab2_selfInterSignSum_eq_of_engine_equiv P.orient hGen.dp_fin hFin
      (Equiv.subtypeEquivRight fun p => by
        change (p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2) ↔
          (p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2)
        simp only [hCore])
      (fun p => by simp only [hCmEq]; rfl)).symm.trans hBal
  · rintro x ⟨p, rfl⟩
    by_cases hp : ‖(p.1 : Euc2)‖ < 1
    · exact (hOpen (hOpen' ⟨p, mem_ball_zero_iff.mpr hp, rfl⟩)).1
    · have hp1 : ‖(p.1 : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
      let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
      exact hBoundaryMix _ ⟨pa, (C'.disc.agrees_boundary pa).symm⟩

end RichCleanCoreReduction
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_richCap7_mixed
#print axioms Poincare4DModern.Core.cdxUltra3A_richClearObstacle_closed
#print axioms Poincare4DModern.Core.cdxUltra3A_richThin_initial_clear_except_caps
#print axioms Poincare4DModern.Core.cdxUltra3A_richThin_bdy_clear
#print axioms Poincare4DModern.Core.cdxUltra3A_richCleanCap_of_noHit

#print axioms Poincare4DModern.Core.cdxUltra3A_richCleanCap_of_core
