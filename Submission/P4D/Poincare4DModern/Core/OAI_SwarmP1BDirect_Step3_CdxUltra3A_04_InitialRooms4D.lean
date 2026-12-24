import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_03_HandleRooms4D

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

structure CdxUltra3AInitialRooms (P0 : P1BStep3Prop181Step0Data C1 S0) where
  U_room : CdxUltra3AHandleIdx S0 → Set M
  U_minus : CdxUltra3AHandleIdx S0 → Set M
  hRoom_open : ∀ h, IsOpen (U_room h)
  hRoom_cpt : ∀ h, IsCompact (closure (U_room h))
  hRoom_sub : ∀ h, closure (U_room h) ⊆ H5.U h.1
  hRoom_chart : ∀ h, closure (U_room h) ⊆ (C1.T6 h.1).Φ '' (C1.T6 h.1).W
  hRoom_pw : Pairwise fun h j => Disjoint (closure (U_room h)) (closure (U_room j))
  hRoom_core : ∀ h, cdxUltra3A_handleCore S0 h ⊆ U_room h
  hRoom_obs : ∀ h, Disjoint (U_room h) OG.obstacleWExt
  hRoom_cap : ∀ h a, Disjoint (closure (U_room h)) (cdxUltra3A_capCore S0 a)
  hRoom_other : ∀ h j, h ≠ j → Disjoint (closure (U_room h)) (cdxUltra3A_plusSubtree S0 j)
  hMinus_open : ∀ h, IsOpen (U_minus h)
  hMinus_sub : ∀ h, U_minus h ⊆ U_room h
  hMinus_clean : ∀ h, U_minus h ⊆ P0.U_clean h.1 h.2.1
  hMinus_h2 : ∀ h,
    (C1.T6 h.1).Φ '' ((S0.dec h.1).h₂ h.2.1
      (p1bStep3_dualStage2Outlet (S0.dec h.1) h.2.2.1)).support ⊆ U_minus h

/-- A globally separated precompact initial room around every compact
positive-handle core, disjoint from all positive cap cores and every
other positive subtree. Its minus subroom is in the Step-0 clean region. -/
theorem cdxUltra3A_initial_rooms (P0 : P1BStep3Prop181Step0Data C1 S0) :
    Nonempty (CdxUltra3AInitialRooms P0) := by
  classical
  let A := CdxUltra3AHandleIdx S0
  let B := CdxUltra3AStage0PlusTerm S0
  let Kc := cdxUltra3A_handleCore S0
  let Hc := cdxUltra3A_plusSubtree S0
  let Cc := cdxUltra3A_capCore S0
  let I (k : OG.κ) := Σ i₁ : (S0.dec k).r₁.Outlet,
    {i₂ : ((S0.dec k).r₂ i₁).Outlet // (S0.dec k).isPlus2 i₂ = true}
  have : ∀ k, Finite (I k) := fun k => by
    have : Finite (S0.dec k).r₁.Outlet := inferInstance
    have : ∀ i₁, Finite ((S0.dec k).r₂ i₁).Outlet := fun _ => inferInstance
    infer_instance
  have hKlf : LocallyFinite Kc :=
    p1bStep3_mixedRad_finitePerK_locallyFinite C1.T6 (I := I) (m_eps := 0) (m_del := 1)
      (by omega) (by omega) (fun k j => Kc ⟨k, j.1, j.2⟩)
      (fun k j _ hx => p1bStep3_mixedChain_of_mem_H5U (C1.T6 k)
        ((C1.T6 k).image_sub (cdxUltra3A_handleCore_chart ⟨k, j.1, j.2⟩ hx)))
  have hHlf : LocallyFinite Hc :=
    p1bStep3_mixedRad_finitePerK_locallyFinite C1.T6 (I := I) (m_eps := 0) (m_del := 1)
      (by omega) (by omega) (fun k j => Hc ⟨k, j.1, j.2⟩)
      (fun k j _ hx => p1bStep3_mixedChain_of_mem_H5U (C1.T6 k)
        ((C1.T6 k).image_sub (cdxUltra3A_plusSubtree_chart ⟨k, j.1, j.2⟩ hx)))
  let J (k : OG.κ) := {t : (C1.T6 k).tower.Terminal // (S0.dec k).isPlusTerminal t = true}
  have : ∀ k, Finite (J k) := fun k => by
    have : Finite (C1.T6 k).tower.Terminal := inferInstance
    infer_instance
  have hClf : LocallyFinite Cc :=
    p1bStep3_mixedRad_finitePerK_locallyFinite C1.T6 (I := J) (m_eps := 1) (m_del := 1)
      (by omega) (by omega) (fun k t => Cc ⟨k,t⟩)
      (fun k t _ hx => routeB_cap7_gp_mixedChain_1_1 S0 k t.1 hx)
  let Zcap : Set M := ⋃ a : B, Cc a
  have hZcap_cl : IsClosed Zcap :=
    hClf.isClosed_iUnion fun a => (isCompact_range (S0.cap7_gp a.1 a.2.1).disc.disc.core.continuous).isClosed
  let Zother (h : A) : Set M := ⋃ j : {j : A // j ≠ h}, Hc j.1
  have hZother_cl (h : A) : IsClosed (Zother h) :=
    (hHlf.comp_injective Subtype.val_injective).isClosed_iUnion
      fun j => (cdxUltra3A_plusSubtree_compact j.1).isClosed
  obtain ⟨W, hWo, hKW, hWpw⟩ := p1bStep3_lf_compact_disjoint_open_nbhds Kc
    cdxUltra3A_handleCore_compact (cdxUltra3A_handleCore_disj S0) hKlf
  let O (h : A) := (W h ∩ ((C1.T6 h.1).Φ '' (C1.T6 h.1).W)) \ (Zcap ∪ Zother h)
  have hOo (h : A) : IsOpen (O h) :=
    ((hWo h).inter (C1.T6 h.1).openV).sdiff (hZcap_cl.union (hZother_cl h))
  have hKO (h : A) : Kc h ⊆ O h := by
    intro x hx
    refine ⟨⟨hKW h hx, cdxUltra3A_handleCore_chart h hx⟩, ?_⟩
    rintro (hc | ho)
    · rcases mem_iUnion.mp hc with ⟨a, ha⟩
      exact disjoint_left.mp (cdxUltra3A_handleCore_cap h a) hx ha
    · rcases mem_iUnion.mp ho with ⟨j, hj⟩
      exact disjoint_left.mp (cdxUltra3A_handleCore_other_plus h j.1 (Ne.symm j.2)) hx hj
  have hex (h : A) := routeB_exists_open_closure_subset
    (cdxUltra3A_handleCore_compact h) (hOo h) (hKO h)
  choose V hVo hKV hVc hVcl using hex
  let Um (h : A) : Set M := V h ∩ P0.U_clean h.1 h.2.1
  refine ⟨{
    U_room := V
    U_minus := Um
    hRoom_open := hVo
    hRoom_cpt := hVc
    hRoom_sub := fun h => (hVcl h).trans (sdiff_subset.trans (inter_subset_right.trans (C1.T6 h.1).image_sub))
    hRoom_chart := fun h => (hVcl h).trans (sdiff_subset.trans inter_subset_right)
    hRoom_pw := fun h j hne => (hWpw hne).mono
      ((hVcl h).trans (sdiff_subset.trans inter_subset_left))
      ((hVcl j).trans (sdiff_subset.trans inter_subset_left))
    hRoom_core := hKV
    hRoom_obs := fun h => disjoint_left.mpr fun _ hx =>
      H5.U_sub_ext h.1 ((C1.T6 h.1).image_sub ((hVcl h).trans (sdiff_subset.trans inter_subset_right) (subset_closure hx)))
    hRoom_cap := fun h a => disjoint_left.mpr fun x hx ha =>
      (hVcl h hx).2 (Or.inl (mem_iUnion.mpr ⟨a, ha⟩))
    hRoom_other := fun h j hne => disjoint_left.mpr fun x hx hj =>
      (hVcl h hx).2 (Or.inr (mem_iUnion.mpr ⟨⟨j, Ne.symm hne⟩, hj⟩))
    hMinus_open := fun h => (hVo h).inter (P0.U_clean_open h.1 h.2.1)
    hMinus_sub := fun _ => inter_subset_left
    hMinus_clean := fun _ => inter_subset_right
    hMinus_h2 := fun h => subset_inter
      ((image_mono (subset_union_right.trans subset_union_left)).trans (hKV h))
      (P0.U_clean_contains_minus h.1 h.2.1 _
        (cdxUltra3A_dual_isMinus (S0.dec h.1) h.2.2.1 h.2.2.2))
  }⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_initial_rooms
