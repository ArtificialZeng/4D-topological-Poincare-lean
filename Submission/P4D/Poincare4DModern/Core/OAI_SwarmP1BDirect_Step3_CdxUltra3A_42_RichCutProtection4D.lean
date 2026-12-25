import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_41_RichInactiveBaseCapPrep4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_37_RichKeepObstacle4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_26_RichInnerCapRooms4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000

noncomputable section
noncomputable section
namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

open private fplus06c2_regularInterior_disj_towerAboveRoot from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
variable (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)

def cdxUltra3A_richRootReg (h : CdxUltra3ARichHdl P1) : Set M :=
  let t := (P1.dec₁ h.1).r₃ h.2.1 h.2.2.1
  (P1.T6₁ h.1).Φ '' (t.surface.parametrization '' t.surface.sites.regularInterior)

theorem cdxUltra3A_richRootReg_sub_int (h : CdxUltra3ARichHdl P1) :
    cdxUltra3A_richRootReg P1 h ⊆
      (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).interiorSupport := by
  let d := P1.dec₁ h.1
  let t := d.r₃ h.2.1 h.2.2.1
  rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
  refine ⟨_,?_,rfl⟩
  rw [d.eq₃]
  exact Tower.stageInterior_subset _ (subset_union_left (t.surface.interiorImage_eq_image ▸ ⟨_,hu.1,rfl⟩))

theorem cdxUltra3A_richRootReg_sub_h2 (h : CdxUltra3ARichHdl P1) :
    cdxUltra3A_richRootReg P1 h ⊆
      (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support :=
  (cdxUltra3A_richRootReg_sub_int P1 h).trans (image_mono (Tower.nostrict _))

private theorem ultra42_terminal_above
    {T : Tower} (dec : SixLevelTowerDecomp T) (t : T.Terminal) :
    let j := (dec.terminalToSigma t).1
    (T.terminalBoundary t).support ⊆ p1bStep2_towerAboveRoot (dec.h₂ j.1 j.2.1) := by
  dsimp only
  have ht : t = dec.terminalToSigma.symm (dec.terminalToSigma t) := (dec.terminalToSigma.symm_apply_apply t).symm
  conv_lhs => rw [ht]
  rcases dec.terminalToSigma t with ⟨⟨a,b,c,d,e⟩,o⟩
  rw [dec.terminalBoundary_symm]
  have h6 : (dec.h₆ a b c d e o).attachingBoundary.support ⊆ (dec.h₅ a b c d e).support :=
    (Tower.inlet_subset _).trans (congrArg Tower.support (dec.eq₆ a b c d e) ▸ Tower.child_subset _ o)
  have h5 : (dec.h₅ a b c d e).support ⊆ (dec.h₄ a b c d).support :=
    congrArg Tower.support (dec.eq₅ a b c d) ▸ Tower.child_subset _ e
  have h4 : (dec.h₄ a b c d).support ⊆ (dec.h₃ a b c).support :=
    congrArg Tower.support (dec.eq₄ a b c) ▸ Tower.child_subset _ d
  rw [dec.eq₃,p1bStep2_towerAboveRoot]
  exact ((h6.trans h5).trans h4).trans ((subset_iUnion (fun i => (dec.h₃ a b i).support) c).trans subset_union_left)

theorem cdxUltra3A_richCap7_disj_rootReg
    (a : CdxUltra3APlusTerm P1) (h : CdxUltra3ARichHdl P1) :
    Disjoint (range (P1.cap7_pos a.1 a.2).disc.disc.core) (cdxUltra3A_richRootReg P1 h) := by
  by_cases he : cdxUltra3A_termHandle P1 a = h
  · subst h
    rcases a with ⟨k,t⟩
    let d := P1.dec₁ k
    let j := (d.terminalToSigma t.1).1
    let h : CdxUltra3ARichHdl P1 := ⟨k,j.1,⟨j.2.1,t.2⟩⟩
    let T6 := P1.T6₁ k
    let s := d.r₃ j.1 j.2.1
    have hSub := cdxUltra3A_richRootReg_sub_h2 P1 h
    rw [disjoint_left]
    rintro _ ⟨u,rfl⟩ hx
    have hbase := cdxUltra3A_rich_h2_img_sub_base P1 h (hSub hx)
    by_cases hu : ‖u.1‖ < 1
    · exact cdxS2P2_rich_original_open_core_clear P1 k t u (mem_ball_zero_iff.mpr hu) k hbase
    · have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hb : (P1.cap7_pos k t).disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary t.1).support := by
        rw [← p1bStep3_outletDisk_core_bdy_eq (P1.cap7_pos k t)]
        exact ⟨u,hu1,rfl⟩
      obtain ⟨z,hz,hzeq⟩ := hb
      obtain ⟨w,hw,hweq⟩ := hx
      change w ∈ s.surface.parametrization '' s.surface.sites.regularInterior at hw
      have hwSub : w ∈ (d.h₂ j.1 j.2.1).support := by
        rw [d.eq₃]
        exact Tower.stage _ (s.body (image_mono (by exact fun _ hs => hs.1.1) hw))
      have hzw : z = w := T6.injective
        (T6.base_sub (Or.inl (T6.tower.outlet_subset _ hz)))
        (T6.base_sub (Or.inl (cdxUltra3A_rich_h2_sub_tower P1 h hwSub)))
        (hzeq.trans hweq.symm)
      have hadm : (Tower.attach s (d.h₃ j.1 j.2.1)).Admissible :=
        d.eq₃ _ _ ▸ cdxUltra3A_rich_h2_adm P1 h
      have hAbove : z ∈ p1bStep2_towerAboveRoot (d.h₂ j.1 j.2.1) :=
        ultra42_terminal_above d t.1 hz
      exact disjoint_left.mp (fplus06c2_regularInterior_disj_towerAboveRoot _ _ hadm)
        hw (hzw ▸ (d.eq₃ _ _ ▸ hAbove))
  · exact (cdxUltra3A_richCap7_disj_other_h2 P1 a h he).mono_right (cdxUltra3A_richRootReg_sub_h2 P1 h)

section CutProtection

variable {b : CdxUltra3APlusTerm P1 → FramedDiskBoundary M OG.obstacleWExt}
variable (C : ∀ a, SmoothCap4D (b a)) (rs : CdxUltra3APlusTerm P1 → ℝ)

/-- The closed outer-core annulus beginning at the actual radial cut. -/
def cdxUltra3A_outerCore (a : CdxUltra3APlusTerm P1) : Set M :=
  (C a).disc.core '' {u : ClosedD2 | (rs a + 1) / 2 ≤ ‖u.1‖}

theorem cdxUltra3A_outerCore_sub_original
    (η : CdxUltra3APlusTerm P1 → ℝ)
    (hRs : ∀ a, 1 / 2 ≤ rs a ∧ rs a < 1)
    (hAnn : ∀ a p, rs a ≤ ‖(p.1 : Euc2)‖ → (C a).disc.framing p =
      (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1,η a • p.2.1)))
    (a : CdxUltra3APlusTerm P1) :
    cdxUltra3A_outerCore P1 C rs a ⊆ range (P1.cap7_pos a.1 a.2).disc.disc.core := by
  rintro _ ⟨u,hu,rfl⟩
  refine ⟨u,?_⟩
  have hru : rs a ≤ ‖u.1‖ := by
    change (rs a + 1) / 2 ≤ ‖u.1‖ at hu
    linarith [(hRs a).2]
  let p : StandardHandle := (u,⟨0,mem_closedBall_self zero_le_one⟩)
  have he : (C a).disc.core u = (P1.cap7_pos a.1 a.2).disc.disc.core u := by
    change (C a).disc.framing p = _
    calc
      _ = (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1,η a • p.2.1)) :=
        hAnn a p hru
      _ = (P1.cap7_pos a.1 a.2).disc.disc.core u := by
        change (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (u.1,η a • (0 : Euc2))) = _
        rw [smul_zero]
        exact discCoreMap4D_eq_core _ u
  exact he.symm

theorem cdxUltra3A_outerCore_closed
    (hMix : ∀ a x, x ∈ range (C a).disc.framing → P1BStep3MixedChain r ε 3 3 x
      ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) :
    IsClosed (⋃ a, cdxUltra3A_outerCore P1 C rs a) := by
  have hl : LocallyFinite (fun a : CdxUltra3APlusTerm P1 => range (C a).disc.framing) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 3) (m_del := 3)
      (by omega) (by omega) (fun k a => range (C ⟨k,a⟩).disc.framing)
      (fun k a => hMix ⟨k,a⟩)
  exact (hl.subset fun a => (image_subset_range _ _).trans (C a).disc.range_core_subset).isClosed_iUnion
    fun a => ((isClosed_le continuous_const continuous_subtype_val.norm).isCompact.image
      (C a).disc.core.continuous).isClosed

/-- The exact static protection required by push-down/slide of the cut family. -/
def cdxUltra3A_richCutProtect
    (S_clean : ∀ k (i : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i)
    (O : CdxUltra3APlusTerm P1 → Set M) : Set M :=
  (((OG.obstacleWExt ∪ (⋃ k, cdxS2P2_rich_baseRest P1 k)) ∪
      (⋃ a : Σ k, (P1.dec₁ k).r₁.Outlet, (S_clean a.1 a.2).closedCarrier)) ∪
      (⋃ h, closure (P1.U_A1 h) ∪ range (P1.D_pos3 h).disc.core)) ∪
      ((⋃ a, cdxUltra3A_outerCore P1 C rs a) ∪ ⋃ a, closure (O a))

set_option maxHeartbeats 2000000 in
/-- Cutting the embedded cap family at a regular radial value produces a
compact-annulus protection set. Its only contact with a regular root
surface is the single reserved dual hit; it avoids the active push-down
locus entirely. The cut theorem supplies the closed inner-boundary rooms
without requiring terminal attaching circles to be off base. -/
theorem cdxUltra3A_richCutProtect_props
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S_clean : ∀ k (i : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i)
    (hSfor : ∀ k i l, k ≠ l → Disjoint (S_clean k i).closedCarrier (P1.T6₁ l).baseCarrier)
    (hSmix : ∀ k i x, x ∈ (S_clean k i).closedCarrier → P1BStep3MixedChain r ε 4 6 x
      ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt))
    (η : CdxUltra3APlusTerm P1 → ℝ) (hRs : ∀ a, 1 / 2 ≤ rs a ∧ rs a < 1)
    (hAnn : ∀ a p, rs a ≤ ‖(p.1 : Euc2)‖ → (C a).disc.framing p =
      (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1,η a • p.2.1)))
    (hInj : ∀ a, Injective (C a).disc.framing)
    (hPw : Pairwise (fun a c => Disjoint (range (C a).disc.framing) (range (C c).disc.framing)))
    (hMix : ∀ a x, x ∈ range (C a).disc.framing → P1BStep3MixedChain r ε 3 3 x
      ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) :
    ∃ (bᵢ : CdxUltra3APlusTerm P1 → FramedDiskBoundary M OG.obstacleWExt)
      (I : ∀ a, SmoothCap4D (bᵢ a)) (ρ : CdxUltra3APlusTerm P1 → ℝ)
      (O : CdxUltra3APlusTerm P1 → Set M),
      (∀ a, 0 < ρ a ∧ ρ a ≤ 1) ∧
      (∀ a z, (I a).disc.extMap z = (C a).disc.extMap
        (euc2ProdToEuc4 (((rs a + 1) / 2) • (euc4ToEuc2Prod z).1,ρ a • (euc4ToEuc2Prod z).2))) ∧
      (∀ a, range (I a).disc.framing ⊆ range (C a).disc.framing) ∧
      (∀ a, Injective (I a).disc.framing) ∧
      Pairwise (fun a c => Disjoint (range (I a).disc.framing) (range (I c).disc.framing)) ∧
      (∀ a, IsOpen (O a)) ∧ (∀ a, range (bᵢ a).map ⊆ O a) ∧
      LocallyFinite (fun a => closure (O a)) ∧ (∀ a, IsCompact (closure (O a))) ∧
      Disjoint (⋃ a, closure (O a)) (⋃ k, (P1.T6₁ k).baseCarrier) ∧
      IsClosed (cdxUltra3A_richCutProtect P1 C rs S_clean O) ∧
      (∀ h, Disjoint (cdxUltra3A_richCutProtect P1 C rs S_clean O) (cdxUltra3A_richActive P1 h)) ∧
      (∀ h, cdxUltra3A_richCutProtect P1 C rs S_clean O ∩ cdxUltra3A_richRootReg P1 h ⊆
        {(P1.D_pos3 h).disc.core ⟨0,mem_closedBall_self zero_le_one⟩}) := by
  classical
  obtain ⟨bᵢ,I,ρ,O,hρ,hExt,hSub,hIinj,hIpw,hOo,hBO,hOlf,hOc,hOdisj⟩ :=
    cdxS2P2_rich_inner_cap_boundary_rooms P1 b C η rs hRs hAnn hInj hPw hMix
  let A := CdxUltra3APlusTerm P1
  let B := Σ k, (P1.dec₁ k).r₁.Outlet
  let ZB := ⋃ k, (P1.T6₁ k).baseCarrier
  let ZR := ⋃ k, cdxS2P2_rich_baseRest P1 k
  let ZS := ⋃ a : B, (S_clean a.1 a.2).closedCarrier
  let ZE := ⋃ h, closure (P1.U_A1 h) ∪ range (P1.D_pos3 h).disc.core
  let ZA := ⋃ a : A, cdxUltra3A_outerCore P1 C rs a
  let ZO := ⋃ a, closure (O a)
  have hAcl : IsClosed ZA := cdxUltra3A_outerCore_closed P1 C rs hMix
  have hScl : IsClosed ZS :=
    (p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 4) (m_del := 6)
      (by omega) (by omega) _ hSmix).isClosed_iUnion
      (fun a => (S_clean a.1 a.2).isCompact_closedCarrier.isClosed)
  obtain ⟨hRcl,_,hRdisj,_⟩ := cdxS2P2_rich_baseRest_props P1 hCol
  obtain ⟨hEcl,_⟩ := cdxS2P2_rich_protection P1
  have hOcl : IsClosed ZO := hOlf.isClosed_iUnion fun _ => isClosed_closure
  have hIntBase (h : CdxUltra3ARichHdl P1) :
      (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).interiorSupport ⊆ ZB :=
    (image_mono (Tower.nostrict _)).trans
      ((cdxUltra3A_rich_h2_img_sub_base P1 h).trans (subset_iUnion (fun k => (P1.T6₁ k).baseCarrier) h.1))
  have hActInt (h : CdxUltra3ARichHdl P1) :
      cdxUltra3A_richActive P1 h ⊆ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).interiorSupport :=
    image_mono ((p1bStep2_towerActiveAboveRoot_sub_aboveRoot (cdxUltra3A_rich_h2_adm P1 h)).trans
      (p1bStep2_towerAboveRoot_sub_interior (cdxUltra3A_rich_h2_adm P1 h)))
  have hSdis (h : CdxUltra3ARichHdl P1) :
      Disjoint ZS ((P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).interiorSupport) :=
    disjoint_iUnion_left.mpr fun a => cdxS2P2_clean_disj_plus_interior P1 hCol S_clean hSfor a.1 a.2 h
  have hKdis (h : CdxUltra3ARichHdl P1) :
      Disjoint OG.obstacleWExt ((P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).interiorSupport) :=
    disjoint_left.mpr fun _ hx hy => (H5.U_sub_ext h.1
      ((P1.T6₁ h.1).image_sub (image_mono
        ((Tower.nostrict _).trans ((cdxUltra3A_rich_h2_sub_tower P1 h).trans
          (subset_union_left.trans (P1.T6₁ h.1).base_sub))) hy))) hx
  have hAOrig (a : A) := cdxUltra3A_outerCore_sub_original P1 C rs η hRs hAnn a
  refine ⟨bᵢ,I,ρ,O,hρ,hExt,hSub,hIinj,hIpw,hOo,hBO,hOlf,hOc,hOdisj,?_,?_,?_⟩
  · exact (((OG.isClosed_obstacleWExt.union hRcl).union hScl).union hEcl).union (hAcl.union hOcl)
  · intro h
    change Disjoint ((((OG.obstacleWExt ∪ ZR) ∪ ZS) ∪ ZE) ∪ (ZA ∪ ZO)) _
    refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left
      ((hKdis h).mono_right (hActInt h)) ((hRdisj h).mono_right (hActInt h)))
      ((hSdis h).mono_right (hActInt h))) ?_) (Disjoint.union_left ?_ ?_)
    · exact disjoint_iUnion_left.mpr fun q => ((cdxUltra3A_richRooms_disj_active P1 h).1 q).union_left
        ((cdxUltra3A_richRooms_disj_active P1 h).2.1 q)
    · exact disjoint_iUnion_left.mpr fun a => (cdxUltra3A_richCap7_disj_active P1 a h).mono_left (hAOrig a)
    · exact hOdisj.mono_right ((hActInt h).trans (hIntBase h))
  · intro h x hx
    have hReg := cdxUltra3A_richRootReg_sub_int P1 h
    have hBase := (cdxUltra3A_richRootReg_sub_h2 P1 h).trans (cdxUltra3A_rich_h2_img_sub_base P1 h)
    change x ∈ ((((OG.obstacleWExt ∪ ZR) ∪ ZS) ∪ ZE) ∪ (ZA ∪ ZO)) ∧
      x ∈ cdxUltra3A_richRootReg P1 h at hx
    rcases hx.1 with (((hK | hR) | hS) | hE) | (hA | hO)
    · exact (disjoint_left.mp (hKdis h) hK (hReg hx.2)).elim
    · exact (disjoint_left.mp (hRdisj h) hR (hReg hx.2)).elim
    · exact (disjoint_left.mp (hSdis h) hS (hReg hx.2)).elim
    · obtain ⟨q,hq⟩ := mem_iUnion.mp hE
      rcases hq with hU | hD
      · by_cases he : q = h
        · subst q; exact ((P1.hUA1_cl_sub h hU).2 (hBase hx.2)).elim
        · exact (disjoint_left.mp (P1.hWh_disj_other_h2 q h he) (P1.hUA1_cl_sub q hU).1
            (cdxUltra3A_richRootReg_sub_h2 P1 h hx.2)).elim
      · by_cases he : q = h
        · subst q
          obtain ⟨u,rfl⟩ := hD
          rw [P1.hDpos3_core_inter_base h u (hBase hx.2)]
          exact mem_singleton _
        · exact (disjoint_left.mp (P1.hWh_disj_other_h2 q h he)
            (P1.hVext_sub_W q (P1.hDpos3_sub_Vext q ((P1.D_pos3 q).disc.range_core_subset hD)))
            (cdxUltra3A_richRootReg_sub_h2 P1 h hx.2)).elim
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hA
      exact (disjoint_left.mp (cdxUltra3A_richCap7_disj_rootReg P1 a h) (hAOrig a ha) hx.2).elim
    · exact (disjoint_left.mp hOdisj hO (hIntBase h (hReg hx.2))).elim


set_option maxHeartbeats 1800000 in
/-- Initial inner-cap core contacts with the base miss every static
protected set. In particular, the same cap's closed outer core annulus
can meet its cut inner core only along the cut-radius circle, where the
original open cap is base-clear. This is an actual consequence of the
prepared cap geometry and the exact radial scaling. -/
theorem cdxUltra3A_richCut_coreHit_avoid
    (S_clean : ∀ k (i : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i)
    (η : CdxUltra3APlusTerm P1 → ℝ) (hRs : ∀ a, 1 / 2 ≤ rs a ∧ rs a < 1)
    (hAnn : ∀ a p, rs a ≤ ‖(p.1 : Euc2)‖ → (C a).disc.framing p =
      (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1,η a • p.2.1)))
    (hInj : ∀ a, Injective (C a).disc.framing)
    (hPw : Pairwise (fun a c => Disjoint (range (C a).disc.framing) (range (C c).disc.framing)))
    (hR : ∀ a, Disjoint (range (C a).disc.framing) (⋃ k, cdxS2P2_rich_baseRest P1 k))
    (hS : ∀ a k i, Disjoint (range (C a).disc.framing) (S_clean k i).closedCarrier)
    (hU : ∀ a h, Disjoint (range (C a).disc.framing) (closure (P1.U_A1 h)))
    (hD : ∀ a h, Disjoint (range (C a).disc.framing) (range (P1.D_pos3 h).disc.core))
    {bᵢ : CdxUltra3APlusTerm P1 → FramedDiskBoundary M OG.obstacleWExt}
    (I : ∀ a, SmoothCap4D (bᵢ a)) (ρ : CdxUltra3APlusTerm P1 → ℝ)
    (O : CdxUltra3APlusTerm P1 → Set M)
    (hExt : ∀ a z, (I a).disc.extMap z = (C a).disc.extMap
      (euc2ProdToEuc4 (((rs a + 1) / 2) • (euc4ToEuc2Prod z).1,ρ a • (euc4ToEuc2Prod z).2)))
    (hSub : ∀ a, range (I a).disc.framing ⊆ range (C a).disc.framing)
    (hOdisj : Disjoint (⋃ a, closure (O a)) (⋃ k, (P1.T6₁ k).baseCarrier)) :
    ∀ a, Disjoint (range (I a).disc.core ∩ (⋃ k, (P1.T6₁ k).baseCarrier))
      (cdxUltra3A_richCutProtect P1 C rs S_clean O) := by
  classical
  intro a
  rw [disjoint_left]
  intro x hx hz
  have hxC : x ∈ range (C a).disc.framing := hSub a ((I a).disc.range_core_subset hx.1)
  rcases hz with (((hK | hRest) | hSphere) | hExtZ) | (hOuter | hOS)
  · exact disjoint_left.mp (I a).disc.disjoint_K ((I a).disc.range_core_subset hx.1) hK
  · exact disjoint_left.mp (hR a) hxC hRest
  · obtain ⟨q,hq⟩ := mem_iUnion.mp hSphere
    exact disjoint_left.mp (hS a q.1 q.2) hxC hq
  · obtain ⟨h,hh⟩ := mem_iUnion.mp hExtZ
    rcases hh with hUA | hDP
    · exact disjoint_left.mp (hU a h) hxC hUA
    · exact disjoint_left.mp (hD a h) hxC hDP
  · obtain ⟨c,hc⟩ := mem_iUnion.mp hOuter
    by_cases he : c = a
    · subst c
      obtain ⟨u,hu⟩ := hx.1
      obtain ⟨v,hv,hvx⟩ := hc
      let t := (rs a + 1) / 2
      have ht0 : 0 < t := by dsimp [t]; linarith [(hRs a).1]
      have ht1 : t < 1 := by dsimp [t]; linarith [(hRs a).2]
      have htr : rs a ≤ t := by dsimp [t]; linarith [(hRs a).2]
      let w : ClosedD2 := ⟨t • u.1,mem_closedBall_zero_iff.mpr (by
        rw [norm_smul,Real.norm_of_nonneg ht0.le]
        nlinarith [mem_closedBall_zero_iff.mp u.2,norm_nonneg (u.1),ht1])⟩
      have hw : (I a).disc.core u = (C a).disc.core w := by
        rw [← discCoreMap4D_eq_core,← discCoreMap4D_eq_core]
        unfold discCoreMap4D
        rw [hExt]
        simp [w,t]
      have hwv : w = v := congrArg Prod.fst
        (hInj a (show (C a).disc.core w = (C a).disc.core v from hw.symm.trans (hu.trans hvx.symm)))
      have hwn : ‖w.1‖ ≤ t := by
        change ‖t • u.1‖ ≤ t
        rw [norm_smul,Real.norm_of_nonneg ht0.le]
        nlinarith [mem_closedBall_zero_iff.mp u.2]
      have hvn : ‖v.1‖ = t := le_antisymm (hwv ▸ hwn) hv
      have hOrig : (C a).disc.core v = (P1.cap7_pos a.1 a.2).disc.disc.core v := by
        let p : StandardHandle := (v,⟨0,mem_closedBall_self zero_le_one⟩)
        have hp : rs a ≤ ‖(p.1 : Euc2)‖ := by change rs a ≤ ‖v.1‖; rw [hvn]; exact htr
        change (C a).disc.framing p = _
        calc
          _ = (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1,η a • p.2.1)) :=
            hAnn a p hp
          _ = (P1.cap7_pos a.1 a.2).disc.disc.core v := by
            change (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (v.1,η a • (0 : Euc2))) = _
            rw [smul_zero]
            exact discCoreMap4D_eq_core _ v
      obtain ⟨k,hk⟩ := mem_iUnion.mp hx.2
      exact cdxS2P2_rich_original_open_core_clear P1 a.1 a.2 v
        (mem_ball_zero_iff.mpr (hvn ▸ ht1)) k (hOrig ▸ hvx ▸ hk)
    · exact disjoint_left.mp (hPw (Ne.symm he)) hxC
        ((C c).disc.range_core_subset (image_subset_range _ _ hc))
  · exact disjoint_left.mp hOdisj hOS hx.2

end CutProtection
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_richRootReg_sub_int
#print axioms Poincare4DModern.Core.cdxUltra3A_richRootReg_sub_h2
#print axioms Poincare4DModern.Core.cdxUltra3A_richCap7_disj_rootReg
#print axioms Poincare4DModern.Core.cdxUltra3A_outerCore_sub_original
#print axioms Poincare4DModern.Core.cdxUltra3A_outerCore_closed
#print axioms Poincare4DModern.Core.cdxUltra3A_richCutProtect_props

#print axioms Poincare4DModern.Core.cdxUltra3A_richCut_coreHit_avoid
