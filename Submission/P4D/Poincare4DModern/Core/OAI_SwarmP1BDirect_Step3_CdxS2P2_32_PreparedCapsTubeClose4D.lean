import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_22_RichTubePrepared4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_23_RichTubeOutput4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_04D1A_HandlePrepAndLocalPush4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real
open private fplus06c2_rem2_sub_rem34 fplus06c2_rem34_sub_chart from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D
open private close3A_t6_collar_disj_foreign_H5U from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A3_CloseP3AndAssemblyK2_4D

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}

set_option maxHeartbeats 1800000 in
/-- The exact rich Piece 2 tubing endpoint specialized to the already
compiled M2 rich handle preparation. Given the pushed-cap family, every
remaining room, control, finite-incidence, and output-field obligation
is discharged by the actual exact-collar height-four tubing theorem. -/
theorem cdxS2P2_rich_tube_from_M2_prepared
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    (hSfor : ∀ k i l, k ≠ l → Disjoint (S_clean k i).closedCarrier (P1.T6₁ l).baseCarrier)
    (hSA1 : ∀ k i h, Disjoint (S_clean k i).closedCarrier (closure (P1.U_A1 h)))
    (hSmix : ∀ k i x, x ∈ (S_clean k i).closedCarrier →
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt))
    (HP : M2RichHandlePrep P1 S_clean) :
    let H := P181S3PlusHdl P1.T6₁ P1.dec₁
    let A := Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
    let ZB := ⋃ k, (P1.T6₁ k).baseCarrier
    ∀ (η rs : A → ℝ) (hη0 : ∀ a, 0 < η a) (hη32 : ∀ a, η a ≤ 1 / 32)
      (C : ∀ a, SmoothCap4D ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (hη0 a) (hη32 a))),
      (∀ a, 1 / 2 ≤ rs a) → (∀ a, rs a < 1) →
      (∀ a p, rs a ≤ ‖(p.1 : Euc2)‖ → (C a).disc.framing p =
        (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1,η a • p.2.1))) →
      (∀ a, Injective (C a).disc.framing) →
      Pairwise (fun a c => Disjoint (range (C a).disc.framing) (range (C c).disc.framing)) →
      (∀ a l, a.1 ≠ l → Disjoint
        (range ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (hη0 a) (hη32 a)).map) (P1.T6₁ l).baseCarrier) →
      (∀ a l i, Disjoint (range (C a).disc.framing) (S_clean l i).closedCarrier) →
      (∀ a h, Disjoint (range (C a).disc.framing) (P1.U_A1 h)) →
      (∀ a h, Disjoint (range (C a).disc.framing) (range (HP.D_pos3' h).disc.framing)) →
      (∀ a h, Disjoint ((C a).disc.framing '' {p : StandardHandle | rs a ≤ ‖(p.1 : Euc2)‖}) (range (HP.F_patch' h).core)) →
      (∀ a, ((C a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∩ ZB ⊆ ⋃ h : H, range (HP.F_patch' h).core) →
      (∀ a h x, (C a).disc.core x ∈ range (HP.F_patch' h).core →
        ∃ u ∈ OpenD2, (HP.F_patch' h).extMap (euc2ProdToEuc4 (u,0)) = (C a).disc.core x) →
      (∀ a h (x : ClosedD2) (u : Euc2), u ∈ OpenD2 →
        IsManifoldTransverseAt 4 (discCoreMap4D (C a).disc)
          (fun w => (HP.F_patch' h).extMap (euc2ProdToEuc4 (w,0))) x.1 u) →
      (∀ h, {p : A × ClosedD2 | (C p.1).disc.core p.2 ∈ range (HP.F_patch' h).core}.Finite) →
      (∀ a x, x ∈ range (C a).disc.framing → P1BStep3MixedChain r ε 3 8 x
        ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) →
      ∃ (b_pos : ∀ k (_ : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}), FramedDiskBoundary M OG.obstacleWExt)
        (G4_pos : ∀ k t, SmoothModelGrope4D (b_pos k t) 4),
        (∀ k t, ((P1.T6₁ k).Φ ∘ ((P1.T6₁ k).tower.terminalBoundary t.1).chart) =ᶠ[𝓝ˢ attachingCircle]
          ((G4_pos k t).stage.baseMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Pairwise (fun a₁ a₂ : A => Disjoint (G4_pos a₁.1 a₁.2).carrier (G4_pos a₂.1 a₂.2).carrier) ∧
        (∀ k t, Disjoint ((G4_pos k t).carrier \ range (b_pos k t).map) (P1.T6₁ k).baseCarrier) ∧
        (∀ k t l, k ≠ l → Disjoint (G4_pos k t).carrier (P1.T6₁ l).baseCarrier) ∧
        (∀ k t l j₁, Disjoint (G4_pos k t).carrier (S_clean l j₁).closedCarrier) ∧
        (∀ k t, ∀ x ∈ (G4_pos k t).carrier, P1BStep3MixedChain r ε 3 10 x
          ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
  classical
  intro H A ZB η rs hη0 hη32 C hrs0 hrs1 hAnn hCinj hCpw hBdyfor hCS hCA1 hCD hColF hCB hHits hCT hFin hMix
  let B := Σ k, (P1.dec₁ k).r₁.Outlet
  let ZS : Set M := ⋃ a : B, (S_clean a.1 a.2).closedCarrier
  let F := HP.F_patch'
  let O := HP.O_F'
  let V := HP.V_ext'
  let DD := HP.D_pos3'
  have hZScl : IsClosed ZS :=
    (p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 4) (m_del := 6) (by omega) (by omega) _ hSmix).isClosed_iUnion
      (fun a : B => (S_clean a.1 a.2).isCompact_closedCarrier.isClosed)
  have hZBcl : IsClosed ZB :=
    (p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega) _
      (fun k _ hx => p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ k) hx)).isClosed_iUnion
      (fun k => (P1.T6₁ k).isCompact_baseCarrier.isClosed)
  have hClf : LocallyFinite (fun a : A => range (C a).disc.framing) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 3) (m_del := 8) (by omega) (by omega)
      (fun k a => range (C ⟨k,a⟩).disc.framing) (fun k a => hMix ⟨k,a⟩)
  have hWlf := cdxS2P2_rich_handle_rooms_lf P1
  have hOW (h : H) : O h ⊆ P1.W_h h := (HP.hOF'_sub h).trans (P1.hOF_sub_W h)
  have hUW (h : H) : P1.U_A1 h ⊆ P1.W_h h := subset_closure.trans ((P1.hUA1_cl_sub h).trans sdiff_subset)
  have hVW (h : H) : V h ⊆ P1.W_h h := (HP.hVext'_sub h).trans (P1.hVext_sub_W h)
  have hOK (h : H) : Disjoint (P1.W_h h) OG.obstacleWExt :=
    disjoint_left.mpr fun x hx hk => (H5.U_sub_ext h.1 (P1.hWh_sub_H5U h hx)) hk
  have hOf_pw : Pairwise (fun h j : H => Disjoint (O h) (O j)) :=
    fun _ _ hn => (P1.hWh_pw hn).mono (hOW _) (hOW _)
  have hUO (h j : H) : Disjoint (P1.U_A1 h) (O j) := by
    by_cases he : h = j
    · subst j; exact (P1.hUA1_disj_OF h).mono_right (HP.hOF'_sub h)
    · exact (P1.hWh_pw he).mono (hUW h) (hOW j)
  have hUBdisj (h : H) : Disjoint (P1.U_A1 h) ZB := by
    apply disjoint_iUnion_right.mpr
    intro k
    by_cases he : k = h.1
    · subst k; exact disjoint_left.mpr fun _ hx hb => ((P1.hUA1_cl_sub h) (subset_closure hx)).2 hb
    · rw [P1BDirectRerootedSixLevel.baseCarrier,disjoint_union_right]
      exact ⟨(H5.U_pw (Ne.symm he)).mono ((hUW h).trans (P1.hWh_sub_H5U h))
        (p1bStep3_t6_chart_sub_U (P1.T6₁ k)),
        (close3A_t6_collar_disj_foreign_H5U (P1.T6₁ k) he).symm.mono_left ((hUW h).trans (P1.hWh_sub_H5U h))⟩
  have hFint (h : H) : range (F h).core ⊆ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).interiorSupport := by
    let d := P1.dec₁ h.1
    let s := d.r₃ h.2.1 h.2.2.1
    rintro _ ⟨x,rfl⟩
    have hz := (HP.hz'_props h x).1
    have hreg : s.surface.sites.planeInclusion (HP.z_patch' h x) ∈ s.surface.sites.regularInterior :=
      (s.surface.sites.planeInclusion_regularInterior
        (fplus06c2_rem34_sub_chart s.surface.sites (fplus06c2_rem2_sub_rem34 s.surface.sites hz.2))).mpr
        (mem_ball_zero_iff.mp hz.1)
    change (HP.F_patch' h).core x ∈ _
    rw [(HP.hz'_props h x).2]
    refine ⟨_,?_,rfl⟩
    rw [d.eq₃]
    exact Tower.stageInterior_subset _ (subset_union_left (s.surface.interiorImage_eq_image ▸ ⟨_,hreg.1,rfl⟩))
  have hFS (h : H) : Disjoint ZS (range (F h).core) :=
    disjoint_iUnion_left.mpr fun a : B => (cdxS2P2_clean_disj_plus_interior P1 hCol S_clean hSfor a.1 a.2 h).mono_right (hFint h)
  have hUA1S (h : H) : Disjoint ZS (P1.U_A1 h) :=
    disjoint_iUnion_left.mpr fun a : B => (hSA1 a.1 a.2 h).mono_right subset_closure
  have hVS (h : H) : Disjoint ZS (range (DD h).disc.framing) :=
    disjoint_iUnion_left.mpr fun a : B => (HP.hVext'_disj_Sclean h a.1 a.2).symm.mono_right (HP.hD'_sub_Vext' h)
  have hVB (h : H) : V h ∩ ZB ⊆ range (F h).core := by
    intro x hx
    obtain ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩ := HP.hVext'_inter_base h hx
    obtain ⟨u,hu,rfl⟩ := HP.hBg_sub h (ball_subset_closedBall hz)
    exact ⟨u,(HP.hz'_props h u).2⟩
  obtain ⟨Vcap,hVcapo,hC_V,hVcaplf,hVm⟩ := cdxUltra3A_rich_control_rooms P1
    (fun a : A => range (C a).disc.framing) hMix
  have hOlf : LocallyFinite O := hWlf.subset hOW
  have hFinH (a : A) : {h : H | (range (C a).disc.framing ∩ O h).Nonempty}.Finite :=
    (step1_locallyFinite_finite_hits hOlf (isCompact_range (C a).disc.framing.continuous)).subset
      (fun h hh => by simpa only [inter_comm] using hh)
  have hFinA (h : H) : {a : A | (range (C a).disc.framing ∩ O h).Nonempty}.Finite :=
    (step1_locallyFinite_finite_hits hClf (HP.hOF'_cpt h)).subset fun _ hh =>
      hh.mono (inter_subset_inter_right _ subset_closure)
  obtain ⟨b_ex,G,hGerm,hBdy,hPw,_,hGsub,_,hClear⟩ :=
    p1bStep3_uniDrv_multiPatch_tube_h4_exactCollar_avoidSurf P.orient OG.isClosed_obstacleWExt F HP.hF'_inj HP.hF'_bij
      P1.F_pos3 DD HP.hFpos3_inter_D' HP.hFpos3_open_disj_D' HP.hD'_inj HP.u₀' HP.hu₀'_open HP.hD'_hit0 HP.hD'_uniq0 HP.hD'_tr0
      P1.W_h P1.U_A1 V O hOK hWlf P1.hUA1_open hUW P1.hFpos3_sub
      HP.hVext'_open hVW HP.hD'_sub_Vext' HP.hOF'_open HP.hF'_sub_OF' hOW hOf_pw hOlf hUO
      (fun _ _ hn => (P1.hWh_pw hn).mono (union_subset (hVW _) (hUW _)) (union_subset (hVW _) (hUW _)))
      (fun h j hn => (P1.hWh_pw hn).mono ((HP.hD'_sub_Vext' h).trans (hVW h)) ((HP.hF'_sub_OF' j).trans (hOW j)))
      ZS hZScl hFS hUA1S hVS
      (fun a : A => (P1.cap7_pos a.1 a.2).disc) η hη0 hη32 C rs hrs0 hrs1 hAnn hCinj hCpw hClf
      Vcap hVcapo hC_V hVcaplf hColF
      (fun a => (disjoint_iUnion_right.mpr fun b : B => hCS a b.1 b.2).mono_left (image_subset_range _ _))
      hCA1 hCD hHits hCT hFin hFinH hFinA ZB hZBcl
      (fun h _ hx => HP.hF'_inter_base h ⟨image_subset_range _ _ hx.1.2,hx.2⟩)
      hUBdisj (fun h _ hx => hVB h hx) hCB
  have hGmix (a : A) : ∀ x ∈ (G a).carrier, P1BStep3MixedChain r ε 3 10 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt) := by
    apply cdxUltra3A_rich_tube_budget P1 a.1 (hC_V a) (hVm a)
    refine (hGsub a).trans (union_subset_union_right _ ?_)
    intro x hx
    rcases mem_iUnion₂.mp hx with ⟨h,hh,hxW⟩
    exact mem_iUnion₂.mpr ⟨h,hh.mono (inter_subset_inter_right _ (HP.hOF'_sub h)),hxW⟩
  let bp (a : A) := (P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (hη0 a) (hη32 a)
  refine cdxUltra3A_rich_tube_output P1 S_clean bp b_ex G hGerm hBdy hBdyfor ?_ hPw hGmix ?_ ?_
  · intro a l i
    exact (hCS a l i).mono_left (fun x hx => by
      obtain ⟨p,rfl⟩ := hx
      exact ⟨p.1,(C a).disc.agrees_boundary p⟩)
  · intro a l
    exact (hClear a).mono_right ((subset_iUnion (fun k => (P1.T6₁ k).baseCarrier) l).trans
      (subset_union_right.trans subset_union_left))
  · intro a l i
    exact (hClear a).mono_right ((subset_iUnion (fun b : B => (S_clean b.1 b.2).closedCarrier) ⟨l,i⟩).trans
      (subset_union_left.trans subset_union_left))

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_rich_tube_from_M2_prepared
