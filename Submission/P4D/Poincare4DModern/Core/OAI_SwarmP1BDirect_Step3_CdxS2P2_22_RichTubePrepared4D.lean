import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_20_RichPatchBaseRoom4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_14_ThinLinkedDual4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_29_RichLocalityBudget4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_04C2_MultiPatchTubeExactCollar4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D
import Submission.P4D.Poincare4DModern.DiffTop.InvarianceOfDomain4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A3_CloseP3AndAssemblyK2_4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03A_Stage3ClearEngine4D
import Batteries.Tactic.OpenPrivate
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_08_Step1P2CapThin4D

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
open private close3A_t6_collar_disj_foreign_H5U close3A_exists_precompact_open from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A3_CloseP3AndAssemblyK2_4D

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}

/-- A rich patch core lies on the strict interior of its plus subtree. -/
theorem cdxS2P2_rich_patch_core_interior
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (h : P181S3PlusHdl P1.T6₁ P1.dec₁) :
    range (P1.F_patch h).core ⊆
      (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).interiorSupport := by
  let d := P1.dec₁ h.1
  let s := d.r₃ h.2.1 h.2.2.1
  rintro _ ⟨x,rfl⟩
  have hz := (P1.hz_props h x).1
  have hreg : s.surface.sites.planeInclusion (P1.z_patch h x) ∈ s.surface.sites.regularInterior :=
    (s.surface.sites.planeInclusion_regularInterior
      (fplus06c2_rem34_sub_chart s.surface.sites (fplus06c2_rem2_sub_rem34 s.surface.sites hz.2))).mpr
      (mem_ball_zero_iff.mp hz.1)
  rw [(P1.hz_props h x).2]
  refine ⟨_,?_,rfl⟩
  rw [d.eq₃]
  exact Tower.stageInterior_subset _ (subset_union_left (s.surface.interiorImage_eq_image ▸
    ⟨_,hreg.1,rfl⟩))

set_option maxHeartbeats 1600000 in
/-- The multi-patch tubing endpoint for the rich interface. The hypotheses
are precisely a post-pushdown embedded cap family and smaller clean
patches capturing its full-frame base intersections. The original linked
duals are normal-thinned inside the protected rooms here; all local
finiteness, countable patch incidence, control and exact collar output
are discharged by the compiled tubing engine. -/
theorem cdxS2P2_rich_tube_prepared
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S_clean : ∀ k (i : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i)
    (hSfor : ∀ k i l, k ≠ l → Disjoint (S_clean k i).closedCarrier (P1.T6₁ l).baseCarrier)
    (hSA1 : ∀ k i h, Disjoint (S_clean k i).closedCarrier (closure (P1.U_A1 h)))
    (hSD : ∀ k i h, Disjoint (S_clean k i).closedCarrier (range (P1.D_pos3 h).disc.core))
    (hSmix : ∀ k i x, x ∈ (S_clean k i).closedCarrier →
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) :
    let H := P181S3PlusHdl P1.T6₁ P1.dec₁
    let A := Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
    let ZB := ⋃ k, (P1.T6₁ k).baseCarrier
    ∀ (bF : H → FramedDiskBoundary M OG.obstacleWExt) (F : ∀ h, CInfFramedDisc (bF h))
      (u₀ : H → Euc2) (U : H → Set M),
      (∀ h, Injective (F h).framing) →
      (∀ h p, Bijective (fderiv ℝ (chartAt Euc4 ((F h).extMap (handleToEuc4 p)) ∘ (F h).extMap) (handleToEuc4 p))) →
      (∀ h, range (F h).framing ⊆ range (P1.F_patch h).framing) →
      (∀ h, range (F h).core ⊆ range (P1.F_patch h).core) →
      (∀ h, range (F h).framing ∩ ZB ⊆ range (F h).core) →
      (∀ h, IsOpen (U h)) →
      (∀ h, U h ∩ ZB ⊆ range (F h).core) →
      (∀ h, range (P1.D_pos3 h).disc.core ⊆ U h) →
      (∀ h, u₀ h ∈ OpenD2) →
      (∀ h, (P1.D_pos3 h).disc.core ⟨0,mem_closedBall_self zero_le_one⟩ =
        (F h).extMap (euc2ProdToEuc4 (u₀ h,0))) →
      (∀ h, IsManifoldTransverseAt 4 (discCoreMap4D (P1.D_pos3 h).disc)
        (fun w => (F h).extMap (euc2ProdToEuc4 (w,0))) 0 (u₀ h)) →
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
      (∀ a h, Disjoint (range (C a).disc.framing) (range (P1.D_pos3 h).disc.core)) →
      (∀ a h, Disjoint ((C a).disc.framing '' {p : StandardHandle | rs a ≤ ‖(p.1 : Euc2)‖}) (range (F h).core)) →
      (∀ a, ((C a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∩ ZB ⊆ ⋃ h, range (F h).core) →
      (∀ a h x, (C a).disc.core x ∈ range (F h).core →
        ∃ u ∈ OpenD2, (F h).extMap (euc2ProdToEuc4 (u,0)) = (C a).disc.core x) →
      (∀ a h (x : ClosedD2) (u : Euc2), u ∈ OpenD2 →
        IsManifoldTransverseAt 4 (discCoreMap4D (C a).disc)
          (fun w => (F h).extMap (euc2ProdToEuc4 (w,0))) x.1 u) →
      (∀ h, {p : A × ClosedD2 | (C p.1).disc.core p.2 ∈ range (F h).core}.Finite) →
      (∀ a x, x ∈ range (C a).disc.framing → P1BStep3MixedChain r ε 3 8 x
        ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) →
      ∃ (b_ex : A → FramedDiskBoundary M OG.obstacleWExt) (G : ∀ a, SmoothModelGrope4D (b_ex a) 4),
        (∀ a, ((G a).stage.baseMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          ((P1.cap7_pos a.1 a.2).disc.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        (∀ a, range (b_ex a).map ⊆
          range ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (hη0 a) (hη32 a)).map) ∧
        Pairwise (fun a c => Disjoint (G a).carrier (G c).carrier) ∧
        (∀ a x, x ∈ (G a).carrier → P1BStep3MixedChain r ε 3 10 x
          ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) ∧
        (∀ a l, Disjoint ((G a).carrier \ range (b_ex a).map) (P1.T6₁ l).baseCarrier) ∧
        (∀ a l i, Disjoint ((G a).carrier \ range (b_ex a).map) (S_clean l i).closedCarrier) := by
  classical
  intro H A ZB bF F u₀ U hF_inj hF_bij hF_sub hFcore_sub hFclear hUo hUB hUD hU₀ hHit hTr
    η rs hη0 hη32 C hrs0 hrs1 hAnn hCinj hCpw hBdyfor hCS hCA1 hCD hColF hCB hHits hCT hFin hMix
  let B := Σ k, (P1.dec₁ k).r₁.Outlet
  let ZS : Set M := ⋃ a : B, (S_clean a.1 a.2).closedCarrier
  let ZC : Set M := ⋃ a : A, range (C a).disc.framing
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
  have hZCcl : IsClosed ZC := hClf.isClosed_iUnion fun a => (isCompact_range (C a).disc.framing.continuous).isClosed
  let V (h : H) := (P1.V_ext h ∩ U h) \ (ZS ∪ ZC)
  have hVo (h : H) : IsOpen (V h) := ((P1.hVext_open h).inter (hUo h)).sdiff (hZScl.union hZCcl)
  have hDsubV (h : H) : range (P1.D_pos3 h).disc.core ⊆ V h := by
    intro x hx
    refine ⟨⟨P1.hDpos3_sub_Vext h ((P1.D_pos3 h).disc.range_core_subset hx),hUD h hx⟩,?_⟩
    rintro (hs | hc)
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hs
      exact disjoint_left.mp (hSD a.1 a.2 h) ha hx
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hc
      exact disjoint_left.mp (hCD a h) ha hx
  have hThin (h : H) := cdxS2P2_thin_linked_dual (P1.F_pos3 h) (P1.D_pos3 h)
    (fun x y he => P1.hDpos3_inj h (mem_univ x) (mem_univ y) he)
    (P1.hFpos3_inter_D h) (P1.hFpos3_open_disj_D h) (hVo h) (hDsubV h)
  choose bD G3 D3 hDin hInter hOpen hG3sub hDsub hDV hDm hDc using hThin
  have hWlf := cdxS2P2_rich_handle_rooms_lf P1
  have hFOf (h : H) : range (F h).framing ⊆ P1.O_F h := (hF_sub h).trans (P1.hF_sub_OF h)
  have hPre (h : H) := close3A_exists_precompact_open (isCompact_range (F h).framing.continuous)
    (P1.hOF_open h) (hFOf h)
  choose O hOo hFO hOcpt hOsub using hPre
  have hOW (h : H) : O h ⊆ P1.W_h h := subset_closure.trans ((hOsub h).trans (P1.hOF_sub_W h))
  have hUW (h : H) : P1.U_A1 h ⊆ P1.W_h h := subset_closure.trans ((P1.hUA1_cl_sub h).trans sdiff_subset)
  have hVW (h : H) : V h ⊆ P1.W_h h := sdiff_subset.trans (inter_subset_left.trans (P1.hVext_sub_W h))
  have hOK (h : H) : Disjoint (P1.W_h h) OG.obstacleWExt :=
    disjoint_left.mpr fun x hx hk => (H5.U_sub_ext h.1 (P1.hWh_sub_H5U h hx)) hk
  have hOf_pw : Pairwise (fun h j : H => Disjoint (O h) (O j)) :=
    fun _ _ hn => (P1.hWh_pw hn).mono (hOW _) (hOW _)
  have hUO (h j : H) : Disjoint (P1.U_A1 h) (O j) := by
    by_cases he : h = j
    · subst j; exact (P1.hUA1_disj_OF h).mono_right (subset_closure.trans (hOsub h))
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
  have hFS (h : H) : Disjoint ZS (range (F h).core) :=
    disjoint_iUnion_left.mpr fun a : B => (cdxS2P2_clean_disj_plus_interior P1 hCol S_clean hSfor a.1 a.2 h).mono_right
      ((hFcore_sub h).trans (cdxS2P2_rich_patch_core_interior P1 h))
  have hUA1S (h : H) : Disjoint ZS (P1.U_A1 h) :=
    disjoint_iUnion_left.mpr fun a : B => (hSA1 a.1 a.2 h).mono_right subset_closure
  obtain ⟨Vcap,hVcapo,hC_V,hVcaplf,hVm⟩ := cdxUltra3A_rich_control_rooms P1
    (fun a : A => range (C a).disc.framing) hMix
  have hOlf : LocallyFinite O := hWlf.subset hOW
  have hFinH (a : A) : {h : H | (range (C a).disc.framing ∩ O h).Nonempty}.Finite := by
    exact (step1_locallyFinite_finite_hits hOlf (isCompact_range (C a).disc.framing.continuous)).subset
      (fun h hh => by simpa only [inter_comm] using hh)
  have hFinA (h : H) : {a : A | (range (C a).disc.framing ∩ O h).Nonempty}.Finite :=
    (step1_locallyFinite_finite_hits hClf (hOcpt h)).subset fun _ hh =>
      hh.mono (inter_subset_inter_right _ subset_closure)
  have hCoreMap (h : H) : (D3 h).disc.core = (P1.D_pos3 h).disc.core := by ext x; exact hDc h x
  have hDHit (h : H) := (hDc h ⟨0,mem_closedBall_self zero_le_one⟩).trans (hHit h)
  have hDuniq (h : H) (x : ClosedD2) (hx : (D3 h).disc.core x ∈ range (F h).core) :
      x = ⟨0,mem_closedBall_self zero_le_one⟩ :=
    P1.hDpos3_uniq0 h x (hFcore_sub h (hDc h x ▸ hx))
  have hDtr (h : H) : IsManifoldTransverseAt 4 (discCoreMap4D (D3 h).disc)
      (fun w => (F h).extMap (euc2ProdToEuc4 (w,0))) 0 (u₀ h) := by rw [hDm]; exact hTr h
  obtain ⟨b_ex,G,hGerm,hBdy,hPw,_,hGsub,_,hClear⟩ :=
    p1bStep3_uniDrv_multiPatch_tube_h4_exactCollar_avoidSurf P.orient OG.isClosed_obstacleWExt F hF_inj hF_bij
      G3 D3 hInter hOpen (fun h => (hDin h).injOn) u₀ hU₀ hDHit hDuniq hDtr
      P1.W_h P1.U_A1 V O hOK hWlf P1.hUA1_open hUW (fun h => (hG3sub h).trans (P1.hFpos3_sub h))
      hVo hVW hDV hOo hFO hOW hOf_pw hOlf hUO
      (fun _ _ hn => (P1.hWh_pw hn).mono (union_subset (hVW _) (hUW _)) (union_subset (hVW _) (hUW _)))
      (fun h j hn => (P1.hWh_pw hn).mono ((hDV h).trans (hVW h)) ((hFO j).trans (hOW j)))
      ZS hZScl hFS hUA1S
      (fun h => disjoint_left.mpr fun x hs hd => (hDV h hd).2 (Or.inl hs))
      (fun a : A => (P1.cap7_pos a.1 a.2).disc) η hη0 hη32 C rs hrs0 hrs1 hAnn hCinj hCpw hClf
      Vcap hVcapo hC_V hVcaplf hColF
      (fun a => (disjoint_iUnion_right.mpr fun b : B => hCS a b.1 b.2).mono_left (image_subset_range _ _))
      hCA1
      (fun a h => disjoint_left.mpr fun x hc hd => (hDV h hd).2 (Or.inr (mem_iUnion.mpr ⟨a,hc⟩)))
      hHits hCT hFin hFinH hFinA ZB hZBcl
      (fun h _ hx => hFclear h ⟨image_subset_range _ _ hx.1.2,hx.2⟩)
      hUBdisj (fun h _ hx => hUB h ⟨hx.1.1.2,hx.2⟩) hCB
  refine ⟨b_ex,G,hGerm,hBdy,hPw,?_,?_,?_⟩
  · intro a
    apply cdxUltra3A_rich_tube_budget P1 a.1 (hC_V a) (hVm a)
    refine (hGsub a).trans (union_subset_union_right _ ?_)
    intro x hx
    rcases mem_iUnion₂.mp hx with ⟨h,hh,hxW⟩
    exact mem_iUnion₂.mpr ⟨h,hh.mono (inter_subset_inter_right _ (subset_closure.trans (hOsub h))),hxW⟩
  · intro a l
    exact (hClear a).mono_right ((subset_iUnion (fun k => (P1.T6₁ k).baseCarrier) l).trans
      (subset_union_right.trans subset_union_left))
  · intro a l i
    exact (hClear a).mono_right ((subset_iUnion (fun b : B => (S_clean b.1 b.2).closedCarrier) ⟨l,i⟩).trans
      (subset_union_left.trans subset_union_left))

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_rich_patch_core_interior
#print axioms Poincare4DModern.Core.cdxS2P2_rich_tube_prepared
