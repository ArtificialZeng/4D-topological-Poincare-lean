import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_17_PlusPushRooms4D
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

/-- Invariance of domain makes the interior of an arbitrary injected
planar patch open, without relying on the patch producer's formula. -/
theorem cdxS2P2_patch_coord_open (f : ClosedD2 → ℂ)
    (hc : Continuous f) (hi : Injective f) :
    IsOpen (f '' {x : ClosedD2 | (x : Euc2) ∈ OpenD2}) := by
  classical
  let g (u : Euc2) : Euc2 :=
    if h : u ∈ ClosedD2 then complexToEuc2CLE_A8 (f ⟨u,h⟩) else 0
  have hg (u : Euc2) (hu : u ∈ OpenD2) :
      g u = complexToEuc2CLE_A8 (f ⟨u,ball_subset_closedBall hu⟩) := by
    dsimp [g]; rw [dite_eq_left (ball_subset_closedBall hu)]
  have hcg : ContinuousOn g OpenD2 := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont : Continuous (fun u : (OpenD2 : Set Euc2) => complexToEuc2CLE_A8
      (f ⟨u.1,ball_subset_closedBall u.2⟩)) :=
      complexToEuc2CLE_A8.continuous.comp (hc.comp (continuous_subtype_val.subtype_mk _))
    convert hcont using 1
    funext u; exact hg u.1 u.2
  have hig : InjOn g OpenD2 := by
    intro u hu v hv he
    rw [hg u hu,hg v hv] at he
    exact congrArg Subtype.val (hi (complexToEuc2CLE_A8.injective he))
  have ho := invariance_of_domain_open_map g OpenD2 isOpen_ball hcg hig
  have heq : f '' {x : ClosedD2 | (x : Euc2) ∈ OpenD2} = complexToEuc2CLE_A8.symm '' (g '' OpenD2) := by
    ext y; constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨g u.1,⟨u.1,hu,rfl⟩,by rw [hg u.1 hu,complexToEuc2CLE_A8.symm_apply_apply]⟩
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨⟨u,ball_subset_closedBall hu⟩,hu,by rw [hg u hu,complexToEuc2CLE_A8.symm_apply_apply]⟩
  rw [heq]
  exact complexToEuc2CLE_A8.symm.toHomeomorph.isOpenMap _ ho

set_option maxHeartbeats 1000000 in
/-- The interior of a supplied rich patch is relatively open in the whole
base family; the exterior dual core can be protected in this open room. -/
theorem cdxS2P2_rich_patch_base_room
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (h : P181S3PlusHdl P1.T6₁ P1.dec₁) :
    ∃ U : Set M, IsOpen U ∧
      ((P1.F_patch h).core '' {x : ClosedD2 | (x : Euc2) ∈ OpenD2}) ⊆ U ∧
      U ∩ (⋃ l, (P1.T6₁ l).baseCarrier) ⊆
        (P1.F_patch h).core '' {x : ClosedD2 | (x : Euc2) ∈ OpenD2} ∧
      range (P1.D_pos3 h).disc.core ⊆ U := by
  classical
  let k := h.1
  let T := P1.T6₁ k
  let d := P1.dec₁ k
  let S := (d.r₃ h.2.1 h.2.2.1).surface
  let z := P1.z_patch h
  let Uz := z '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}
  have hUz_open : IsOpen Uz := cdxS2P2_patch_coord_open z (P1.hz_cont h) (P1.hz_inj h)
  have hSrc (u : ClosedD2) : z u ∈ S.sites.planeChartSource :=
    fplus06c2_rem34_sub_chart S.sites (fplus06c2_rem2_sub_rem34 S.sites (P1.hz_props h u).1.2)
  have hUz_src : Uz ⊆ S.sites.planeChartSource := by rintro _ ⟨u,_,rfl⟩; exact hSrc u
  have hUzo : IsOpen (S.sites.planeInclusion '' Uz) :=
    (S.sites.diffeoOn_planeInclusion.mono hUz_src).image hUz_open
  have hzReg (u : ClosedD2) : S.sites.planeInclusion (z u) ∈ S.sites.regularInterior :=
    (S.sites.planeInclusion_regularInterior (hSrc u)).mpr (mem_ball_zero_iff.mp (P1.hz_props h u).1.1)
  have hS_W : S.image ⊆ T.W := (P1.env_r3 h).hr₃_W
  let Zrest := uniDual_closedBaseOffR3 T d h.2.1 h.2.2.1
  obtain ⟨hZrest_cl,hZcov,hZsub,hZdisj⟩ :=
    uniDual_closedBaseOffR3_props T d h.2.1 h.2.2.1 (cdxS2P2_rich_collar_clear P1 hCol k h.2.1)
  let Zr3 := T.Φ '' (S.parametrization '' (S.sites.surface \ S.sites.planeInclusion '' Uz))
  have hZr3_cpt : IsCompact Zr3 :=
    ((S.sites.isCompact_surface.diff hUzo).image_of_continuousOn
      (S.continuousOn_parametrization.mono sdiff_subset)).image_of_continuousOn
      (T.smooth.continuousOn.mono ((image_mono sdiff_subset).trans hS_W))
  let Zfor : Set M := ⋃ l : {l : OG.κ // l ≠ k}, (P1.T6₁ l.1).baseCarrier
  have hlf := p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1)
    (by omega) (by omega) _ fun l x hx => p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ l) hx
  have hlf' : LocallyFinite (fun l : {l : OG.κ // l ≠ k} => (P1.T6₁ l.1).baseCarrier) := by
    intro x
    obtain ⟨V,hV,hf⟩ := hlf x
    exact ⟨V,hV,(hf.preimage Subtype.val_injective.injOn).subset fun l hl => hl⟩
  have hZfor_cl : IsClosed Zfor := hlf'.isClosed_iUnion fun l => (P1.T6₁ l.1).isCompact_baseCarrier.isClosed
  let U := (Zrest ∪ Zr3 ∪ Zfor)ᶜ
  have hZr3_sub : Zr3 ⊆ T.baseCarrier := by
    let S3 := d.r₃ h.2.1 h.2.2.1
    have h3 : S.image ⊆ (d.h₂ h.2.1 h.2.2.1).support :=
      congrArg Tower.support (d.eq₃ _ _) ▸ S3.body.trans (Tower.stage _)
    have h2 : (d.h₂ h.2.1 h.2.2.1).support ⊆ (d.h₁ h.2.1).support :=
      congrArg Tower.support (d.eq₂ _) ▸ Tower.child_subset _ _
    have h1 : (d.h₁ h.2.1).support ⊆ T.tower.support :=
      congrArg Tower.support d.eq₁ ▸ Tower.child_subset _ _
    exact (image_mono (((image_mono sdiff_subset).trans (h3.trans (h2.trans h1))).trans subset_union_left)).trans subset_union_left
  have hU (u : ClosedD2) (hu : (u : Euc2) ∈ OpenD2) : (P1.F_patch h).core u ∈ U := by
    rintro ((hRest | hR3) | hf)
    · exact disjoint_left.mp hZdisj hRest (by rw [(P1.hz_props h u).2]; exact ⟨_,⟨_,hzReg u,rfl⟩,rfl⟩)
    · rcases hR3 with ⟨_,⟨a,⟨ha,hn⟩,rfl⟩,he⟩
      have hza := (hzReg u).1.1
      have he' := T.injective (hS_W ⟨_,ha,rfl⟩) (hS_W ⟨_,hza,rfl⟩)
        (he.trans (P1.hz_props h u).2)
      have hEq := S.embeddingOn_parametrization.injOn ha hza he'
      exact hn ⟨z u,⟨u,hu,rfl⟩,hEq.symm⟩
    · rcases mem_iUnion.mp hf with ⟨l,hl⟩
      have hxU := P1.hWh_sub_H5U h ((P1.hOF_sub_W h) (P1.hF_sub_OF h ((P1.F_patch h).range_core_subset (mem_range_self u))))
      rcases hl with hl | hl
      · exact disjoint_left.mp (H5.U_pw l.2) (p1bStep3_t6_chart_sub_U (P1.T6₁ l.1) hl) hxU
      · exact disjoint_left.mp (close3A_t6_collar_disj_foreign_H5U (P1.T6₁ l.1) l.2) hl hxU
  refine ⟨U,((hZrest_cl.union hZr3_cpt.isClosed).union hZfor_cl).isOpen_compl,?_,?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact hU u hu
  · intro x ⟨hx,hb⟩
    obtain ⟨l,hl⟩ := mem_iUnion.mp hb
    by_cases he : l = k
    · subst l
      have hr3 : x ∈ T.Φ '' S.image := by
        by_contra hn
        exact hx (Or.inl (Or.inl (hZcov ⟨hl,hn⟩)))
      rcases hr3 with ⟨_,⟨a,ha,rfl⟩,rfl⟩
      have hMem : a ∈ S.sites.planeInclusion '' Uz := by
        by_contra hn
        exact hx (Or.inl (Or.inr ⟨_,⟨a,⟨ha,hn⟩,rfl⟩,rfl⟩))
      rcases hMem with ⟨w,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨u,hu,(P1.hz_props h u).2⟩
    · exact (hx (Or.inr (mem_iUnion.mpr ⟨⟨l,he⟩,hl⟩))).elim
  · rintro _ ⟨u,rfl⟩
    by_cases hb : (P1.D_pos3 h).disc.core u ∈ T.baseCarrier
    · have hu := P1.hDpos3_core_inter_base h u hb
      subst u
      rw [P1.hDpos3_hit0]
      exact (by
        let u₀ : ClosedD2 := ⟨P1.u₀ h,ball_subset_closedBall (P1.hu₀_open h)⟩
        have he : (P1.F_patch h).extMap (euc2ProdToEuc4 (P1.u₀ h,0)) = (P1.F_patch h).core u₀ :=
          discCoreMap4D_eq_core (P1.F_patch h) u₀
        rw [he]; exact hU u₀ (P1.hu₀_open h))
    · rintro ((hR | h3) | hf)
      · exact hb (hZsub hR)
      · exact hb (hZr3_sub h3)
      · rcases mem_iUnion.mp hf with ⟨l,hl⟩
        have hxU := P1.hWh_sub_H5U h ((P1.hVext_sub_W h)
          (P1.hDpos3_sub_Vext h ((P1.D_pos3 h).disc.range_core_subset (mem_range_self u))))
        rcases hl with hl | hl
        · exact disjoint_left.mp (H5.U_pw l.2) (p1bStep3_t6_chart_sub_U (P1.T6₁ l.1) hl) hxU
        · exact disjoint_left.mp (close3A_t6_collar_disj_foreign_H5U (P1.T6₁ l.1) l.2) hl hxU

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_patch_coord_open
#print axioms Poincare4DModern.Core.cdxS2P2_rich_patch_base_room
