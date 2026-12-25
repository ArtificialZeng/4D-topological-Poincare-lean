import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_70_HPGuardProtection4D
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

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}

variable (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
variable (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
variable (HP : M2RichHandlePrep P1 S_clean)

def cdxUltra3A_HPcapProtect : Set M :=
  ((⋃ k, cdxS2P2_rich_baseRest P1 k) ∪ (⋃ h, closure (P1.U_A1 h))) ∪
    cdxUltra3A_HPguardAll P1 HP

/-- Initial cap preparation can avoid the full exterior dual frames and
guard, in addition to all inactive base and closed exterior grope rooms. -/
theorem cdxUltra3A_HPcapProtect_props (hCol : P1BStep3CollarAndLShrunk C1) :
    IsClosed (cdxUltra3A_HPcapProtect P1 S_clean HP) ∧
    (∀ k t, Disjoint (range (P1.cap7_pos k t).disc.disc.core)
      (cdxUltra3A_HPcapProtect P1 S_clean HP)) := by
  obtain ⟨hRestCl,hCapRest,_,_⟩ := cdxS2P2_rich_baseRest_props P1 hCol
  obtain ⟨hGcl,hCapG,_,_⟩ := cdxUltra3A_HPguardAll_props P1 HP
  have hUsub (h : CdxUltra3ARichHdl P1) : closure (P1.U_A1 h) ⊆ P1.W_h h :=
    (P1.hUA1_cl_sub h).trans sdiff_subset
  have hUcl : IsClosed (⋃ h, closure (P1.U_A1 h)) :=
    ((cdxS2P2_rich_handle_rooms_lf P1).subset hUsub).isClosed_iUnion (fun _ => isClosed_closure)
  refine ⟨(hRestCl.union hUcl).union hGcl, fun k t => ?_⟩
  exact ((hCapRest k t).union_right
    (disjoint_iUnion_right.mpr fun h => ((P1.hWh_disj_cap7 h k t).mono_left (hUsub h)).symm)).union_right
    (hCapG ⟨k,t⟩)

def cdxUltra3A_HPstaticProtect : Set M :=
  (OG.obstacleWExt ∪ (⋃ a : Σ k, (P1.dec₁ k).r₁.Outlet, (S_clean a.1 a.2).closedCarrier)) ∪
    cdxUltra3A_HPcapProtect P1 S_clean HP

/-- Static protection for all simultaneous M2 pushes. Other static
obstacles may now be added, provided they miss the active loci and
regular roots. The compact annulus and seam rooms are examples. -/
theorem cdxUltra3A_HPstaticProtect_props
    (hCol : P1BStep3CollarAndLShrunk C1)
    (hSfor : ∀ k i l, k ≠ l → Disjoint (S_clean k i).closedCarrier (P1.T6₁ l).baseCarrier)
    (hSmix : ∀ k i x, x ∈ (S_clean k i).closedCarrier →
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) :
    IsClosed (cdxUltra3A_HPstaticProtect P1 S_clean HP) ∧
    (∀ h, Disjoint (cdxUltra3A_HPstaticProtect P1 S_clean HP) (cdxUltra3A_richActive P1 h)) ∧
    (∀ h, cdxUltra3A_HPstaticProtect P1 S_clean HP ∩ cdxUltra3A_richRootReg P1 h ⊆
      cdxUltra3A_HPguard P1 HP h) := by
  let B := Σ k, (P1.dec₁ k).r₁.Outlet
  let ZS := ⋃ a : B, (S_clean a.1 a.2).closedCarrier
  let ZR := ⋃ k, cdxS2P2_rich_baseRest P1 k
  let ZU := ⋃ h, closure (P1.U_A1 h)
  obtain ⟨hZcl,_⟩ := cdxUltra3A_HPcapProtect_props P1 S_clean HP hCol
  obtain ⟨_,_,hRdisj,_⟩ := cdxS2P2_rich_baseRest_props P1 hCol
  obtain ⟨_,_,hGact,hGreg⟩ := cdxUltra3A_HPguardAll_props P1 HP
  have hScl : IsClosed ZS :=
    (p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 4) (m_del := 6)
      (by omega) (by omega) _ hSmix).isClosed_iUnion
      (fun a => (S_clean a.1 a.2).isCompact_closedCarrier.isClosed)
  have hKdis (h : CdxUltra3ARichHdl P1) :
      Disjoint OG.obstacleWExt ((P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).interiorSupport) :=
    disjoint_left.mpr fun _ hx hy => (H5.U_sub_ext h.1
      ((P1.T6₁ h.1).image_sub (image_mono
        ((Tower.nostrict _).trans ((cdxUltra3A_rich_h2_sub_tower P1 h).trans
          (subset_union_left.trans (P1.T6₁ h.1).base_sub))) hy))) hx
  have hSdis (h : CdxUltra3ARichHdl P1) :
      Disjoint ZS ((P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).interiorSupport) :=
    disjoint_iUnion_left.mpr fun a => cdxS2P2_clean_disj_plus_interior P1 hCol S_clean hSfor a.1 a.2 h
  have hUdis (h : CdxUltra3ARichHdl P1) :
      Disjoint ZU ((P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support) := by
    refine disjoint_iUnion_left.mpr fun q => ?_
    by_cases he : q = h
    · subst q
      exact disjoint_left.mpr fun _ hx hy => (P1.hUA1_cl_sub h hx).2 (cdxUltra3A_rich_h2_img_sub_base P1 h hy)
    · exact (P1.hWh_disj_other_h2 q h he).mono_left ((P1.hUA1_cl_sub q).trans sdiff_subset)
  have hActInt (h : CdxUltra3ARichHdl P1) :
      cdxUltra3A_richActive P1 h ⊆ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).interiorSupport :=
    image_mono ((p1bStep2_towerActiveAboveRoot_sub_aboveRoot (cdxUltra3A_rich_h2_adm P1 h)).trans
      (p1bStep2_towerAboveRoot_sub_interior (cdxUltra3A_rich_h2_adm P1 h)))
  refine ⟨(OG.isClosed_obstacleWExt.union hScl).union hZcl,?_,?_⟩
  · intro h
    change Disjoint ((OG.obstacleWExt ∪ ZS) ∪ ((ZR ∪ ZU) ∪ cdxUltra3A_HPguardAll P1 HP)) _
    exact ((hKdis h).mono_right (hActInt h) |>.union_left ((hSdis h).mono_right (hActInt h))).union_left
      (((hRdisj h).mono_right (hActInt h) |>.union_left ((hUdis h).mono_right
        (cdxUltra3A_richActive_sub_h2 P1 h))).union_left (hGact h))
  · intro h x hx
    have hxInt := cdxUltra3A_richRootReg_sub_int P1 h hx.2
    have hxSup := cdxUltra3A_richRootReg_sub_h2 P1 h hx.2
    change x ∈ (OG.obstacleWExt ∪ ZS) ∪ ((ZR ∪ ZU) ∪ cdxUltra3A_HPguardAll P1 HP) ∧ _ at hx
    rcases hx.1 with (hK | hS) | ((hR | hU) | hG)
    · exact (disjoint_left.mp (hKdis h) hK hxInt).elim
    · exact (disjoint_left.mp (hSdis h) hS hxInt).elim
    · exact (disjoint_left.mp (hRdisj h) hR hxInt).elim
    · exact (disjoint_left.mp (hUdis h) hU hxSup).elim
    · exact hGreg h ⟨hG,hx.2⟩

-- Converts the intrinsic regular-root protection to the exact plane and
-- torus clearance assumptions of the finite push/slide engine.
set_option maxHeartbeats 1000000 in
theorem cdxUltra3A_HPstatic_regular_clear
    (h : CdxUltra3ARichHdl P1) {Z : Set M}
    (hZreg : Z ∩ cdxUltra3A_richRootReg P1 h ⊆ cdxUltra3A_HPguard P1 HP h) :
    let S := ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface
    let Φ := (P1.T6₁ h.1).Φ
    Disjoint Z (Φ '' (S.parametrization '' (S.sites.planeInclusion ''
      ((ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4))) \ closedBall (HP.z_g0 h) (HP.r_g h))))) ∧
    (∀ p ∈ S.sites.sites, Disjoint Z (Φ '' (S.parametrization '' (S.sites.torusInclusion p ''
      (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2))))))) := by
  intro S Φ
  let B := closedBall (HP.z_g0 h) (HP.r_g h)
  have hB2 : B ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2) := by
    intro z hz
    obtain ⟨u,_,rfl⟩ := HP.hBg_sub h hz
    exact (HP.hz'_props h u).1
  have hB34 : B ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3/4)) :=
    hB2.trans (inter_subset_inter_right _ (fplus06c2_rem2_sub_rem34 S.sites))
  have hreg (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3/4))) :
      S.sites.planeInclusion z ∈ S.sites.regularInterior :=
    (S.sites.planeInclusion_regularInterior (fplus06c2_rem34_sub_chart _ hz.2)).mpr (mem_ball_zero_iff.mp hz.1)
  have hParamInj (u v : _) (hu : u ∈ S.sites.surface) (hv : v ∈ S.sites.surface)
      (he : Φ (S.parametrization u) = Φ (S.parametrization v)) : u = v :=
    S.embeddingOn_parametrization.injOn hu hv
      ((P1.T6₁ h.1).injective ((P1.env_r3 h).hr₃_W ⟨_,hu,rfl⟩)
        ((P1.env_r3 h).hr₃_W ⟨_,hv,rfl⟩) he)
  refine ⟨?_,?_⟩
  · rw [disjoint_left]
    rintro _ hxZ ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
    have hxR : Φ (S.parametrization (S.sites.planeInclusion z)) ∈ cdxUltra3A_richRootReg P1 h :=
      ⟨_,⟨_,hreg z hz.1,rfl⟩,rfl⟩
    obtain ⟨_,⟨_,⟨w,hw,rfl⟩,rfl⟩,he⟩ := hZreg ⟨hxZ,hxR⟩
    have heq := S.sites.diffeoOn_planeInclusion.injOn (fplus06c2_rem34_sub_chart _ (hB34 hw).2)
      (fplus06c2_rem34_sub_chart _ hz.1.2)
      (hParamInj _ _ (hreg w (hB34 hw)).1.1 (hreg z hz.1).1.1 he)
    exact hz.2 (heq ▸ hw)
  · intro p hp
    rw [disjoint_left]
    rintro _ hxZ ⟨_,⟨_,⟨_,⟨w,hw,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    have htsrc : torusParam w ∈ torusChartSource := fun ⟨a,ha,he⟩ =>
      hw.2 ⟨a,ha,torusParam_eq_of_interior
        (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp ha).trans (by norm_num)))) hw.1 he⟩
    have htReg : S.sites.torusInclusion p (torusParam w) ∈ S.sites.regularInterior :=
      (S.sites.torusInclusion_regularInterior hp htsrc).mpr (not_or.mpr (torusParam_avoids_axes hw.1))
    have hxR : Φ (S.parametrization (S.sites.torusInclusion p (torusParam w))) ∈ cdxUltra3A_richRootReg P1 h :=
      ⟨_,⟨_,htReg,rfl⟩,rfl⟩
    obtain ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,he⟩ := hZreg ⟨hxZ,hxR⟩
    have hEq := hParamInj _ _ (hreg z (hB34 hz)).1.1 htReg.1.1 he
    obtain ⟨a,ha,haPl,_⟩ := S.sites.exists_seam_coordinates hp
      (fplus06c2_rem34_sub_chart _ (hB34 hz).2) htsrc hEq
    exact S.sites.remainingPlane_iff.mp (hB2 hz).2 p hp (by
      rw [haPl,ScaledDisk.op_parametrize]; exact closedDisk_mem.mpr (openSeamAnnulus_closedSeamAnnulus ha).2)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_HPcapProtect_props
#print axioms Poincare4DModern.Core.cdxUltra3A_HPstaticProtect_props
#print axioms Poincare4DModern.Core.cdxUltra3A_HPstatic_regular_clear
