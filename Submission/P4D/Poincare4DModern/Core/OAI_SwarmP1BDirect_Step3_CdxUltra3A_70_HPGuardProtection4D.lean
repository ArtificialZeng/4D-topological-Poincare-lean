import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_42_RichCutProtection4D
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

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
  (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
  {S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁}
  (HP : M2RichHandlePrep P1 S_clean)

def cdxUltra3A_HPguard (h : CdxUltra3ARichHdl P1) : Set M :=
  let S := ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface
  (P1.T6₁ h.1).Φ '' (S.parametrization '' (S.sites.planeInclusion ''
    closedBall (HP.z_g0 h) (HP.r_g h)))

/-- A compact guard is contained in the interior of the prepared patch,
not just in the root plane. -/
theorem cdxUltra3A_HPguard_patch (h : CdxUltra3ARichHdl P1) :
    cdxUltra3A_HPguard P1 HP h ⊆
      (HP.F_patch' h).core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} := by
  rintro _ ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
  obtain ⟨u,hu,rfl⟩ := HP.hBg_sub h hz
  exact ⟨u,hu,(HP.hz'_props h u).2⟩

theorem cdxUltra3A_HPguard_in_W (h : CdxUltra3ARichHdl P1) :
    cdxUltra3A_HPguard P1 HP h ⊆ P1.W_h h :=
  (cdxUltra3A_HPguard_patch P1 HP h).trans ((image_subset_range _ _).trans
    ((HP.F_patch' h).range_core_subset.trans ((HP.hF'_sub_OF' h).trans
      ((HP.hOF'_sub h).trans (P1.hOF_sub_W h)))))

theorem cdxUltra3A_HPguard_reg (h : CdxUltra3ARichHdl P1) :
    cdxUltra3A_HPguard P1 HP h ⊆ cdxUltra3A_richRootReg P1 h := by
  let S := ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface
  rintro _ ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
  obtain ⟨u,_,rfl⟩ := HP.hBg_sub h hz
  have hz2 := (HP.hz'_props h u).1
  have hsrc : HP.z_patch' h u ∈ S.sites.planeChartSource :=
    fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ hz2.2)
  have hreg := (S.sites.planeInclusion_regularInterior hsrc).mpr (mem_ball_zero_iff.mp hz2.1)
  exact ⟨_,⟨_,hreg,rfl⟩,rfl⟩

theorem cdxUltra3A_HPguard_compact (h : CdxUltra3ARichHdl P1) :
    IsCompact (cdxUltra3A_HPguard P1 HP h) := by
  let S := ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface
  let B := closedBall (HP.z_g0 h) (HP.r_g h)
  have hB_r2 : B ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2) := by
    intro z hz
    obtain ⟨u,_,rfl⟩ := HP.hBg_sub h hz
    exact (HP.hz'_props h u).1
  have hsrc : B ⊆ S.sites.planeChartSource :=
    fun z hz => fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ (hB_r2 hz).2)
  have hSurf : S.sites.planeInclusion '' B ⊆ S.sites.surface := by
    rintro _ ⟨z,hz,rfl⟩
    exact (S.sites.planeInclusion_mem_surface_iff (hsrc hz)).mpr
      (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hB_r2 hz).1).le)
  exact (((isCompact_closedBall _ _).image_of_continuousOn
    (S.sites.diffeoOn_planeInclusion.cont.mono hsrc)).image_of_continuousOn
      (S.continuousOn_parametrization.mono hSurf)).image_of_continuousOn
        ((P1.T6₁ h.1).smooth.continuousOn.mono
          (fun x hx => (P1.env_r3 h).hr₃_W (image_mono hSurf hx)))

/-- The extra guard obstacle includes the full thinned exterior dual
frame. It is globally closed and avoids every original cap core. -/
def cdxUltra3A_HPguardAll : Set M :=
  ⋃ h : CdxUltra3ARichHdl P1, range (HP.D_pos3' h).disc.framing ∪ cdxUltra3A_HPguard P1 HP h

theorem cdxUltra3A_HPguardAll_props :
    IsClosed (cdxUltra3A_HPguardAll P1 HP) ∧
    (∀ a : CdxUltra3APlusTerm P1, Disjoint (range (P1.cap7_pos a.1 a.2).disc.disc.core)
      (cdxUltra3A_HPguardAll P1 HP)) ∧
    (∀ h, Disjoint (cdxUltra3A_HPguardAll P1 HP) (cdxUltra3A_richActive P1 h)) ∧
    (∀ h, cdxUltra3A_HPguardAll P1 HP ∩ cdxUltra3A_richRootReg P1 h ⊆
      cdxUltra3A_HPguard P1 HP h) := by
  let G := cdxUltra3A_HPguard P1 HP
  let E (h : CdxUltra3ARichHdl P1) := range (HP.D_pos3' h).disc.framing ∪ G h
  have hEW (h : CdxUltra3ARichHdl P1) : E h ⊆ P1.W_h h :=
    union_subset ((HP.hD'_sub_Vext' h).trans ((HP.hVext'_sub h).trans (P1.hVext_sub_W h)))
      (cdxUltra3A_HPguard_in_W P1 HP h)
  have hAct (h : CdxUltra3ARichHdl P1) : cdxUltra3A_richActive P1 h ⊆
      (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support :=
    cdxUltra3A_richActive_sub_h2 P1 h
  have hOwn (h : CdxUltra3ARichHdl P1) :
      E h ∩ (P1.T6₁ h.1).baseCarrier ⊆ G h := by
    rintro x ⟨hx,hBase⟩
    rcases hx with hD | hG
    · exact (image_mono (image_mono (image_mono ball_subset_closedBall)))
        (HP.hVext'_inter_base h ⟨HP.hD'_sub_Vext' h hD,mem_iUnion.mpr ⟨h.1,hBase⟩⟩)
    · exact hG
  refine ⟨(cdxS2P2_rich_handle_rooms_lf P1 |>.subset hEW).isClosed_iUnion
    (fun h => ((isCompact_range (HP.D_pos3' h).disc.framing.continuous).union
      (cdxUltra3A_HPguard_compact P1 HP h)).isClosed), ?_, ?_, ?_⟩
  · intro a
    exact disjoint_iUnion_right.mpr fun h => ((P1.hWh_disj_cap7 h a.1 a.2).mono_left (hEW h)).symm
  · intro h
    refine disjoint_iUnion_left.mpr fun q => disjoint_left.mpr fun x hxE hxA => ?_
    by_cases hq : q = h
    · subst q
      have hxG := hOwn h ⟨hxE,(cdxUltra3A_richActive_sub_base P1 h) hxA⟩
      exact (cdxUltra3A_richActive_sub_nonReg P1 h hxA).2 ((cdxUltra3A_HPguard_reg P1 HP h) hxG)
    · exact disjoint_left.mp (P1.hWh_disj_other_h2 q h hq) (hEW q hxE) (hAct h hxA)
  · intro h x hx
    obtain ⟨q,hq⟩ := mem_iUnion.mp hx.1
    by_cases he : q = h
    · subst q
      exact hOwn h ⟨hq,cdxUltra3A_rich_h2_img_sub_base P1 h (cdxUltra3A_richRootReg_sub_h2 P1 h hx.2)⟩
    · exact (disjoint_left.mp (P1.hWh_disj_other_h2 q h he) (hEW q hq)
        (cdxUltra3A_richRootReg_sub_h2 P1 h hx.2)).elim

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxUltra3A_HPguard_patch
#print axioms Poincare4DModern.Core.cdxUltra3A_HPguard_in_W
#print axioms Poincare4DModern.Core.cdxUltra3A_HPguard_reg
#print axioms Poincare4DModern.Core.cdxUltra3A_HPguard_compact
#print axioms Poincare4DModern.Core.cdxUltra3A_HPguardAll_props
