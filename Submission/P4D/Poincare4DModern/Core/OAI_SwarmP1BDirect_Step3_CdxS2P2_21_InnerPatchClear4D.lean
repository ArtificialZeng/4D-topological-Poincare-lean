import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_20_RichPatchBaseRoom4D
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

open private m2_04a_cinfFramedDisc_to_smoothCap from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_04A_DiscPatchGropeTubing4D

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}

set_option maxHeartbeats 1000000 in
/-- Restrict to a slightly smaller patch and normal-thin it. The whole
resulting framing intersects the base only on its own core. This avoids
assuming that the originally supplied thickening had exact base clearance. -/
theorem cdxS2P2_rich_inner_patch_clear
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (h : P181S3PlusHdl P1.T6₁ P1.dec₁)
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∃ (b : FramedDiskBoundary M OG.obstacleWExt) (F : CInfFramedDisc b),
      Injective F.framing ∧
      (∀ p : StandardHandle, Bijective (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p))) ∧
      range F.framing ⊆ range (P1.F_patch h).framing ∧
      (∀ u : ClosedD2, F.core u = (P1.F_patch h).core
        ⟨a • u.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul,Real.norm_of_nonneg ha.le]
          nlinarith [mem_closedBall_zero_iff.mp u.2,norm_nonneg u.1])⟩) ∧
      (∀ u : Euc2, discCoreMap4D F u = discCoreMap4D (P1.F_patch h) (a • u)) ∧
      range F.framing ∩ (⋃ l, (P1.T6₁ l).baseCarrier) ⊆ range F.core := by
  let F₀ := P1.F_patch h
  let C₀ := m2_04a_cinfFramedDisc_to_smoothCap F₀ (P1.hF_inj h) (P1.hF_bij h)
  have hC0 : C₀.disc = F₀ := rfl
  obtain ⟨bᵢ,Cᵢ,_,hext,_,hIinj,hIrng,_⟩ := fplus_smoothCap_restrict_inner_disc C₀ (P1.hF_inj h) ha ha1
  obtain ⟨U,hUo,hUcore,hUbase,_⟩ := cdxS2P2_rich_patch_base_room P1 hCol h
  let shrinkU (u : ClosedD2) : ClosedD2 := ⟨a • u.1,mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_of_nonneg ha.le]; nlinarith [mem_closedBall_zero_iff.mp u.2,norm_nonneg u.1])⟩
  have hShrinkOpen (u : ClosedD2) : (shrinkU u : Euc2) ∈ OpenD2 := by
    rw [mem_ball_zero_iff]
    change ‖a • u.1‖ < 1
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp u.2) ha.le).trans_lt (by simpa using ha1)
  have hcore (u : ClosedD2) : Cᵢ.disc.core u = F₀.core (shrinkU u) := by
    rw [← discCoreMap4D_eq_core,← discCoreMap4D_eq_core]
    unfold discCoreMap4D
    rw [hext]
    simp [affDisc4D,shrinkU,hC0]
  have hCU : range Cᵢ.disc.core ⊆ U := by
    rintro _ ⟨u,rfl⟩
    rw [hcore]; exact hUcore ⟨shrinkU u,hShrinkOpen u,rfl⟩
  obtain ⟨ρ,b,F,hρ0,hρ1,hFext,hFc,hFrsub,hFrU,_⟩ := cdxS2P2_shrink_cap_full_and_boundary Cᵢ hUo hUo hCU
    ((image_subset_range _ _).trans hCU)
  let shrink (p : StandardHandle) : StandardHandle :=
    (shrinkU p.1,⟨ρ • p.2.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg hρ0.le]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2,norm_nonneg (p.2 : Euc2),hρ1])⟩)
  have hFr (p : StandardHandle) : F.disc.framing p = F₀.framing (shrink p) := by
    rw [← F.disc.extMap_eq,hFext,hext,← F₀.extMap_eq]
    simp [affDisc4D,handleToEuc4,shrink,shrinkU,hC0]
  have hInj : Injective F.disc.framing := by
    intro p q he
    rw [hFr,hFr] at he
    have he' := P1.hF_inj h he
    exact Prod.ext
      (Subtype.ext (smul_right_injective Euc2 ha.ne' (congrArg (fun w : StandardHandle => w.1.1) he')))
      (Subtype.ext (smul_right_injective Euc2 hρ0.ne' (congrArg (fun w : StandardHandle => w.2.1) he')))
  refine ⟨b,F.disc,hInj,F.bij_fderiv,?_,?_,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact ⟨shrink p,(hFr p).symm⟩
  · intro u; exact (hFc u).trans (hcore u)
  · intro u
    unfold discCoreMap4D
    rw [hFext,hext]
    simp [affDisc4D,hC0,F₀]
  · rintro _ ⟨⟨p,rfl⟩,hb⟩
    obtain ⟨q,hq,he⟩ := hUbase ⟨hFrU (mem_range_self p),hb⟩
    have hpq : shrink p = (q,⟨0,mem_closedBall_self zero_le_one⟩) := P1.hF_inj h ((hFr p).symm.trans he.symm)
    have hnormal : ρ • p.2.1 = 0 := congrArg (fun w : StandardHandle => w.2.1) hpq
    have hp0 : p.2.1 = 0 := (smul_eq_zero.mp hnormal).resolve_left hρ0.ne'
    have hp' : p = (p.1,⟨0,mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hp0)
    exact ⟨p.1,by change F.disc.framing (p.1,⟨0,mem_closedBall_self zero_le_one⟩) = F.disc.framing p; rw [← hp']⟩

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_rich_inner_patch_clear
