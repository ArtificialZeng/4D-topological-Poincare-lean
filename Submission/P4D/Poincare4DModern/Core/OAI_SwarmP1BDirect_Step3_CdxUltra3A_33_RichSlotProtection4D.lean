import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_32_RichCleanCoreReduction4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03D2_Stage3ClearWithSlots4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Static protection of live Stage-3 slots and exterior duals

These lemmas identify the actual protected carriers and their exceptional
points on the base. They are intended for the finite push-down/clearing
induction, not for unrestricted obstacle factories.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private p181_03a2_planeInclusion_mem_regInt p181_03a2_rem2_sub_rem34 from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03D2_Stage3ClearWithSlots4D

section RichSlotProtection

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

abbrev CdxUltra3ARichHdl (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) :=
  P181S3PlusHdl P1.T6₁ P1.dec₁

def cdxUltra3A_richDpos3Center
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (h : CdxUltra3ARichHdl P1) : ℂ :=
  P1.z_patch h ⟨P1.u₀ h, ball_subset_closedBall (P1.hu₀_open h)⟩

theorem cdxUltra3A_richDpos3_center_props
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (h : CdxUltra3ARichHdl P1) :
    let S := (P1.dec₁ h.1).r₃ h.2.1 h.2.2.1
    let z := cdxUltra3A_richDpos3Center P1 h
    z ∈ ball (0 : ℂ) 1 ∩ S.surface.sites.remainingPlane (closedDisk 2) ∧
    (P1.D_pos3 h).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
      (P1.T6₁ h.1).Φ (S.surface.parametrization (S.surface.sites.planeInclusion z)) := by
  intro S z
  obtain ⟨hz, hcore⟩ := P1.hz_props h ⟨P1.u₀ h, ball_subset_closedBall (P1.hu₀_open h)⟩
  refine ⟨hz, ?_⟩
  rw [P1.hDpos3_hit0 h]
  change discCoreMap4D (P1.F_patch h) (↑(⟨P1.u₀ h, ball_subset_closedBall (P1.hu₀_open h)⟩ : ClosedD2)) = _
  rw [discCoreMap4D_eq_core]
  exact hcore

theorem cdxUltra3A_richDpos3_base_inter
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (h : CdxUltra3ARichHdl P1) :
    let S := (P1.dec₁ h.1).r₃ h.2.1 h.2.2.1
    let z := cdxUltra3A_richDpos3Center P1 h
    range (P1.D_pos3 h).disc.core ∩ (P1.T6₁ h.1).baseCarrier ⊆
    {(P1.T6₁ h.1).Φ (S.surface.parametrization (S.surface.sites.planeInclusion z))} := by
  intro S z
  rintro y ⟨⟨x, rfl⟩, hyB⟩
  rw [P1.hDpos3_core_inter_base h x hyB]
  exact (cdxUltra3A_richDpos3_center_props P1 h).2

theorem cdxUltra3A_richDpos3_disj_base_nonReg
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (h : CdxUltra3ARichHdl P1) :
    let S3 := (P1.dec₁ h.1).r₃ h.2.1 h.2.2.1
    Disjoint (range (P1.D_pos3 h).disc.core)
      ((P1.T6₁ h.1).baseCarrier \
        (P1.T6₁ h.1).Φ '' (S3.surface.parametrization '' S3.surface.sites.regularInterior)) := by
  intro S3
  rw [disjoint_left]
  intro x hx hB
  obtain ⟨hz, _⟩ := cdxUltra3A_richDpos3_center_props P1 h
  have hReg : S3.surface.sites.planeInclusion (cdxUltra3A_richDpos3Center P1 h) ∈
      S3.surface.sites.regularInterior :=
    p181_03a2_planeInclusion_mem_regInt S3.surface ⟨hz.1, p181_03a2_rem2_sub_rem34 _ hz.2⟩
  have hEq := cdxUltra3A_richDpos3_base_inter P1 h ⟨hx, hB.1⟩
  rw [mem_singleton_iff] at hEq
  exact hB.2 (hEq.symm ▸ mem_image_of_mem _ (mem_image_of_mem _ hReg))

/-- All live slots are contained in their private, pairwise disjoint rooms;
they avoid the initial raw spheres and every positive terminal cap. -/
theorem cdxUltra3A_richSlot_static
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) :
    (∀ h k i₁, Disjoint (P1.slot_r3 h).closedCarrier (P1.S_raw_thin k i₁).closedCarrier) ∧
    (∀ h k t, Disjoint (P1.slot_r3 h).closedCarrier (range (P1.cap7_pos k t).disc.disc.core)) ∧
    Pairwise (fun h₁ h₂ => Disjoint (P1.slot_r3 h₁).closedCarrier (P1.slot_r3 h₂).closedCarrier) ∧
    (∀ h₁ h₂, Disjoint (P1.slot_r3 h₁).closedCarrier (closure (P1.U_A1 h₂))) ∧
    (∀ h₁ h₂, Disjoint (P1.slot_r3 h₁).closedCarrier (range (P1.D_pos3 h₂).disc.core)) := by
  refine ⟨
    fun h k i₁ => (P1.hWh_disj_Sraw h k i₁).mono_left (P1.slot_r3 h).closedCarrier_sub_U,
    fun h k t => (P1.hWh_disj_cap7 h k t).mono_left (P1.slot_r3 h).closedCarrier_sub_U,
    fun h₁ h₂ hne => (P1.hWh_pw hne).mono (P1.slot_r3 h₁).closedCarrier_sub_U (P1.slot_r3 h₂).closedCarrier_sub_U,
    fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩
  · by_cases hEq : h₁ = h₂
    · subst hEq; exact P1.hSlot_disj_UA1 h₁
    · exact (P1.hWh_pw hEq).mono (P1.slot_r3 h₁).closedCarrier_sub_U
        ((P1.hUA1_cl_sub h₂).trans sdiff_subset)
  · by_cases hEq : h₁ = h₂
    · subst hEq; exact P1.hSlot_disj_Dpos3 h₁
    · exact (P1.hWh_pw hEq).mono (P1.slot_r3 h₁).closedCarrier_sub_U
        ((P1.D_pos3 h₂).disc.range_core_subset.trans ((P1.hDpos3_sub_Vext h₂).trans (P1.hVext_sub_W h₂)))

theorem cdxUltra3A_richSlot_iUnion_closed
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) :
    IsClosed (⋃ h, (P1.slot_r3 h).closedCarrier) := by
  have hLF : LocallyFinite (fun h => (P1.slot_r3 h).closedCarrier) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁
      (I := fun l => Σ i₁ : (P1.dec₁ l).r₁.Outlet, {i₂ : ((P1.dec₁ l).r₂ i₁).Outlet // (P1.dec₁ l).isPlus2 i₂ = true})
      (m_eps := 0) (m_del := 1) (by omega) (by omega)
      (fun l p => (P1.slot_r3 ⟨l,p⟩).closedCarrier) (fun l p x hx =>
        p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ l)
          (P1.hWh_sub_H5U ⟨l,p⟩ ((P1.slot_r3 ⟨l,p⟩).closedCarrier_sub_U hx)))
  exact hLF.isClosed_iUnion fun h => (P1.slot_r3 h).isCompact_closedCarrier.isClosed

end RichSlotProtection
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_richDpos3_center_props
#print axioms Poincare4DModern.Core.cdxUltra3A_richDpos3_base_inter
#print axioms Poincare4DModern.Core.cdxUltra3A_richDpos3_disj_base_nonReg
#print axioms Poincare4DModern.Core.cdxUltra3A_richSlot_static
#print axioms Poincare4DModern.Core.cdxUltra3A_richSlot_iUnion_closed
