import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_07_RichCoreToFraming4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03D2_Stage3ClearWithSlots4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Rich P3: actual slot splitting and the extra planar guard

Uses only the supplied concrete height-two slot. The additional positive
dual disc hits the regular Stage-3 surface at one known planar point;
the split packet avoids that point by construction.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private p181_03a2_planeInclusion_mem_regInt p181_03a2_rem34_sub_chart from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03D2_Stage3ClearWithSlots4D

section SlotGuard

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

variable (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
variable (h : P181S3PlusHdl P1.T6₁ P1.dec₁)

def cdxS1_richPosGuard : ℂ :=
  P1.z_patch h ⟨P1.u₀ h, ball_subset_closedBall (P1.hu₀_open h)⟩

theorem cdxS1_richPosGuard_mem :
    cdxS1_richPosGuard P1 h ∈ ball (0 : ℂ) 1 ∩
      ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.remainingPlane (closedDisk 2) :=
  (P1.hz_props h _).1

theorem cdxS1_richPosGuard_hit :
    (P1.D_pos3 h).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
      (P1.T6₁ h.1).Φ
        (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization
          (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion
            (cdxS1_richPosGuard P1 h))) := by
  rw [P1.hDpos3_hit0 h]
  exact ((P1.F_patch h).extMap_eq
    (⟨P1.u₀ h, ball_subset_closedBall (P1.hu₀_open h)⟩,
      ⟨0,mem_closedBall_self zero_le_one⟩)).trans
    (P1.hz_props h _).2

theorem cdxS1_rich_patchCore_sub_regular :
    range (P1.F_patch h).core ⊆
      (P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
        ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.regularInterior) := by
  rintro _ ⟨u,rfl⟩
  let S := ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface
  have hz := (P1.hz_props h u).1
  have hz' : P1.z_patch h u ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4)) := by
    refine ⟨hz.1, ?_⟩
    rw [S.sites.remainingPlane_iff]
    intro p hp hu
    exact S.sites.remainingPlane_iff.mp hz.2 p hp
      (closedDisk_mem.mpr ((closedDisk_mem.mp hu).trans (by norm_num)))
  exact ⟨_, ⟨_,p181_03a2_planeInclusion_mem_regInt S hz',rfl⟩,(P1.hz_props h u).2.symm⟩

theorem cdxS1_rich_r3_sub_base :
    (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image ⊆
      (P1.T6₁ h.1).baseCarrier := by
  let T6 := P1.T6₁ h.1
  let dec := P1.dec₁ h.1
  rintro _ ⟨x,hx,rfl⟩
  refine Or.inl ⟨x,Or.inl ?_,rfl⟩
  rw [dec.eq₁]
  refine Tower.child_subset _ h.2.1 ?_
  rw [dec.eq₂ h.2.1]
  refine Tower.child_subset _ h.2.2.1 ?_
  rw [dec.eq₃ h.2.1 h.2.2.1]
  exact (dec.r₃ h.2.1 h.2.2.1).body.trans (Tower.stage _) hx

theorem cdxS1_richPosDisc_inter_r3 :
    range (P1.D_pos3 h).disc.core ∩
      (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image =
    {(P1.D_pos3 h).disc.core ⟨0, mem_closedBall_self zero_le_one⟩} := by
  apply subset_antisymm
  · rintro _ ⟨⟨x,rfl⟩,hx⟩
    rw [P1.hDpos3_core_inter_base h x (cdxS1_rich_r3_sub_base P1 h hx)]
    exact mem_singleton _
  · intro y hy
    rw [mem_singleton_iff] at hy
    subst y
    refine ⟨mem_range_self _,?_⟩
    rw [cdxS1_richPosGuard_hit]
    let S := ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface
    have hreg : S.sites.planeInclusion (cdxS1_richPosGuard P1 h) ∈ S.sites.regularInterior := by
      have hz := cdxS1_richPosGuard_mem P1 h
      refine p181_03a2_planeInclusion_mem_regInt S ⟨hz.1,?_⟩
      rw [S.sites.remainingPlane_iff]
      intro p hp hu
      exact S.sites.remainingPlane_iff.mp hz.2 p hp
        (closedDisk_mem.mpr ((closedDisk_mem.mp hu).trans (by norm_num)))
    exact ⟨_, ⟨_,hreg.1.1,rfl⟩,rfl⟩

theorem cdxS1_richPosDisc_disj_base_nonReg :
    Disjoint (range (P1.D_pos3 h).disc.core)
      ((P1.T6₁ h.1).baseCarrier \
        (P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
          ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.regularInterior)) := by
  rw [disjoint_left]
  rintro _ ⟨u,rfl⟩ ⟨hb,hn⟩
  apply hn
  rw [P1.hDpos3_core_inter_base h u hb,P1.hDpos3_hit0 h]
  exact cdxS1_rich_patchCore_sub_regular P1 h
    ⟨⟨P1.u₀ h, ball_subset_closedBall (P1.hu₀_open h)⟩,
      (P1.F_patch h).extMap_eq
        (⟨P1.u₀ h,ball_subset_closedBall (P1.hu₀_open h)⟩,
          ⟨0,mem_closedBall_self zero_le_one⟩) |>.symm⟩

theorem cdxS1_richSlot_disj_foreignSlot
    (h' : P181S3PlusHdl P1.T6₁ P1.dec₁) (hne : h ≠ h') :
    Disjoint (P1.slot_r3 h).closedCarrier (P1.slot_r3 h').closedCarrier :=
  (P1.hWh_pw hne).mono (P1.slot_r3 h).closedCarrier_sub_U
    (P1.slot_r3 h').closedCarrier_sub_U

/-- The actual slot splits against the post-push cap, its boundary,
the clean room and the reserved height-three dual disc. The one
additional planar guard center cannot equal any split meridian center. -/
theorem cdxS1_rich_slot_split_for_cap
    {b : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b)
    (K_keep : Set M) (hK : IsClosed K_keep)
    (hSlotK : Disjoint (P1.slot_r3 h).closedCarrier K_keep)
    (hSlotC : Disjoint (P1.slot_r3 h).closedCarrier (range C.disc.core))
    (hSlotB : Disjoint (P1.slot_r3 h).closedCarrier (range b.map))
    (N : ℕ) :
    let Z := K_keep ∪ range b.map ∪ range C.disc.core ∪ closure (P1.U_A1 h) ∪
      range (P1.D_pos3 h).disc.core
    ∃ DS : P1BStep3SurfaceDualSpheres P.orient OG.obstacleWExt
      ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface (P1.T6₁ h.1).Φ (P1.W_h h) Z N,
      (∀ q : Fin N, cdxS1_richPosGuard P1 h ≠
        DS.z_patch ⟨DS.x_end q, ball_subset_closedBall (DS.x_end_open q)⟩) ∧
      (∀ q : Fin N, Disjoint (range C.disc.core)
        (range (DS.Δ0 q).disc.framing ∪ range (DS.M0 q).disc.framing ∪ DS.V_seam q)) := by
  intro Z
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  have hZ : IsClosed Z :=
    (((hK.union (isCompact_range b.isEmbedding.continuous).isClosed).union
      (isCompact_range C.disc.core.continuous).isClosed).union isClosed_closure).union
      (isCompact_range (P1.D_pos3 h).disc.core.continuous).isClosed
  have hS : Disjoint (P1.slot_r3 h).closedCarrier Z :=
    (((hSlotK.union_right hSlotB).union_right hSlotC).union_right
      (P1.hSlot_disj_UA1 h)).union_right (P1.hSlot_disj_Dpos3 h)
  obtain ⟨DS⟩ := (P1.slot_r3 h).split hZ hS N
  refine ⟨DS,?_,?_⟩
  · intro q heq
    let v : ClosedD2 := ⟨DS.x_end q,ball_subset_closedBall (DS.x_end_open q)⟩
    have hx : DS.F_patch.core v ∈ range (P1.D_pos3 h).disc.core := by
      rw [(DS.z_props v).2,← heq,← cdxS1_richPosGuard_hit P1 h]
      exact mem_range_self _
    exact (DS.F_range_sub (DS.F_patch.range_core_subset (mem_range_self v))).2 (Or.inr hx)
  · intro q
    exact disjoint_left.mpr fun x hx hy => (DS.sp_sub q hy).2 (Or.inl (Or.inl (Or.inr hx)))

end SlotGuard

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_richPosGuard_mem
#print axioms Poincare4DModern.Core.cdxS1_richPosGuard_hit
#print axioms Poincare4DModern.Core.cdxS1_rich_patchCore_sub_regular
#print axioms Poincare4DModern.Core.cdxS1_rich_r3_sub_base
#print axioms Poincare4DModern.Core.cdxS1_richPosDisc_inter_r3
#print axioms Poincare4DModern.Core.cdxS1_richPosDisc_disj_base_nonReg
#print axioms Poincare4DModern.Core.cdxS1_richSlot_disj_foreignSlot
#print axioms Poincare4DModern.Core.cdxS1_rich_slot_split_for_cap
