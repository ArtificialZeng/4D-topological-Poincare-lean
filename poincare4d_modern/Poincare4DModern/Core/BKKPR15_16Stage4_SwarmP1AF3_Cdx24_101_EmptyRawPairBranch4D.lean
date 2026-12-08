import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_100_RawCorridorSelection4D

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {Z_slab : Set M} {C0 : Sub24Stage0CleanFamily η_fill Qv hLift oc S1 Z_slab}
  {B : S24CStepBRawCollars η_fill Qv hLift oc S1 Z_slab C0}

/-- When the actual raw-pair index is empty, no Stage-1 clearing or
guarded-route geometric premise is needed. This treats a legal branch,
not the general existence of raw-pair-free data. -/
theorem cdx24_exact_sep_of_empty_raw_pairs
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε oc.toF3S2.clean.carrierUnion S1)
    (hZcl : IsClosed Z_slab) (hZdisj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    (hEmpty : IsEmpty B.Idx) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) := by
  let SC : S24CStepCClearedFills η_fill Qv hLift oc S1 Z_slab C0 B ∅ := {
    f_core := fun i => (hEmpty.false i).elim
    hf_cont := fun i => (hEmpty.false i).elim
    hf_bdry := fun i => (hEmpty.false i).elim
    hf_disj := fun i => (hEmpty.false i).elim
    hf_shell := fun i => (hEmpty.false i).elim
  }
  exact cdx24_exact_sep_of_stepC_vertical hFull hClear hZcl hZdisj
    isClosed_empty (Set.empty_subset _) SC (fun i => (hEmpty.false i).elim)

/-- This exact-output case allows arbitrary positive genus with local fills,
provided no actual parallel-torus puncture was chosen. -/
theorem cdx24_exact_sep_of_allLocal_raw
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε oc.toF3S2.clean.carrierUnion S1)
    (hZcl : IsClosed Z_slab) (hZdisj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift oc S1 Z_slab)
    (hLocal : ∀ l j, ¬ S1.isParTorus l j) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) := by
  obtain ⟨B⟩ := s24c_stageB_collar_and_raw_fill Qv hLift hFull oc S1 hClear C0
  apply cdx24_exact_sep_of_empty_raw_pairs (B := B) hFull hClear hZcl hZdisj
  refine ⟨fun i => ?_⟩
  exact hLocal (B.parIdx i).1.1 (B.parIdx i).1.2.1 (B.parIdx i).1.2.2

/-- Even if actual parallel tori are present, base/parallel core-disjoint
Stage-0 caps have no raw Whitney obligations and exact separation follows. -/
theorem cdx24_exact_sep_of_basePar_core_disjoint
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε oc.toF3S2.clean.carrierUnion S1)
    (hZcl : IsClosed Z_slab) (hZdisj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    (hDisj : ∀ α c, Disjoint (Set.range (sub24_baseCap0 oc α).disc.core)
      (Set.range (C0.C_par c).disc.core)) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) := by
  obtain ⟨B⟩ := s24c_stageB_collar_and_raw_fill Qv hLift hFull oc S1 hClear C0
  apply cdx24_exact_sep_of_empty_raw_pairs (B := B) hFull hClear hZcl hZdisj
  refine ⟨fun i => ?_⟩
  exact Set.disjoint_left.mp (hDisj (B.baseIdx i) (B.parIdx i))
    ⟨B.vPos i,rfl⟩ ⟨B.uPos i,B.hHitPos i⟩

end
#print axioms cdx24_exact_sep_of_empty_raw_pairs
#print axioms cdx24_exact_sep_of_allLocal_raw
#print axioms cdx24_exact_sep_of_basePar_core_disjoint
end Poincare4DModern.Core
