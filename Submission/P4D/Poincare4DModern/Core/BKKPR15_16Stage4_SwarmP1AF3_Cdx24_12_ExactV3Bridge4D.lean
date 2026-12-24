import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_11_ParTorSweepAssembly4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Sufficient missing input-side strengthening for the frozen, universally quantified Stage-1
handoff. Mere existence of one closed-local-fill handoff is not this assertion. -/
def Cdx24Stage1ClosedLocForce : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∃ Z : Set M, IsClosed Z ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z) ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z) ∧
      ∀ (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
        (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3 ε Z S1 → V0Stage1ClosedLocalFillClear S1

/-- Sufficient missing output-side repair. It may change the cap data, but has to return the
original separated-cap bundle, including its full all-parameter parallel-torus condition. -/
def Cdx24RestoreSeparatedCaps : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (oc : Sub24OutwardCaps Qv hLift) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift oc S1 →
      Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)

/-- Exact frozen V3 conclusion from the NoPar pipeline plus explicit input and output repairs.
This proves an implication, not either repair premise. -/
theorem cdx24_sub24_v3_of_noPar_and_repairs
    (hNoPar : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar)
    (hClosedLoc : Cdx24Stage1ClosedLocForce)
    (hRestore : Cdx24RestoreSeparatedCaps) :
    V0Sub2_4_Round1CapSeparation_V3 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe
  obtain ⟨Z₀, hZ₀_cl, hZ₀_w, hZ₀_c, hBuild⟩ := hNoPar η_fill Qv hLift hFull oc probe
  obtain ⟨Z₁, hZ₁_cl, hZ₁_w, hZ₁_c, hForce⟩ := hClosedLoc η_fill Qv hLift hFull
  refine ⟨Z₀ ∪ Z₁, hZ₀_cl.union hZ₁_cl, fun k => (hZ₀_w k).union_right (hZ₁_w k),
    fun k => (hZ₀_c k).union_right (hZ₁_c k), ?_⟩
  intro ε hε hεA S1 hClear F pair Z_slab hZs_cl hZs_disj hZs_disc
  have hClear₀ : V0Stage1ClearV3 ε
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv ∪ Z₀) S1 :=
    v0Stage1ClearV3_mono_Z (Set.union_subset_union_right _ Set.subset_union_left) hClear
  have hClear₁ : V0Stage1ClearV3 ε Z₁ S1 :=
    v0Stage1ClearV3_mono_Z (Set.subset_union_right.trans Set.subset_union_right) hClear
  have hClearCL : V0Stage1ClearV3_ClosedLoc ε
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv ∪ Z₀) S1 :=
    ⟨hClear₀, hForce ε S1 hClear₁⟩
  obtain ⟨sep⟩ := hBuild hε hεA S1 hClearCL pair Z_slab hZs_cl hZs_disj hZs_disc
  exact hRestore η_fill Qv hLift hFull oc S1 sep

theorem cdx24_sub24_v3_of_wallPreclear_and_repairs
    (hW : Cdx24TwoWallPreclear)
    (hClosedLoc : Cdx24Stage1ClosedLocForce)
    (hRestore : Cdx24RestoreSeparatedCaps) :
    V0Sub2_4_Round1CapSeparation_V3 :=
  cdx24_sub24_v3_of_noPar_and_repairs (cdx24_closedLoc_noPar_of_wallPreclear hW) hClosedLoc hRestore

#print axioms cdx24_sub24_v3_of_noPar_and_repairs
#print axioms cdx24_sub24_v3_of_wallPreclear_and_repairs
end Poincare4DModern.Core
