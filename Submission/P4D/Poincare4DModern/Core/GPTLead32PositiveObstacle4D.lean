import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_02B_LegalPositiveGenusWitness4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Every actual parallel branch has a nonempty prescribed core obstacle,
even at the index of that very branch. -/
theorem gpt32_actual_core_obstacle_nonempty
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    (s2bZcore sep x).Nonempty := by
  let u : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  exact ⟨(sep.M_A1 x.1).disc.core u, Or.inr
    (Set.mem_iUnion.mpr ⟨x.1, Or.inl ⟨u, rfl⟩⟩)⟩

/-- Concrete two-cap test with a whole nonempty framed base protected, with the
original puncture and partner surviving the enlargement of the obstacles. -/
theorem gpt32_euc4_positive_with_protected_base :
    ∃ (b : Bool → FramedDiskBoundary Euc4 ∅) (C₀ : ∀ x, SmoothCap4D (b x))
      (bBase : FramedDiskBoundary Euc4 ∅) (B : SmoothCap4D bBase),
      let Z := Set.range B.disc.framing
      let O := Set.range (b false).map ∪ Set.range (b true).map
      Z.Nonempty ∧ Nonempty (CaseASepBBCrossingSlabCert C₀ true false) ∧
      ∃ (G : Extra05EGenericCapFamily b C₀ childALead_euc4StandardOrientation
            (O ∪ Z) (fun _ => Z)) (Sel : Extra05EPunctureSelection G),
        (∀ x (u : Sel.P x), (Sel.partner x u).1 = false) ∧
        (Sel.P true).Nonempty ∧ 0 < (Sel.P true).card := by
  obtain ⟨b, C₀, bBase, B, hFree, hSlab, ⟨G, Sel, hA, hp, hCard⟩, _⟩ :=
    childALead_euc4_concrete_positive_genus_caseA_witness
  let Z := Set.range B.disc.framing
  let O := Set.range (b false).map ∪ Set.range (b true).map
  have safe (x : Bool) : Disjoint (Set.range (G.C x).disc.core) Z := by
    apply hFree.symm.mono_left
    have sub := (G.C x).disc.range_core_subset.trans (G.sub x)
    cases x
    · exact sub.trans Set.subset_union_left
    · exact sub.trans Set.subset_union_right
  let H : Extra05EGenericCapFamily b C₀ childALead_euc4StandardOrientation
      (O ∪ Z) (fun _ => Z) :=
    { G with
      open_disj := fun x u hu h => h.elim (G.open_disj x u hu)
        (Set.disjoint_left.mp (safe x) ⟨u, rfl⟩)
      core_disj := safe }
  let S : Extra05EPunctureSelection H := { Sel with }
  let u : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  exact ⟨b, C₀, bBase, B, ⟨_, (⟨(u,u), rfl⟩ : B.disc.framing (u,u) ∈ Z)⟩,
    hSlab, H, S, hA, hp, hCard⟩

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.gpt32_euc4_positive_with_protected_base
#print axioms Poincare4DModern.Core.gpt32_actual_core_obstacle_nonempty
