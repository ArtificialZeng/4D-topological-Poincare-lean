import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_48A_LowCoreSweepCapObstruction4D

/-! The full-sweep linking obstruction is invariant under arbitrary
ambient homeomorphisms fixing the B attaching core, without any
coordinate, differentiability, support, or displacement restriction.
It does not apply to arbitrary nonisotopic punctured tori or deleted
patches containing the forced intersection. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section General
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {K : Set M}

/-- No relative ambient move of the *complete* explicit low sweep
can remove its intersection with any continuous B filling. -/
theorem cdxUltra25_relativeLowSweep_hits_every_B_filling
    (C : SmoothChart4D M K) (hC : 4*C.scale ≤ C.radius) (α : ℝ)
    (H : M ≃ₜ M)
    (hFix : ∀ w : BoundaryS1,
      H (C.scaledEmbed (swarmModelMeridianB.core (boundaryS1ToD2 w))) =
        C.scaledEmbed (swarmModelMeridianB.core (boundaryS1ToD2 w)))
    (F : C(ClosedD2,M))
    (hB : ∀ w : BoundaryS1, F (boundaryS1ToD2 w) =
       C.scaledEmbed (swarmModelMeridianB.core (boundaryS1ToD2 w))) :
    (Set.range F ∩ H '' (C.scaledEmbed '' (cdxUltra25_lowSweep α ''
      (sphere (0:Euc 2) 1 ×ˢ sphere (0:Euc 2) 1)))).Nonempty := by
  let F' : C(ClosedD2,M) := ⟨H.symm ∘ F,H.symm.continuous.comp F.continuous⟩
  have hB' (w : BoundaryS1) : F' (boundaryS1ToD2 w) =
       C.scaledEmbed (swarmModelMeridianB.core (boundaryS1ToD2 w)) := by
    change H.symm (F (boundaryS1ToD2 w)) = _
    exact (congrArg H.symm ((hB w).trans (hFix w).symm)).trans (H.symm_apply_apply _)
  obtain ⟨x,⟨u,hu⟩,hx⟩ := cdxUltra25_lowSweep_hits_every_B_filling C hC α F' hB'
  refine ⟨F u,⟨u,rfl⟩,x,hx,?_⟩
  rw [← hu]
  exact H.apply_symm_apply _
end General

section Actual
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_branch η_r1 η_body : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- The V3 rejection survives arbitrary homeomorphisms of the full
low sweep that fix the full prepared B attaching region pointwise.
No assumption on the actual B core's location or push-off map. -/
theorem cdxUltra25_no_v3_of_relativeLowSweep
    (S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (l m : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (α : ℝ)
    (H : M ≃ₜ M)
    (hFix : ∀ p ∈ Set.range (preparedCapBoundary (Qv.Q.transverseSurface m)
      (extra05_capBIdx Qv m)).map, H p = p)
    (hSub : H '' ((Qv.Q.cornerChart m).chart.scaledEmbed ''
      (cdxUltra25_lowSweep α '' (sphere (0:Euc 2) 1 ×ˢ sphere (0:Euc 2) 1))) ⊆
      (S2.GA l j).bodyCarrier ∪ (S2.GB l j).bodyCarrier) :
    IsEmpty (V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2) := by
  refine ⟨fun W => ?_⟩
  let C := (Qv.Q.cornerChart m).chart
  have hB (w : BoundaryS1) : (W.toV2.M_B m).disc.core (boundaryS1ToD2 w) =
      C.scaledEmbed (swarmModelMeridianB.core (boundaryS1ToD2 w)) :=
    W.toV2.validMB.hCollar m (boundaryS1ToD2 w,⟨0,mem_closedBall_self zero_le_one⟩)
      (by change (1/2:ℝ) ≤ ‖w.1‖; rw [mem_sphere_zero_iff_norm.mp w.2]; norm_num)
  have hFix' (w : BoundaryS1) : H (C.scaledEmbed (swarmModelMeridianB.core (boundaryS1ToD2 w))) =
      C.scaledEmbed (swarmModelMeridianB.core (boundaryS1ToD2 w)) := by
    rw [← hB w]
    apply hFix
    rw [(W.toV2.M_B m).disc.core_agrees_boundary]
    exact ⟨_,rfl⟩
  obtain ⟨p,hp,hps⟩ := cdxUltra25_relativeLowSweep_hits_every_B_filling C
    (Qv.Q.cornerChart m).scale_four.le α H hFix' (W.toV2.M_B m).disc.core hB
  have hpobs : p ∈ SwarmV5.swarmRound2ExactDualCore Qv m (W.toV2.M_B m) := Or.inr hp
  rcases hSub hps with hA|hB'
  · exact Set.disjoint_left.mp (W.toV2.hS2Body_clear_exact m l j).1 hA hpobs
  · exact Set.disjoint_left.mp (W.toV2.hS2Body_clear_exact m l j).2 hB' hpobs
end Actual

#print axioms cdxUltra25_relativeLowSweep_hits_every_B_filling
#print axioms cdxUltra25_no_v3_of_relativeLowSweep
end Poincare4DModern.Core
