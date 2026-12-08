import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_48A_LowCoreSweepCapObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_49C_LowSweepLiftClear4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStage2FillTransfer4D_V5

/-! The full low-sweep linking obstruction survives moving the B rim in
its actual complement. In particular, ambient moves need not fix the
prepared B wall pointwise: sufficiently small motion of the inverse
homeomorphism on the B rim alone is enough. This does not fill the hole
in a punctured sweep. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section General
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M}

def cdxUltra25_lowSweepLift (C : SmoothChart4D M K) (α : ℝ) : Set M :=
  C.scaledEmbed '' cdxUltra25_lowSweepSet α

theorem cdxUltra25_lowSweepLift_compact
    (C : SmoothChart4D M K) (hC : 4*C.scale ≤ C.radius) (α : ℝ) :
    IsCompact (cdxUltra25_lowSweepLift C α) := by
  have hDom : IsCompact cdxUltra25_lowSweepDomain :=
    (isCompact_sphere (0:Euc2) 1).prod (isCompact_sphere (0:Euc2) 1)
  have hSet : IsCompact (cdxUltra25_lowSweepSet α) :=
    hDom.image (cdxUltra25_lowSweep_contDiff α).continuous
  exact hSet.image_of_continuousOn ((C.scaledEmbed_continuousOn hC).mono
    ((cdxUltra25_lowSweepSet_sub_ball4 α).trans ball_subset_closedBall))

def cdxUltra25_Brim (C : SmoothChart4D M K) (hC : 4*C.scale ≤ C.radius) :
    C(BoundaryS1,M) :=
  ⟨fun w => C.scaledEmbed (swarmModelMeridianB.core (boundaryS1ToD2 w)),
    (C.scaledEmbed_continuousOn hC).comp_continuous
      (swarmModelMeridianB.core.continuous.comp continuous_boundaryS1ToD2)
      (fun w => ball_subset_closedBall (ball_subset_ball (by norm_num : (2:ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2
          (swarmModelMeridianB.range_core_subset ⟨boundaryS1ToD2 w,rfl⟩))))⟩

theorem cdxUltra25_Brim_avoids_lowSweep
    (C : SmoothChart4D M K) (hC : 4*C.scale ≤ C.radius) (α : ℝ)
    (w : BoundaryS1) : cdxUltra25_Brim C hC w ∉ cdxUltra25_lowSweepLift C α := by
  rintro ⟨z,⟨p,hp,rfl⟩,he⟩
  have h1 := mem_sphere_zero_iff_norm.mp hp.1
  have h2 := mem_sphere_zero_iff_norm.mp hp.2
  have hz4 := ball_subset_closedBall (cdxUltra25_lowSweep_ball4 α p h1 h2)
  have hw4 : swarmModelMeridianB.core (boundaryS1ToD2 w) ∈ closedBall (0:Euc4) 4 :=
    ball_subset_closedBall (ball_subset_ball (by norm_num : (2:ℝ) ≤ 4)
      (swarmModelMeridianB_framing_subset_ball2
        (swarmModelMeridianB.range_core_subset ⟨_,rfl⟩)))
  have heq := C.scaledEmbed_injOn hC hz4 hw4 he
  apply cdxUltra25_lowSweep_clear_slab α p h1 h2
  refine ⟨(boundaryS1ToD2 w,⟨0,mem_closedBall_self zero_le_one⟩),⟨?_,rfl⟩,heq.symm⟩
  change (1/2:ℝ) ≤ ‖w.1‖
  rw [mem_sphere_zero_iff_norm.mp w.2]
  norm_num

/-- A B filling whose boundary is homotopic to the canonical B rim in
the complement of the full sweep cannot avoid the sweep. -/
theorem cdxUltra25_lowSweep_hits_B_filling_of_rim_homotopy
    (C : SmoothChart4D M K) (hC : 4*C.scale ≤ C.radius) (α : ℝ)
    (F : C(ClosedD2,M)) (H : C(unitInterval × BoundaryS1,M))
    (h0 : ∀ w, H (0,w) = cdxUltra25_Brim C hC w)
    (h1 : ∀ w, H (1,w) = F (boundaryS1ToD2 w))
    (hAvoid : Disjoint (Set.range H) (cdxUltra25_lowSweepLift C α)) :
    (Set.range F ∩ cdxUltra25_lowSweepLift C α).Nonempty := by
  obtain ⟨D,hD,hsub⟩ := SwarmV5.swarm_glue_disc_and_boundary_homotopy
    F (cdxUltra25_Brim C hC) H h0 h1
  obtain ⟨p,⟨u,hu⟩,hp⟩ := cdxUltra25_lowSweep_hits_every_B_filling C hC α D hD
  change p ∈ cdxUltra25_lowSweepLift C α at hp
  rcases hsub u with hF | hH
  · exact ⟨p,hu ▸ hF,hp⟩
  · exact False.elim (Set.disjoint_left.mp hAvoid (hu ▸ hH) hp)

/-- A uniform positive metric tolerance on the B rim suffices; there is
no restriction on the image of the filling, which may leave the chart. -/
theorem cdxUltra25_lowSweep_hits_B_filling_of_close_rim
    (C : SmoothChart4D M K) (hC : 4*C.scale ≤ C.radius) (α : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : C(ClosedD2,M),
      (∀ w : BoundaryS1, dist (F (boundaryS1ToD2 w)) (cdxUltra25_Brim C hC w) < ε) →
      (Set.range F ∩ cdxUltra25_lowSweepLift C α).Nonempty := by
  let γ := cdxUltra25_Brim C hC
  let W := (cdxUltra25_lowSweepLift C α)ᶜ
  have hW : IsOpen W := (cdxUltra25_lowSweepLift_compact C hC α).isClosed.isOpen_compl
  let δ : ControlRadius := ⟨fun _ => 1,continuous_const,fun _ => zero_lt_one⟩
  obtain ⟨ε,hε,hH⟩ :=
    Poincare4DModern.Outer.exists_close_loop_homotopy_manifold
      (r := fun _ : M => (0 : HalfLine)) continuous_const (δ := δ)
      hW γ (cdxUltra25_Brim_avoids_lowSweep C hC α)
  refine ⟨ε,hε,?_⟩
  intro F hF
  let γ' : C(BoundaryS1,M) := ⟨fun w => F (boundaryS1ToD2 w),
    F.continuous.comp continuous_boundaryS1ToD2⟩
  obtain ⟨H,h0,h1,hW',_⟩ := hH γ' hF
  apply cdxUltra25_lowSweep_hits_B_filling_of_rim_homotopy C hC α F H h0 h1
  rw [Set.disjoint_left]
  rintro p ⟨⟨s,w⟩,rfl⟩ hp
  exact hW' s w hp

/-- Arbitrarily large ambient moves away from a small metric neighborhood
of the B rim cannot remove this linking. Only inverse motion of the
rim is restricted and no isotopy/fixed-wall condition is used. -/
theorem cdxUltra25_movedLowSweep_hits_B_filling_of_close_inverse_rim
    (C : SmoothChart4D M K) (hC : 4*C.scale ≤ C.radius) (α : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (J : M ≃ₜ M) (F : C(ClosedD2,M)),
      (∀ w : BoundaryS1, F (boundaryS1ToD2 w) = cdxUltra25_Brim C hC w) →
      (∀ w : BoundaryS1, dist (J.symm (cdxUltra25_Brim C hC w))
        (cdxUltra25_Brim C hC w) < ε) →
      (Set.range F ∩ J '' cdxUltra25_lowSweepLift C α).Nonempty := by
  obtain ⟨ε,hε,hF⟩ := cdxUltra25_lowSweep_hits_B_filling_of_close_rim C hC α
  refine ⟨ε,hε,?_⟩
  intro J F hB hclose
  let F' : C(ClosedD2,M) := ⟨J.symm ∘ F,J.symm.continuous.comp F.continuous⟩
  obtain ⟨p,⟨u,hu⟩,hp⟩ := hF F' (fun w => by
    change dist (J.symm (F (boundaryS1ToD2 w))) (cdxUltra25_Brim C hC w) < ε
    rw [hB]; exact hclose w)
  refine ⟨F u,⟨u,rfl⟩,p,hp,?_⟩
  rw [← hu]
  exact J.apply_symm_apply _
end General

#print axioms cdxUltra25_lowSweepLift_compact
#print axioms cdxUltra25_Brim_avoids_lowSweep
#print axioms cdxUltra25_lowSweep_hits_B_filling_of_rim_homotopy
#print axioms cdxUltra25_lowSweep_hits_B_filling_of_close_rim
#print axioms cdxUltra25_movedLowSweep_hits_B_filling_of_close_inverse_rim

end Poincare4DModern.Core
