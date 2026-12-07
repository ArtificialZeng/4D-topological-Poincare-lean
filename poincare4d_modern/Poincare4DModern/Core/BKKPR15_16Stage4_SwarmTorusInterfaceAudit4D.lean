import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusPunctureReparam4D

/-!
# Exact v4 interface invariance under interior puncture reparametrization

This demonstrates which equalities cannot be read out of the current
v4 prepared-output signature. It is not a counterexample to the final
torus-attachment proposition (whose output does not prescribe the
closing-disc parametrization).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section V4
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  (Qv : P1APreparedStage3Output_v4 η P) (a : SwarmInteriorPunctureParam)

namespace P1APreparedStage3Output_v4

theorem swarm_torusPuncture_core_eq (k : Qv.Q.S.κ) :
    (Qv.torusPuncture_cap k).disc.core = (Qv.Q.torusPuncture k).core := by
  ext x
  change (Qv.torusPuncture_cap k).disc.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) =
    (Qv.Q.torusPuncture k).framing (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  rw [Qv.torusPuncture_cap_eq k]

theorem swarm_reparam_puncture_range (k : Qv.Q.S.κ) :
    Set.range ((Qv.torusPuncture_cap k).swarmReparamPuncture a).disc.framing =
      Set.range (Qv.Q.torusPuncture k).framing := by
  rw [(Qv.torusPuncture_cap k).swarmReparamPuncture_range a, Qv.torusPuncture_cap_eq k]

theorem swarm_reparam_puncture_core_range (k : Qv.Q.S.κ) :
    Set.range ((Qv.torusPuncture_cap k).swarmReparamPuncture a).disc.core =
      Set.range (Qv.Q.torusPuncture k).core := by
  rw [(Qv.torusPuncture_cap k).swarmReparamPuncture_core_range a, Qv.swarm_torusPuncture_core_eq k]

theorem swarm_reparam_puncture_core_open (k : Qv.Q.S.κ) :
    ((Qv.torusPuncture_cap k).swarmReparamPuncture a).disc.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1} =
      (Qv.Q.torusPuncture k).core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1} := by
  rw [(Qv.torusPuncture_cap k).swarmReparamPuncture_core_open a, Qv.swarm_torusPuncture_core_eq k]

def swarmReparamPreparedPiece : P1APreparedStage3Output_piece η P :=
  { Qv.Q with
    torusPuncture := fun k => ((Qv.torusPuncture_cap k).swarmReparamPuncture a).disc
    puncture_core_embedding := fun k => by
      apply (Qv.torusPuncture_cap k).swarmReparamPuncture_embedding
      rw [Qv.swarm_torusPuncture_core_eq k]
      exact Qv.Q.puncture_core_embedding k
    puncture_core_in_torus := fun k => by
      rw [Qv.swarm_reparam_puncture_core_range a k]
      exact Qv.Q.puncture_core_in_torus k
    body_eq := fun k => by
      rw [Qv.swarm_reparam_puncture_core_open a k]
      exact Qv.Q.body_eq k
    puncture_avoids_whitney := fun k => by
      rw [Qv.swarm_reparam_puncture_range a k]
      exact Qv.Q.puncture_avoids_whitney k
    puncture_avoids_basis := fun k j => by
      rw [Qv.swarm_reparam_puncture_range a k]
      exact Qv.Q.puncture_avoids_basis k j
    puncture_chart := fun k => by
      rw [Qv.swarm_reparam_puncture_range a k]
      exact Qv.Q.puncture_chart k
    contraction_neck_in_body := fun k => by
      rw [Qv.swarm_reparam_puncture_range a k]
      exact Qv.Q.contraction_neck_in_body k }

theorem swarm_reparam_bodyObstacle :
    (Qv.swarmReparamPreparedPiece a).bodyObstacle_v4 = Qv.Q.bodyObstacle_v4 := by
  unfold P1APreparedStage3Output_piece.bodyObstacle_v4
  congr 1
  congr 1
  funext k
  change _ ∪ Set.range ((Qv.torusPuncture_cap k).swarmReparamPuncture a).disc.framing = _
  rw [Qv.swarm_reparam_puncture_range a k]
  rfl

set_option maxHeartbeats 1000000 in
/-- All six literal certification clauses of the actual v4 receiver
survive the interior reparametrization. The signed cap-loop families
are unchanged since the total body obstacle is unchanged. -/
def swarmReparamPreparedV4 : P1APreparedStage3Output_v4 η P :=
  { Qv with
    Q := Qv.swarmReparamPreparedPiece a
    torusPuncture_cap := fun k => (Qv.torusPuncture_cap k).swarmReparamPuncture a
    torusPuncture_cap_eq := fun _ => rfl
    torusPuncture_inj := fun k => (Qv.torusPuncture_cap k).swarmReparamPuncture_inj a (by
      rw [Qv.torusPuncture_cap_eq k]; exact Qv.torusPuncture_inj k)
    torusPuncture_open_disj_body := fun k =>
      (Qv.torusPuncture_open_disj_body k).mono_left (by
        change (((Qv.torusPuncture_cap k).swarmReparamPuncture a).disc.framing ''
          {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ⊆
          (Qv.Q.torusPuncture k).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}
        rw [← Qv.torusPuncture_cap_eq k]
        exact (Qv.torusPuncture_cap k).swarmReparamPuncture_open_sub a)
    torusPuncture_seam_smooth := fun k => by
      obtain ⟨r₀,hrpos,hrlt,hseam⟩ := Qv.torusPuncture_seam_smooth k
      refine ⟨max r₀ (1/2), (lt_max_iff.mpr (Or.inr (by norm_num))), max_lt hrlt (by norm_num), ?_⟩
      intro u v hu hv hw
      have hu' : 1/2 ≤ ‖u‖ := ((le_max_right r₀ (1/2)).trans hu.le)
      rw [(Qv.torusPuncture_cap k).swarmReparamPuncture_collar a u v hu']
      exact hseam u v ((le_max_left _ _).trans_lt hu) hv hw
    torusPuncture_collar_clear := fun k l => by
      change Disjoint (Set.range ((Qv.torusPuncture_cap k).swarmReparamPuncture a).disc.framing) _
      rw [Qv.swarm_reparam_puncture_range a k]
      exact Qv.torusPuncture_collar_clear k l
    torusPuncture_foreign_clear := fun k l hkl => by
      change Disjoint (Set.range ((Qv.torusPuncture_cap k).swarmReparamPuncture a).disc.framing)
        (_ ∪ Set.range ((Qv.torusPuncture_cap l).swarmReparamPuncture a).disc.framing)
      rw [Qv.swarm_reparam_puncture_range a k, Qv.swarm_reparam_puncture_range a l]
      exact Qv.torusPuncture_foreign_clear k l hkl
    cap_puncture_clear := fun k l j => by
      change Disjoint _ (Set.range ((Qv.torusPuncture_cap l).swarmReparamPuncture a).disc.framing)
      rw [Qv.swarm_reparam_puncture_range a l]
      exact Qv.cap_puncture_clear k l j
    body_own_whitney_model := fun k => by
      change _ ∩ (_ ∪ Set.range ((Qv.torusPuncture_cap k).swarmReparamPuncture a).disc.framing) ⊆ _
      rw [Qv.swarm_reparam_puncture_range a k]
      exact Qv.body_own_whitney_model k
    clifford_model := fun k => (Qv.clifford_model k).swarmReparamPuncture a
    clifford_model_bSigma_map := Qv.clifford_model_bSigma_map
    clifford_model_thickening_eq := Qv.clifford_model_thickening_eq
    clifford_model_puncture_eq := fun k => by
      ext p
      change (Qv.clifford_model k).punctureCap.disc.framing (a.handleEquiv p) =
        (Qv.torusPuncture_cap k).disc.framing (a.handleEquiv p)
      rw [Qv.clifford_model_puncture_eq k, Qv.torusPuncture_cap_eq k]
    clifford_model_basisA_map := Qv.clifford_model_basisA_map
    clifford_model_basisB_map := Qv.clifford_model_basisB_map
    caps_alg_trivial_distinct_signed := fun k l j j' hne => by
      obtain ⟨T,hSign,hFill⟩ := Qv.caps_alg_trivial_distinct_signed k l j j' hne
      refine ⟨T,hSign,fun p => ?_⟩
      obtain ⟨D,hD,hClear,hSmall⟩ := hFill p
      exact ⟨D,hD,by rwa [Qv.swarm_reparam_bodyObstacle a],hSmall⟩
    caps_self_trivial_signed := fun k j => by
      obtain ⟨T,hSign,hFill⟩ := Qv.caps_self_trivial_signed k j
      refine ⟨T,hSign,fun p => ?_⟩
      obtain ⟨D,hD,hClear,hSmall⟩ := hFill p
      exact ⟨D,hD,by rwa [Qv.swarm_reparam_bodyObstacle a],hSmall⟩ }

-- The statement below is deliberately not a negation of P1AStage4TorusAttachments_v4.
/-- Conditional only on the existence of a nonempty-index v4 packet,
there is a v4 packet whose puncture framing does not equal the
pointwise canonical model lift. Thus the exact lift identification
cannot be a universal theorem of the present v4 packet alone (unless
all such packets have empty index types). -/
theorem swarm_exists_noncanonical_puncture (k : Qv.Q.S.κ) :
    ∃ Qw : P1APreparedStage3Output_v4 η P,
      ∃ l : Qw.Q.S.κ, ∃ p : StandardHandle,
        (Qw.Q.torusPuncture l).framing p ≠
          (Qw.Q.cornerChart l).chart.scaledEmbed (swarmModelPuncture.framing p) := by
  classical
  by_cases h : ∀ p : StandardHandle, (Qv.Q.torusPuncture k).framing p =
      (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelPuncture.framing p)
  · obtain ⟨b,hb⟩ := SwarmInteriorPunctureParam.exists_nontrivial
    let z : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    refine ⟨Qv.swarmReparamPreparedV4 b,k,(z,z),?_⟩
    intro heq
    change (Qv.torusPuncture_cap k).disc.framing (b.handleEquiv (z,z)) =
      (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelPuncture.framing (z,z)) at heq
    rw [Qv.torusPuncture_cap_eq k, ← h] at heq
    exact hb (congrArg (fun p : StandardHandle => (p.1 : Euc 2))
      (Qv.torusPuncture_inj k heq))
  · push Not at h
    obtain ⟨p,hp⟩ := h
    exact ⟨Qv,k,p,hp⟩

end P1APreparedStage3Output_v4
end V4

#print axioms P1APreparedStage3Output_v4.swarmReparamPreparedPiece
#print axioms P1APreparedStage3Output_v4.swarm_reparam_bodyObstacle
#print axioms P1APreparedStage3Output_v4.swarmReparamPreparedV4
#print axioms P1APreparedStage3Output_v4.swarm_exists_noncanonical_puncture

end Poincare4DModern.Core
