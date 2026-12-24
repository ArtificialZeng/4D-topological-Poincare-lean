import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV4Interface4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Exact closed transverse torus core, independently of the model lift

The v4 hypotheses do fix the core of the closed torus (the union of the
punctured transverse body core and its closing disk). They do not have
to fix the entire parameterized thickening for these conclusions.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

namespace P1APreparedStage3Output_v4

variable (Qv : P1APreparedStage3Output_v4 η P)

/-- The prepared transverse body's union with the puncture is an actual
complete Clifford core in the specified corner chart. -/
theorem swarm_closed_torus_core_eq (k : Qv.Q.S.κ) :
    (Qv.Q.transverseSurface k).body.coreSurface ∪ Set.range (Qv.Q.torusPuncture k).core =
      (Qv.Q.cornerChart k).chart.scaledEmbed '' DiffTop.CliffordTorus 1 := by
  rw [Qv.Q.body_eq k, ← Qv.Q.clifford_torus k]
  refine subset_antisymm (union_subset sdiff_subset (Qv.Q.puncture_core_in_torus k)) ?_
  intro x hx
  by_cases h : x ∈ (Qv.Q.torusPuncture k).core '' {z : ClosedD2 | ‖(z : Euc 2)‖ < 1}
  · exact Or.inr (Set.image_subset_range _ _ h)
  · exact Or.inl ⟨hx, h⟩

/-- The two actual thickening pieces, with the puncture seam included. -/
def swarmClosedTorusCarrier (k : Qv.Q.S.κ) : Set M :=
  (Qv.Q.transverseSurface k).body.thickening ∪ Set.range (Qv.Q.torusPuncture k).framing

theorem swarm_closed_torus_core_sub (k : Qv.Q.S.κ) :
    (Qv.Q.cornerChart k).chart.scaledEmbed '' DiffTop.CliffordTorus 1 ⊆
      Qv.swarmClosedTorusCarrier k := by
  rw [← Qv.swarm_closed_torus_core_eq k]
  exact union_subset
    ((Qv.Q.transverseSurface k).body.coreSurface_subset.trans subset_union_left)
    ((Qv.Q.torusPuncture k).range_core_subset.trans subset_union_right)

theorem swarm_closed_torus_carrier_compact (k : Qv.Q.S.κ) :
    IsCompact (Qv.swarmClosedTorusCarrier k) :=
  (Qv.Q.transverseSurface k).body.isCompact_thickening.union
    (isCompact_range (Qv.Q.torusPuncture k).framing.continuous)

theorem swarm_closed_torus_carrier_clear (k : Qv.Q.S.κ) :
    Disjoint (Qv.swarmClosedTorusCarrier k) (stage3WhitneyObstacle P Qv.Q.S.F') :=
  Disjoint.union_left (Qv.Q.transverseSurface k).body.disjoint_K
    (Qv.Q.torusPuncture k).disjoint_K

theorem swarm_closed_torus_carrier_collar_clear (k l : Qv.Q.S.κ) :
    Disjoint (Qv.swarmClosedTorusCarrier k) (Set.range (Qv.Q.S.outerCollar l).collarMap) :=
  Disjoint.union_left ((Qv.Q.transverse_full_collar_clear k l).mono_left
    (Set.subset_union_left.trans Set.subset_union_left)) (Qv.torusPuncture_collar_clear k l)

theorem swarm_closed_torus_carrier_foreign_whitney_clear (k l : Qv.Q.S.κ) (hkl : k ≠ l) :
    Disjoint (Qv.swarmClosedTorusCarrier k) (Set.range (Qv.Q.S.whitney l).core) :=
  Disjoint.union_left (Qv.body_foreign_whitney_clear k l hkl)
    ((Qv.Q.puncture_avoids_whitney k).mono_right
      (subset_iUnion (fun m => Set.range (Qv.Q.S.whitney m).core) l))

/-- The exact full carriers of distinct transverse labels are disjoint;
unlike a canonical model-lift assertion this is directly implied by v4. -/
theorem swarm_closed_torus_carrier_pairwise :
    Pairwise (Disjoint on Qv.swarmClosedTorusCarrier) := by
  intro k l hkl
  exact (Disjoint.union_right (Qv.Q.body_pw hkl)
      ((Qv.torusPuncture_foreign_clear l k hkl.symm).mono_right subset_union_left).symm).union_left
    (Qv.torusPuncture_foreign_clear k l hkl)

theorem swarm_closed_torus_core_hit (k : Qv.Q.S.κ) :
    ((Qv.Q.cornerChart k).chart.scaledEmbed '' DiffTop.CliffordTorus 1) ∩
      Set.range (Qv.Q.S.whitney k).core = {Qv.Q.q k} := by
  rw [← Qv.swarm_closed_torus_core_eq k, union_inter_distrib_right, Qv.Q.body_hit k]
  have hD : Disjoint (Set.range (Qv.Q.torusPuncture k).core)
      (Set.range (Qv.Q.S.whitney k).core) :=
    (Qv.Q.puncture_avoids_whitney k).mono (Qv.Q.torusPuncture k).range_core_subset
      (subset_iUnion (fun l => Set.range (Qv.Q.S.whitney l).core) k)
  rw [Set.disjoint_iff_inter_eq_empty.mp hD, union_empty]

end P1APreparedStage3Output_v4

#print axioms P1APreparedStage3Output_v4.swarm_closed_torus_core_eq
#print axioms P1APreparedStage3Output_v4.swarmClosedTorusCarrier
#print axioms P1APreparedStage3Output_v4.swarm_closed_torus_core_sub
#print axioms P1APreparedStage3Output_v4.swarm_closed_torus_carrier_compact
#print axioms P1APreparedStage3Output_v4.swarm_closed_torus_carrier_clear
#print axioms P1APreparedStage3Output_v4.swarm_closed_torus_carrier_collar_clear
#print axioms P1APreparedStage3Output_v4.swarm_closed_torus_carrier_foreign_whitney_clear
#print axioms P1APreparedStage3Output_v4.swarm_closed_torus_carrier_pairwise
#print axioms P1APreparedStage3Output_v4.swarm_closed_torus_core_hit

end Poincare4DModern.Core
