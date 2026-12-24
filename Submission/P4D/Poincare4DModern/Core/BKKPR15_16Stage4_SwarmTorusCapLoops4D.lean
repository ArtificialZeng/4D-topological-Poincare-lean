import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV4Interface4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Literal Clause 6 Whitney-loop avoidance

A v4 filling disc in the body obstacle complement certifies that every
paired intersection endpoint and the entire corresponding original
Whitney loop lie in that complement. This is a starting point for, not
a construction of, transported offset loops and Whitney handles.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

theorem swarm_whitneySegLoop_start {M : Type} [TopologicalSpace M]
    (f g : C(ClosedD2,M)) (x₁ x₂ y₁ y₂ : ClosedD2)
    (h₁ : f x₁ = g y₁) (h₂ : f x₂ = g y₂) :
    whitneySegLoop f g x₁ x₂ y₁ y₂ h₁ h₂ basePointS1 = f x₁ := by
  have hb0 : (basePointS1 : Euc 2) 0 = 1 := rfl
  have hb1 : (basePointS1 : Euc 2) 1 = 0 := rfl
  unfold whitneySegLoop
  simp only [ContinuousMap.coe_mk, hb1, le_refl, ite_true]
  congr 1
  apply Subtype.ext
  simp [closedD2Seg, hb0]

theorem swarm_whitneySegLoop_range_subset_filling {M : Type} [TopologicalSpace M]
    (f g : C(ClosedD2,M)) (x₁ x₂ y₁ y₂ : ClosedD2)
    (h₁ : f x₁ = g y₁) (h₂ : f x₂ = g y₂)
    (D : C(ClosedD2,M))
    (hD : ∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
      whitneySegLoop f g x₁ x₂ y₁ y₂ h₁ h₂ z) :
    Set.range (whitneySegLoop f g x₁ x₂ y₁ y₂ h₁ h₂) ⊆ Set.range D := by
  rintro _ ⟨z,rfl⟩
  exact ⟨boundaryS1ToD2 z,hD z⟩

section V4
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  (Qv : P1APreparedStage3Output_v4 η P)

theorem P1APreparedStage3Output_v4.swarm_preparedCapCore_eq
    (k : Qv.Q.S.κ) (j : PreparedCapIndex (Qv.Q.transverseSurface k)) :
    (Qv.capSmooth k j).disc.core = preparedCapCore (Qv.Q.transverseSurface k) j := by
  ext x
  change (Qv.capSmooth k j).disc.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = _
  rw [Qv.capSmooth_eq k j]
  cases j <;> rfl

/-- All original inter-cap hits lie in the total body complement. The
proof uses the actual opposite-sign paired-loop filling in Clause 6,
not just the old signed algebraic triviality witness. -/
theorem P1APreparedStage3Output_v4.swarm_distinct_cap_hit_avoids_body
    (k l : Qv.Q.S.κ)
    (j : PreparedCapIndex (Qv.Q.transverseSurface k))
    (j' : PreparedCapIndex (Qv.Q.transverseSurface l))
    (hne : (⟨k,j⟩ : Σ k : Qv.Q.S.κ, PreparedCapIndex (Qv.Q.transverseSurface k)) ≠ ⟨l,j'⟩)
    (x y : ClosedD2)
    (hhit : (Qv.capSmooth k j).disc.core x = (Qv.capSmooth l j').disc.core y) :
    (Qv.capSmooth k j).disc.core x ∉ Qv.Q.bodyObstacle_v4 := by
  rw [Qv.swarm_preparedCapCore_eq k j, Qv.swarm_preparedCapCore_eq l j'] at hhit
  rw [Qv.swarm_preparedCapCore_eq k j]
  obtain ⟨T, _, hfill⟩ := Qv.caps_alg_trivial_distinct_signed k l j j' hne
  let p : T.points := ⟨(x,y), by rw [T.eq_coincidence]; exact hhit⟩
  obtain ⟨D,hD,hclear,_⟩ := hfill p
  apply Set.disjoint_left.mp hclear
  refine ⟨boundaryS1ToD2 basePointS1,?_⟩
  rw [hD, swarm_whitneySegLoop_start]

/-- The same body-complement conclusion for original self intersections. -/
theorem P1APreparedStage3Output_v4.swarm_self_cap_hit_avoids_body
    (k : Qv.Q.S.κ) (j : PreparedCapIndex (Qv.Q.transverseSurface k))
    (x y : ClosedD2) (hne : x ≠ y)
    (hhit : (Qv.capSmooth k j).disc.core x = (Qv.capSmooth k j).disc.core y) :
    (Qv.capSmooth k j).disc.core x ∉ Qv.Q.bodyObstacle_v4 := by
  rw [Qv.swarm_preparedCapCore_eq k j] at hhit ⊢
  obtain ⟨T, _, hfill⟩ := Qv.caps_self_trivial_signed k j
  let p : T.points := ⟨(x,y), by rw [T.eq_offdiag_coincidence]; exact ⟨hne,hhit⟩⟩
  obtain ⟨D,hD,hclear,_⟩ := hfill p
  apply Set.disjoint_left.mp hclear
  refine ⟨boundaryS1ToD2 basePointS1,?_⟩
  rw [hD, swarm_whitneySegLoop_start]

end V4

#print axioms swarm_whitneySegLoop_start
#print axioms swarm_whitneySegLoop_range_subset_filling
#print axioms P1APreparedStage3Output_v4.swarm_preparedCapCore_eq
#print axioms P1APreparedStage3Output_v4.swarm_distinct_cap_hit_avoids_body
#print axioms P1APreparedStage3Output_v4.swarm_self_cap_hit_avoids_body

end Poincare4DModern.Core
