import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_02B_Sub24StepCNoUFAndClosedLoc4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Stage-1 positive genus by itself is not a witness of a parallel
branch: even an embedded Whitney core receives a local puncture.
Every actual self or foreign Whitney collision, however, forces one
of its two marked preimages to carry a parallel neck in *any*
literal Stage-1 handoff. This uses the whole local-fill-ball clearance,
and does not assume a choice of the internal puncture plan. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

theorem cdxUltra25_positiveJoint_stage1_collision_forces_parallel
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {k l : Qv.Q.S.κ} {u v : ClosedD2}
    (hne : (k,u) ≠ (l,v))
    (hHit : (Qv.Q.S.whitney k).core u = (Qv.Q.S.whitney l).core v) :
    ∃ (i : Fin (S1.C k).g) (j : Fin (S1.C l).g),
      (S1.C k).u i = u.1 ∧ (S1.C l).u j = v.1 ∧
      (S1.isParTorus k i ∨ S1.isParTorus l j) := by
  obtain ⟨i,hi⟩ := (S1.C k).hits u ⟨l,v,hne,hHit⟩
  obtain ⟨j,hj⟩ := (S1.C l).hits v ⟨k,u,hne.symm,hHit.symm⟩
  have hij : (⟨k,i⟩ : Σ k, Fin (S1.C k).g) ≠ ⟨l,j⟩ := by
    intro hh
    apply hne
    have hMap :
        (fun p : Σ k, Fin (S1.C k).g => (p.1,(S1.C p.1).u p.2)) ⟨k,i⟩ =
          (fun p : Σ k, Fin (S1.C k).g => (p.1,(S1.C p.1).u p.2)) ⟨l,j⟩ :=
      congrArg (fun p : Σ k, Fin (S1.C k).g => (p.1,(S1.C p.1).u p.2)) hh
    change (k,(S1.C k).u i) = (l,(S1.C l).u j) at hMap
    rw [hi,hj] at hMap
    have hk : k = l := congrArg (fun p : Qv.Q.S.κ × Euc 2 => p.1) hMap
    have huv : u.1 = v.1 := congrArg (fun p : Qv.Q.S.κ × Euc 2 => p.2) hMap
    exact Prod.ext hk (Subtype.ext huv)
  refine ⟨i,j,hi,hj,?_⟩
  have hDisj := S1.localFill_pw k i l j hij
  cases hki : S1.kind k i <;> cases hlj : S1.kind l j
  · simp only [hki,hlj] at hDisj
    have hU : (Qv.Q.S.whitney k).core u ∈
        (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C k).u i‖ < (S1.δ k).1 i ∧ (p.2 : Euc 2) ∈ OpenD2}) := by
      let p : StandardHandle := (u,⟨0,mem_closedBall_self zero_le_one⟩)
      refine ⟨handleToEuc4 p,⟨p,⟨?_,?_⟩,rfl⟩,S1.B.swarmF_core_eq S1.ρ k u⟩
      · simp [p,hi,(S1.C k).size_pos (S1.δ k) i]
      · exact mem_ball_zero_iff.mpr (by norm_num : ‖(0 : Euc 2)‖ < 1)
    have hV : (Qv.Q.S.whitney l).core v ∈
        (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧ (p.2 : Euc 2) ∈ OpenD2}) := by
      let p : StandardHandle := (v,⟨0,mem_closedBall_self zero_le_one⟩)
      refine ⟨handleToEuc4 p,⟨p,⟨?_,?_⟩,rfl⟩,S1.B.swarmF_core_eq S1.ρ l v⟩
      · simp [p,hj,(S1.C l).size_pos (S1.δ l) j]
      · exact mem_ball_zero_iff.mpr (by norm_num : ‖(0 : Euc 2)‖ < 1)
    exact (Set.disjoint_left.mp hDisj hU (hHit.symm ▸ hV)).elim
  · exact Or.inr (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hlj])
  · exact Or.inl (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hki])
  · exact Or.inl (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hki])

#print axioms cdxUltra25_positiveJoint_stage1_collision_forces_parallel
end Poincare4DModern.Core
