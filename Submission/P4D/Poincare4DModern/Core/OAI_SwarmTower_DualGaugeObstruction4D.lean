import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_BalancedDual4D
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Module.LocallyConvex

set_option maxSynthPendingDepth 3

noncomputable section


/-! An ordinary normal rotation extending over the closed local disk cannot
compensate the nonzero integer boundary turn of the concrete multi-kink.
This is a statement about diskwise rotation gauges, not a no-go theorem
for arbitrary modifications of a global dual sphere. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles

private theorem circleParam_continuous_ST : Continuous circleParam := by
  change Continuous (fun t : ℝ => Circle.exp (2 * Real.pi * t))
  exact Circle.exp.continuous.comp (continuous_const.mul continuous_id)

/-- Two continuous real-valued lifts of a circle-valued path differ by a
constant number of full turns on a preconnected domain. -/
theorem swarm_circleParam_constant_on_connected {X : Type} [TopologicalSpace X]
    [PreconnectedSpace X] (f : X → ℝ) (hf : Continuous f)
    (h : ∀ x y, circleParam (f x) = circleParam (f y)) (x y : X) :
    f x = f y := by
  have hlocal : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).mpr (fun z => by
    filter_upwards [(hf.continuousAt : ContinuousAt f z).eventually (Metric.ball_mem_nhds (f z) zero_lt_one)] with z' hz'
    exact (circleParam_eq_of_close (by simpa [Real.dist_eq] using hz')).mp (h z' z))
  exact (⟨f,hlocal⟩ : LocallyConstant X ℝ).apply_eq_of_preconnectedSpace x y

/-- A continuous diskwise rotation has a continuous real lift, including
at the boundary. -/
theorem swarm_disk_rotation_lifts
    (g : C(closedBall (0 : ℂ) 1,unitCircle)) :
    ∃ a : C(closedBall (0 : ℂ) 1,ℝ), ∀ z, circleParam (a z) = g z := by
  let D := closedBall (0 : ℂ) 1
  let z₀ : D := ⟨0,mem_closedBall_self (by norm_num)⟩
  let : ContractibleSpace D := (convex_closedBall 0 1 : Convex ℝ D).contractibleSpace ⟨z₀.1,z₀.2⟩
  let : LocallyPathConnectedSpace D := (convex_closedBall 0 1 : Convex ℝ D).locallyPathConnectedSpace
  obtain ⟨a₀,ha₀⟩ := Circle.exp_surjective (g z₀)
  obtain ⟨A,⟨_,hA⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g z₀ a₀ ha₀
  refine ⟨⟨fun z => A z / (2 * Real.pi), A.continuous.div_const _⟩,?_⟩
  intro z
  change Circle.exp (2 * Real.pi * (A z / (2 * Real.pi))) = g z
  rw [show 2 * Real.pi * (A z / (2 * Real.pi)) = A z by field_simp [Real.pi_ne_zero]]
  exact congrFun hA z

/-- There is no circle-valued continuous normal gauge on a disk whose
boundary restriction cancels a nonzero integer turn. -/
theorem swarm_disk_rotation_no_nonzero_turn
    (g : C(closedBall (0 : ℂ) 1,unitCircle)) (n : ℤ)
    (h : ∀ u : unitCircle,
      g ⟨u.val,mem_closedBall_zero_iff.mpr u.unit.le⟩ * OAIBridge.circlePow n u = 1) :
    n = 0 := by
  obtain ⟨a,ha⟩ := swarm_disk_rotation_lifts g
  let emb (u : unitCircle) : closedBall (0 : ℂ) 1 :=
    ⟨u.val, mem_closedBall_zero_iff.mpr u.unit.le⟩
  have hemb : Continuous emb := continuous_subtype_val.subtype_mk _
  let f (t : ℝ) := a (emb (circleParam t)) + (n : ℝ) * t
  have hf : Continuous f :=
    (a.continuous.comp (hemb.comp circleParam_continuous_ST)).add (continuous_const.mul continuous_id)
  have hzero (t : ℝ) : circleParam (f t) = 1 := by
    dsimp [f]
    rw [circleParam_add,ha,← swarm_circlePow_turn]
    exact h (circleParam t)
  have h01 := swarm_circleParam_constant_on_connected f hf (fun x y => (hzero x).trans (hzero y).symm) 0 1
  dsimp [f] at h01
  simp only [circleParam_zero,circleParam_one,mul_zero,add_zero,mul_one] at h01
  have hn : (n : ℝ) = 0 := by linarith
  exact_mod_cast hn

/-- Even allowing an arbitrary continuous normal rotation gauge on the
local disk, the concrete multi-kink does not admit nonzero additive
balance with identical induced boundary normal rotation. -/
theorem swarm_multiKink_no_diskGauge_additive_balance {m : ℕ} (σ : Fin m → Bool)
    (d : ℤ) (g : C(closedBall (0 : ℂ) 1,unitCircle))
    (h : ∀ u : unitCircle,
      g ⟨u.val,mem_closedBall_zero_iff.mpr u.unit.le⟩ *
        OAIBridge.circlePow (2 * OAIBridge.boolSignSum σ) u = 1)
    (hBal : d + OAIBridge.boolSignSum σ = 0) : d = 0 := by
  have htwist := swarm_disk_rotation_no_nonzero_turn g _ h
  omega

#print axioms swarm_circleParam_constant_on_connected
#print axioms swarm_disk_rotation_lifts
#print axioms swarm_disk_rotation_no_nonzero_turn
#print axioms swarm_multiKink_no_diskGauge_additive_balance
end Poincare4DModern.Core
