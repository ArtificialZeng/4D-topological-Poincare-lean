import GPLScheduledSmooth

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {T : ImmersedSurface M g} {P : Problem D S T}
  {K : OriginalIncidenceCover P} {cores : OriginalIncidenceCores K} {upper : ℝ}

/-- Both scheduled products are the actual marked finite trace, including at
times outside the unit interval. -/
theorem jointCoveredPlan_holds (O : FiniteCoveredPlanOutcome cores upper) : JointCoveredPlan O := by
  have hm := scheduledFrames_marking K.n CoveredPlanFrame.H CoveredPlanFrame.lift
    M.into CoveredPlanFrame.marking O.trace.frames 0
  have ha := scheduledFrames_joint K.n CoveredPlanFrame.H CoveredPlanFrame.joint
    CoveredPlanFrame.joint_inverse O.trace.frames 0
  have hn := scheduledFrames_joint K.n CoveredPlanFrame.lift CoveredPlanFrame.lift_joint
    CoveredPlanFrame.lift_joint_inverse O.trace.frames 0
  have hs := coveredScheduled_smooth K.n O.trace.frames 0
  have hinit (t : ℝ) (ht : t ≤ 0) : O.jointH t = Homeomorph.refl M.Space := by
    apply scheduledFrames_before K.n CoveredPlanFrame.H CoveredPlanFrame.initial
    simpa using mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg K.n : (0 : ℝ) ≤ (K.n : ℝ)) ht
  have hend (t : ℝ) (ht : 1 ≤ t) : ((0 : ℕ) : ℝ) + (O.trace.frames.length : ℝ) ≤ (K.n : ℝ) * t := by
    rw [Nat.cast_zero, zero_add, O.trace.frames_length]
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg K.n : (0 : ℝ) ≤ (K.n : ℝ)))
  have hterm (t : ℝ) (ht : 1 ≤ t) : O.jointH t = O.terminal.state.mark.H :=
    (scheduledFrames_after K.n CoveredPlanFrame.H CoveredPlanFrame.terminal
      O.trace.frames 0 t (hend t ht)).trans O.trace.frames_ambient
  have hnterm (t : ℝ) (ht : 1 ≤ t) : O.jointLift t = O.terminal.state.mark.lift := by
    have hframes (i : CoveredPlanFrame K O.budget.ε) (s : ℝ) (h : 1 ≤ s) : i.lift s = i.lift 1 :=
      native_eq_of_ambient_eq M i.marking (i.terminal s h)
    exact (scheduledFrames_after K.n CoveredPlanFrame.lift hframes O.trace.frames 0 t
      (hend t ht)).trans O.trace.frames_native
  have hfixed (t : ℝ) (y : M.Space) (hy : y ∉ O.terminal.state.support) : O.jointH t y = y := by
    apply scheduledFrames_fixed K.n CoveredPlanFrame.H O.terminal.state.support ?_ O.trace.frames 0 t y hy
    intro i s z hz
    exact (i.fixed s z (fun h => hz (O.exact_support ▸ mem_iUnion.mpr ⟨i.index, h⟩))).1
  have hfix_both (t : ℝ) (y : M.Space) (hy : y ∉ O.terminal.state.support) :
      O.jointH t y = y ∧ (O.jointH t).symm y = y :=
    ⟨hfixed t y hy, (O.jointH t).symm_apply_eq.mpr (hfixed t y hy).symm⟩
  let : T2Space M.Space := D.ambient_t2
  have hnear : ∃ U : Set M.Space, IsOpen U ∧ P.fixedSet ⊆ U ∧
      ∀ t y, y ∈ U → O.jointH t y = y ∧ (O.jointH t).symm y = y :=
    ⟨O.terminal.state.supportᶜ, O.terminal.state.compact.isClosed.isOpen_compl,
      fun _ hy hs => (O.terminal.state.allowed hs).2 hy, hfix_both⟩
  let : MetricSpace M.Space := D.metric
  have hsmall (t : ℝ) (y : M.Space) : D.metric.dist (O.jointH t y) y < O.budget.B := by
    have h := scheduledFrames_dist K.n CoveredPlanFrame.H D.metric.dist dist_self dist_triangle
      O.budget.ε (fun i s x => (i.small s x).1.le) O.trace.frames 0 t y
    rw [O.trace.frames_length] at h
    exact h.trans_lt (O.budget.prefix_lt le_rfl)
  have hsmall_inv (t : ℝ) (y : M.Space) : D.metric.dist ((O.jointH t).symm y) y < O.budget.B := by
    have h := hsmall t ((O.jointH t).symm y)
    rw [Homeomorph.apply_symm_apply] at h
    exact (dist_comm ((O.jointH t).symm y) y).trans_lt h
  exact ⟨hm, ha.1, ha.2, hn.1, hn.2, hs.1, hs.2, hinit,
    fun t ht => native_identity_of_ambient_identity M hm (hinit t ht),
    hterm, hnterm, hfix_both, hnear, fun t y => ⟨hsmall t y, hsmall_inv t y⟩⟩

end Poincare4D.GPL.Global
