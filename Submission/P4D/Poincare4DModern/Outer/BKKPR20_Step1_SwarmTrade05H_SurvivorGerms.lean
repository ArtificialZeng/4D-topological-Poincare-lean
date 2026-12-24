import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05H_BothCancellations

set_option maxSynthPendingDepth 3

noncomputable section


/-! Adapted Morse charts are retained under local agreement, including
height translations by a constant. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

variable {M : Type} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]

def W2SwarmAdaptedGerm5D (F : M → ℝ) (X : SmoothVectorField 5 M) (p : M) (k : ℕ) : Prop :=
    ∃ (φ : OpenPartialHomeomorph M Euc5) (R : ℝ),
      φ ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ M ∧ p ∈ φ.source ∧ φ p = 0 ∧
      0 < R ∧ Metric.closedBall 0 R ⊆ φ.target ∧
      (∀ y ∈ Metric.closedBall 0 R, F (φ.symm y) = F p + morseQuad k 5 y) ∧
      (∀ y ∈ Metric.closedBall 0 R, chartVec φ X.toFun y = morseGrad2 k y)

theorem w2_swarm_adapted_germ_shift_5d {F g : M → ℝ} {X Y : SmoothVectorField 5 M} {p : M} {k : ℕ} {c : ℝ}
    (h : W2SwarmAdaptedGerm5D F X p k)
    (hF : g =ᶠ[𝓝 p] (fun z => F z+c)) (hX : Y.toFun =ᶠ[𝓝 p] X.toFun) :
    W2SwarmAdaptedGerm5D g Y p k := by
  obtain ⟨φ,R,hφ,hs,h0,hR,hcb,hq,hgrad⟩ := h
  have h0t : (0:Euc5) ∈ φ.target := hcb (Metric.mem_closedBall_self hR.le)
  have hp : φ.symm 0 = p := by rw [← h0,φ.left_inv hs]
  have hcont : ContinuousAt φ.symm 0 := φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds h0t)
  have hh : ∀ᶠ y in 𝓝 (0 : Euc5), g (φ.symm y) = F (φ.symm y)+c ∧
      Y.toFun (φ.symm y) = X.toFun (φ.symm y) := by
    have ht : Tendsto φ.symm (𝓝 (0:Euc5)) (𝓝 p) := by rw [← hp]; exact hcont
    exact ht.eventually (hF.and hX)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hh
  let s := min R (r/2)
  have hsp : 0 < s := lt_min hR (half_pos hr)
  have hsR : s ≤ R := min_le_left _ _
  have hsr : s < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
  refine ⟨φ,s,hφ,hs,h0,hsp,(Metric.closedBall_subset_closedBall hsR).trans hcb,?_,?_⟩
  · intro y hy
    have he := hball (Metric.closedBall_subset_ball hsr hy)
    change g (φ.symm y) = F (φ.symm y)+c ∧ _ at he
    rw [he.1,hq y (Metric.closedBall_subset_closedBall hsR hy),hF.eq_of_nhds]
    ring
  · intro y hy
    have he := hball (Metric.closedBall_subset_ball hsr hy)
    unfold chartVec
    rw [he.2]
    exact hgrad y (Metric.closedBall_subset_closedBall hsR hy)

theorem w2_swarm_adapted_germ_congr_5d {F g : M → ℝ} {X Y : SmoothVectorField 5 M} {p : M} {k : ℕ}
    (h : W2SwarmAdaptedGerm5D F X p k)
    (hF : g =ᶠ[𝓝 p] F) (hX : Y.toFun =ᶠ[𝓝 p] X.toFun) :
    W2SwarmAdaptedGerm5D g Y p k :=
  w2_swarm_adapted_germ_shift_5d h (c := 0) (by simpa using hF) hX

#print axioms w2_swarm_adapted_germ_shift_5d
#print axioms w2_swarm_adapted_germ_congr_5d
end Poincare4DModern.Outer
