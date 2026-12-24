import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_FramedNeckSlidePart2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact upper belt seam membership used in the neck-slide lift. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop

/-- Helper: `m₁ ∈ U_top H k` forces `(H.hi.collarHiHomeo.symm (m₁, 0)).1` to lie in `H.hi.H3 k ∪ H.hi.botEmb '' range (H.hiTube k)`. -/
lemma collarZero_mem_of_mem_U_top {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (k : κ) {m₁ : M₁} (hm₁ : m₁ ∈ U_top H k) :
    (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.H3 k ∨
    (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.botEmb '' Set.range (H.hiTube k) := by
  rcases hm₁ with ⟨p, _, rfl⟩
  by_cases hp1 : ‖p.1.1‖ ≤ 1
  · left
    rw [topSliceUpperHalf_le_one H k p hp1, hiBelt3DiskCap_collar]
    exact ((H.hi.h3Chart k).symm _).2
  · push Not at hp1
    right
    rw [topSliceUpperHalf_ge_one H k p hp1.le, H.hiFlow_collar]
    exact ⟨_, ⟨_, rfl⟩, rfl⟩

/- **Theorem C (`exists_single_annular_handle_slide_upperHalf_v2_5d`)**:
Performs a single genuine, zero-quotient, in-place 5D annular 3-handle slide of `a` over `b` with sign `pos : Bool`
inside an open path-connected block region `U_blk ⊆ M_mid` (containing `S_blk := insert a (insert b K_other)` and
disjoint from all other `H.hiTube k`), updating `H` in place to `H'` and `att a` to `att_a'` while:
- keeping `botEmb` 100% IDENTICAL,
- keeping every handle `k ∉ S_blk` (`hiTube`, `H3`, `h3Chart`) 100% IDENTICAL,
- keeping `collarHiHomeo.symm (m₁, s)` 100% IDENTICAL for all `s ≥ s₀` AND for all `m₁` outside `U_blk` / `H.hi.H3 k` (`k ∈ S_blk`),
- preserving `att k` 100% IDENTICAL for all `k ∈ insert b K_other` (with updated tube scale `cT' k`),
- achieving exact transversality and exact algebraic intersection additivity/subtraction:
  `I(T i, att_a') = I(T i, att_a) + (±1) · I(T i, att_b)` for every `i : Fin m`! -/
set_option maxHeartbeats 2000000 in
lemma beltChartUpperHalfPeeled_mem_H3_of_le_one
    {W_hi M_mid M₁ κ : Type}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {b : κ} (hb : b ∉ S_active)
    (x : Metric.ball (0 : Euc 3) 2) (hx : ‖x.1‖ ≤ 1) (u : unitSphere 2) :
    (beltChartUpperHalfPeeled H S_active hb (x, u)).1 ∈ H.hi.H3 b := by
  let p : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2 :=
    (⟨x.1, mem_closedBall_zero_iff.mpr (le_of_lt (mem_ball_zero_iff.mp x.2))⟩, u)
  let p' : unitDisk 3 × unitSphere 2 :=
    (⟨x.1, mem_closedBall_zero_iff.mpr hx⟩, u)
  let d2 : unitDisk 2 :=
    ⟨u.1,mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp u.2))⟩
  let q : ModelH3 := (modelH3ToDiskCap (H.hi_r₀_pos b)).symm (p'.1,d2)
  have h0 : (beltChartUpperHalfPeeled H S_active hb (x,u)).1 =
      (H.hi.collarHiHomeo.symm (topSliceUpperHalf H b p,0)).1 := rfl
  have ht : topSliceUpperHalf H b p = hiBelt3DiskCap H b p' :=
    topSliceUpperHalf_le_one H b p hx
  have hc : (H.hi.collarHiHomeo.symm (hiBelt3DiskCap H b p',0)).1 =
      ((H.hi.h3Chart b).symm q).1 := hiBelt3DiskCap_collar H b p'
  have he := h0.trans ((congrArg (fun m => (H.hi.collarHiHomeo.symm (m,0)).1) ht).trans hc)
  exact he.symm ▸ ((H.hi.h3Chart b).symm q).2


#print axioms collarZero_mem_of_mem_U_top
#print axioms beltChartUpperHalfPeeled_mem_H3_of_le_one

end Poincare4DModern.Outer
