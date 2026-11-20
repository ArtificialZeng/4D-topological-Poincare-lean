import I5XPlanarClosure

noncomputable section
set_option autoImplicit false

open Set Metric Function
open scoped ContDiff

namespace Poincare4D.H1.Handle.I5X

/-- Exercise the proved carrier on the normalized round sublevel, using its
literal defining function and the identity topological disk coordinates. -/
theorem regularSublevelDiskCarrier_round :
    ∃ (r : ℝ) (e : Disk 2 → Disk 2), 1 < r ∧ ContDiffOn ℝ ∞ e (ball 0 r) ∧
      InjOn e (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, Injective (fderiv ℝ e z)) ∧
      e '' sphere 0 1 ⊆ {x | ‖x‖ ^ 2 - (1 : ℝ) = 0} ∧
      e '' ball 0 1 ⊆ {x | ‖x‖ ^ 2 - (1 : ℝ) < 0} := by
  let f : Disk 2 → ℝ := fun x => ‖x‖ ^ 2 - 1
  have hnorm : ContDiff ℝ ∞ (fun x : Disk 2 => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hf : ContDiff ℝ ∞ f := hnorm.sub contDiff_const
  have hupper : IsCompact {x | f x ≤ 1 / 2} := by
    refine (isCompact_closedBall (0 : Disk 2) 2).of_isClosed_subset
      (isClosed_le hf.continuous continuous_const) ?_
    intro x hx
    change ‖x‖ ^ 2 - 1 ≤ 1 / 2 at hx
    rw [mem_closedBall_zero_iff]
    nlinarith [sq_nonneg (‖x‖ - 2)]
  have hclosed : {x | f x ≤ 0} = closedBall (0 : Disk 2) 1 := by
    ext x
    rw [mem_closedBall_zero_iff]
    change ‖x‖ ^ 2 - 1 ≤ 0 ↔ ‖x‖ ≤ 1
    constructor <;> intro hx <;> nlinarith [norm_nonneg x]
  have hboundary : {x | f x = 0} = sphere (0 : Disk 2) 1 := by
    ext x
    rw [mem_sphere_zero_iff_norm]
    change ‖x‖ ^ 2 - 1 = 0 ↔ ‖x‖ = 1
    constructor
    · intro hx
      nlinarith [norm_nonneg x]
    · intro hx
      rw [hx]
      norm_num
  have hreg (x : Disk 2) (hx : f x = 0) : fderiv ℝ f x ≠ 0 := by
    intro hzero
    have hm : x ∈ {x | f x = 0} := hx
    rw [hboundary, mem_sphere_zero_iff_norm] at hm
    have hd : fderiv ℝ f x = fderiv ℝ (fun z : Disk 2 => ‖z‖ ^ 2) x :=
      ((hnorm.differentiable (by simp) x).hasFDerivAt.sub_const (1 : ℝ)).fderiv
    rw [hd] at hzero
    have h := DFunLike.congr_fun hzero x
    rw [fderiv_norm_sq_apply] at h
    simp [hm] at h
  exact regularSublevelDiskCarrierLeaf_holds f hf hupper hreg (Homeomorph.refl _)
    (by simpa using hclosed) (by simpa using hboundary)

end Poincare4D.H1.Handle.I5X
