import I5XContourLeaf

noncomputable section
set_option autoImplicit false

open Set Metric Function
open scoped ContDiff

namespace Poincare4D.H1.Handle.I5X

/-- A nonempty planar input and its small round carrier. The actual trade input
is supplied separately by `paired_contour_input`. -/
theorem planar_contour_round_example :
    ∃ g : Disk 2 → ℝ, ContDiff ℝ ∞ g ∧
      IsCompact (contourLevel g) ∧ (contourLevel g).Nonempty ∧
      (∀ z ∈ contourLevel g, fderiv ℝ g z ≠ 0) ∧
      ∃ e : Disk 2 → Disk 2, ContDiff ℝ ∞ e ∧
        InjOn e (closedBall 0 1) ∧
        (∀ z ∈ closedBall 0 1, Injective (fderiv ℝ e z)) ∧
        e '' closedBall 0 1 ⊆ ball 0 1 ∧
        e '' sphere 0 1 ⊆ contourLevel g ∧ Disjoint (e '' ball 0 1) (contourLevel g) := by
  let g (x : Disk 2) := ‖x‖ ^ 2 - (1 / 4 : ℝ)
  have heq : contourLevel g = sphere (0 : Disk 2) (1 / 2) := by
    ext x
    constructor
    · rintro ⟨_, hx⟩
      change ‖x‖ ^ 2 - (1 / 4 : ℝ) = 0 at hx
      exact mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg x, hx])
    · intro hx
      have hn := mem_sphere_zero_iff_norm.mp hx
      refine ⟨mem_ball_zero_iff.mpr (hn.trans_lt (by norm_num)), ?_⟩
      change ‖x‖ ^ 2 - (1 / 4 : ℝ) = 0
      rw [hn]
      norm_num
  have hg : ContDiff ℝ ∞ g := (contDiff_norm_sq ℝ).sub contDiff_const
  let A : Disk 2 →L[ℝ] Disk 2 := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Disk 2)
  have hA : Injective A := by
    intro x y h
    change (1 / 2 : ℝ) • x = (1 / 2 : ℝ) • y at h
    have hh := congrArg (fun v : Disk 2 => (2 : ℝ) • v) h
    simpa only [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] using hh
  have Anorm (x : Disk 2) : ‖A x‖ = (1 / 2 : ℝ) * ‖x‖ := by
    change ‖(1 / 2 : ℝ) • x‖ = _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  refine ⟨g, hg, heq.symm ▸ isCompact_sphere 0 _, ?_, ?_, A, A.contDiff,
    hA.injOn, fun z _ => by rw [A.fderiv]; exact hA, ?_, ?_, ?_⟩
  · rw [heq]
    refine ⟨EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ), mem_sphere_zero_iff_norm.mpr ?_⟩
    norm_num [EuclideanSpace.single, PiLp.norm_single]
  · intro z hz hz₀
    have hz' := mem_sphere_zero_iff_norm.mp (heq ▸ hz)
    have hf : ContDiff ℝ ∞ (fun x : Disk 2 => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
    have hd := ((hf.differentiable (by simp) z).hasFDerivAt.sub_const (1/4 : ℝ)).fderiv
    change fderiv ℝ g z = 0 at hz₀
    rw [hd] at hz₀
    have H := DFunLike.congr_fun hz₀ z
    rw [fderiv_norm_sq_apply] at H
    simp [hz'] at H
  · rintro _ ⟨z, hz, rfl⟩
    apply mem_ball_zero_iff.mpr
    rw [Anorm]
    linarith [mem_closedBall_zero_iff.mp hz]
  · rw [heq]
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm, Anorm, mem_sphere_zero_iff_norm.mp hz]
    ring
  · rw [heq]
    apply disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ hw
    have hn := mem_sphere_zero_iff_norm.mp hw
    rw [Anorm] at hn
    linarith [mem_ball_zero_iff.mp hz]

end Poincare4D.H1.Handle.I5X
