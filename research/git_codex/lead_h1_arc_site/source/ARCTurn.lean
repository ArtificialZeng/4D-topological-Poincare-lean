import ARCStart
noncomputable section
open Set Function Metric Filter
open scoped Topology ContDiff
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
namespace ARC
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [Nontrivial E] [FiniteDimensional ℝ E]

/-- Small tangent changes at a fixed point are realised by supported smooth ambient
maps. The scalar cutoff times a linear functional has a finite Lipschitz constant;
shrinking the requested change makes the resulting identity perturbation invertible. -/
theorem local_tangent_move {O : Set E} (hO : IsOpen O) (p q w : E)
    (hq : q ∈ O) (hqp : q ≠ p) (hw : w ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ ball w δ,
      ∃ f : AmbientMove O p, f.homeo q = q ∧ fderiv ℝ f.homeo q w = v := by
  have hopen : IsOpen (O \ {p}) := hO.sdiff isClosed_singleton
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hopen q ⟨hq, hqp⟩
  have hr : 0 < R / 2 := half_pos hR
  let ψ : ContDiffBump q := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let ℓ : E →L[ℝ] ℝ := (‖w‖ ^ 2)⁻¹ • innerSL ℝ w
  have hℓ : ℓ w = 1 := by
    simp [ℓ, innerSL_apply_apply, hw]
  let F : E → ℝ := fun z => ψ z * ℓ (z - q)
  have hFs : ContDiff ℝ ∞ F := ψ.contDiff.mul (ℓ.contDiff.comp (contDiff_id.sub contDiff_const))
  have hFc : HasCompactSupport F := ψ.hasCompactSupport.mul_right
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hFc hFs (by simp)
  have hLp : 0 < (L : ℝ) + 1 := by positivity
  have hFq : F q = 0 := by simp [F]
  have hFnear : F =ᶠ[𝓝 q] fun z => ℓ (z - q) := by
    filter_upwards [ψ.eventuallyEq_one] with z hz
    simp only [F, hz, one_mul, Pi.one_apply] at *
  have hFd : HasFDerivAt F ℓ q := by
    have hlin := ℓ.hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const q)
    have hlin' : HasFDerivAt (fun z => ℓ (z - q)) ℓ q := by
      convert hlin using 1 <;> (ext z; rfl)
    exact hlin'.congr_of_eventuallyEq hFnear
  have hp : p ∉ closedBall q (R / 2) := by
    intro hpc
    exact (hsub (closedBall_subset_ball (half_lt_self hR) hpc)).2 (mem_singleton p)
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp isClosed_closedBall.isOpen_compl p hp
  refine ⟨1 / ((L : ℝ) + 1), by positivity, ?_⟩
  intro v hv
  have hv' : ‖v - w‖ < 1 / ((L : ℝ) + 1) := by
    simpa only [mem_ball, dist_eq_norm] using hv
  have hsmall : L * ‖v - w‖₊ < 1 := by
    change (L : ℝ) * ‖v - w‖ < 1
    calc
      (L : ℝ) * ‖v - w‖ ≤ ((L : ℝ) + 1) * ‖v - w‖ := by gcongr; linarith
      _ < ((L : ℝ) + 1) * (1 / ((L : ℝ) + 1)) := mul_lt_mul_of_pos_left hv' hLp
      _ = 1 := by field_simp
  let hdisp := lipschitz_bump_displacement hL (v - w)
  let φ := perturbationHomeomorph hdisp hsmall
  have hφsmooth := perturbation_smooth hdisp hsmall (hFs.smul contDiff_const)
  have hφzero : ∀ z, z ∉ ball q (R / 2) → φ z = z := by
    intro z hz
    change z + F z • (v - w) = z
    have hzψ : ψ z = 0 := ψ.zero_of_le_dist (not_lt.mp hz)
    simp [F, hzψ]
  let f : AmbientMove O p :=
    { homeo := φ
      smooth := hφsmooth.1
      smooth_symm := hφsmooth.2
      outside := by
        intro z hz
        apply hφzero z
        exact fun hb => hz (hsub (ball_subset_ball (half_le_self hR.le) hb)).1
      germ := by
        refine ⟨ε, hε, ?_⟩
        intro z hz
        apply hφzero z
        exact fun hb => hεsub hz (ball_subset_closedBall hb) }
  refine ⟨f, ?_, ?_⟩
  · change q + F q • (v - w) = q
    simp [hFq]
  · have hd := (hasFDerivAt_id q).add (hFd.smul_const (v - w))
    have hd' : HasFDerivAt (f.homeo : E → E)
        (ContinuousLinearMap.id ℝ E + ℓ.smulRight (v - w)) q := hd
    rw [hd'.fderiv]
    change w + ℓ w • (v - w) = v
    rw [hℓ, one_smul]
    abel
end ARC
