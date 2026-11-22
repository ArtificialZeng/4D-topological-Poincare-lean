import DifferentialGeometry.Topology.Diffeomorph.CompactLocalIsotopy

/-! Smooth contraction in an interior coordinate neighborhood, with support
strictly inside the chosen chart ball. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.R10F.R42

theorem exists_supported_dilation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r R d : ℝ} (hr : r < R) (hd : 0 < d) (hd1 : d ≤ 1) :
    ∃ (f : E ≃ₘ[ℝ] E) (S : Set E), IsCompact S ∧ S ⊆ ball 0 R ∧
      EqOn f (fun x => d • x) (closedBall 0 r) ∧ EqOn f id Sᶜ := by
  let T := -Real.log d
  have hT : 0 ≤ T := neg_nonneg.mpr (Real.log_nonpos hd.le hd1)
  let φ : (ℝ × E) ≃ₘ[ℝ] (ℝ × E) := {
    toFun := fun z => (z.1, Real.exp (-z.1) • z.2)
    invFun := fun z => (z.1, Real.exp z.1 • z.2)
    left_inv := by
      intro z
      ext : 1
      · rfl
      · change Real.exp z.1 • (Real.exp (-z.1) • z.2) = z.2
        rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    right_inv := by
      intro z
      ext : 1
      · rfl
      · change Real.exp (-z.1) • (Real.exp z.1 • z.2) = z.2
        rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    contMDiff_toFun := by
      change ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) ∞ (fun z : ℝ × E =>
        (z.1, Real.exp (-z.1) • z.2))
      apply ContDiff.contMDiff
      fun_prop
    contMDiff_invFun := by
      change ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) ∞ (fun z : ℝ × E =>
        (z.1, Real.exp z.1 • z.2))
      apply ContDiff.contMDiff
      fun_prop }
  have htrace :
      φ.toPartialDiffeomorph '' (Icc (0 : ℝ) T ×ˢ closedBall (0 : E) r) ⊆
        univ ×ˢ ball (0 : E) R := by
    rintro _ ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
    refine ⟨mem_univ _, ?_⟩
    change Real.exp (-t) • x ∈ ball (0 : E) R
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hle : Real.exp (-t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
    rw [mem_closedBall, dist_zero_right] at hx
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hle) (hx.trans_lt hr)
  obtain ⟨V, _, hKV, _, Φ, _, _, _, hΦ, S, hS, hSO, hΦS⟩ :=
    φ.toPartialDiffeomorph.exists_contDiff_compact_isotopy_eqOn_fibers
      (fun _ _ => rfl) (isCompact_closedBall (0 : E) r)
      (fun _ _ => mem_univ _) isOpen_ball htrace
  refine ⟨Φ T, S, hS, hSO, ?_, (hΦS T).1⟩
  intro x hx
  have he := hΦ T ⟨hT, le_rfl⟩ x (hKV hx)
  change Φ T (Real.exp (-(0 : ℝ)) • x) = Real.exp (-T) • x at he
  simpa only [T, neg_zero, Real.exp_zero, one_smul, neg_neg, Real.exp_log hd] using he

end Poincare4D.R10F.R42
