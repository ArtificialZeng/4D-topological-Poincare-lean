import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Metric

private def intervalFamily (t : ℝ) : ℝ →L[ℝ] ℝ :=
  t • ContinuousLinearMap.id ℝ ℝ

private theorem intervalFamily_continuous : Continuous intervalFamily :=
  continuous_id.smul continuous_const

private theorem intervalFamily_injective (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) :
    Function.Injective (intervalFamily t) := by
  intro u v huv
  change t * u = t * v at huv
  exact mul_left_cancel₀ (ne_of_gt (zero_lt_one.trans_le ht.1)) huv

-- A genuinely nonconstant family on a nonempty compact interval.
example : ∃ m > 0, ∀ t ∈ Icc (1 : ℝ) 2, ∀ u : ℝ,
    m * ‖u‖ ≤ ‖intervalFamily t u‖ :=
  isCompact_Icc.exists_pos_le_norm_apply intervalFamily_continuous.continuousOn
    intervalFamily_injective

-- The perturbing family need not itself be continuous.
example : ∃ ε > 0, ∀ B : ℝ → ℝ →L[ℝ] ℝ,
    (∀ t ∈ Icc (1 : ℝ) 2, ‖B t - intervalFamily t‖ < ε) →
      ∀ t ∈ Icc (1 : ℝ) 2, Function.Injective (B t) :=
  isCompact_Icc.exists_pos_forall_injective_of_norm_sub_lt
    intervalFamily_continuous.continuousOn intervalFamily_injective

-- Empty parameter sets require no nonemptiness convention.
example : ∃ m > 0, ∀ t ∈ (∅ : Set ℝ), ∀ u : ℝ,
    m * ‖u‖ ≤ ‖(0 : ℝ →L[ℝ] ℝ) u‖ :=
  isCompact_empty.exists_pos_le_norm_apply continuousOn_const (by simp)

-- The zero-dimensional source is allowed, including the zero linear map.
example : ∃ m > 0, ∀ t ∈ (univ : Set Unit), ∀ u : Fin 0 → ℝ,
    m * ‖u‖ ≤ ‖(0 : (Fin 0 → ℝ) →L[ℝ] ℝ) u‖ :=
  isCompact_univ.exists_pos_le_norm_apply continuousOn_const
    (by intro _ _ u v _; exact Subsingleton.elim u v)

-- General complete field, arbitrary parameter topology, and no assumptions
-- of completeness or finite dimension on the target.
example {𝕜 X E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {s : Set X} (hs : IsCompact s) {A : X → E →L[𝕜] F}
    (hA : ContinuousOn A s) (hinj : ∀ x ∈ s, Function.Injective (A x)) :
    ∃ m > 0, ∀ x ∈ s, ∀ u : E, m * ‖u‖ ≤ ‖A x u‖ :=
  hs.exists_pos_le_norm_apply hA hinj

#print axioms IsCompact.exists_pos_le_norm_apply
#print axioms IsCompact.exists_pos_forall_injective_of_norm_sub_lt
