import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Filter Topology
open scoped NNReal

section
variable {X 𝕜 E F : Type*} [TopologicalSpace X] [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The original second lemma of the PR, as a corollary. -/
theorem old2 [FiniteDimensional 𝕜 E] {s : Set X} (hs : IsCompact s)
    {A : X → E →L[𝕜] F} (hA : ContinuousOn A s) (hinj : ∀ x ∈ s, Function.Injective (A x)) :
    ∃ ε > 0, ∀ B : X → E →L[𝕜] F,
      (∀ x ∈ s, ‖B x - A x‖ < ε) → ∀ x ∈ s, Function.Injective (B x) := by
  obtain ⟨ε, hε, K, hK⟩ := hs.exists_antilipschitzWith_of_norm_sub_lt hA fun x hx ↦
    let ⟨K, _, hK⟩ := (A x).toLinearMap.injective_iff_antilipschitz.1 (hinj x hx); ⟨K, hK⟩
  exact ⟨ε, hε, fun B hB x hx ↦ (hK x hx (B x) (hB x hx)).injective⟩

/-- The original first lemma of the PR, as a corollary. -/
theorem old1 [FiniteDimensional 𝕜 E] {s : Set X} (hs : IsCompact s)
    {A : X → E →L[𝕜] F} (hA : ContinuousOn A s) (hinj : ∀ x ∈ s, Function.Injective (A x)) :
    ∃ m > 0, ∀ x ∈ s, ∀ u : E, m * ‖u‖ ≤ ‖A x u‖ := by
  obtain ⟨K, hK⟩ := hs.exists_antilipschitzWith hA fun x hx ↦
    let ⟨K, _, hK⟩ := (A x).toLinearMap.injective_iff_antilipschitz.1 (hinj x hx); ⟨K, hK⟩
  refine ⟨((K : ℝ) + 1)⁻¹, by positivity, fun x hx u ↦ ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  exact ((A x).bound_of_antilipschitz (hK x hx) u).trans (by gcongr; simp)
end


#print axioms AntilipschitzWith.mono
#print axioms AntilipschitzWith.of_nnNorm_sub_lt
#print axioms AntilipschitzWith.eventually_nhds
#print axioms IsCompact.exists_antilipschitzWith
#print axioms IsCompact.exists_antilipschitzWith_of_norm_sub_lt
#print axioms old1
#print axioms old2

/-- With `K' < K` the statement is false: take the identity of `ℝ`, `K = 1`, `K' = 1 / 2`. -/
theorem wrong_direction : ¬ ∀ (f : ℝ →L[ℝ] ℝ) (K K' : ℝ≥0), K' < K → AntilipschitzWith K f →
    ∀ᶠ g : ℝ →L[ℝ] ℝ in 𝓝 f, AntilipschitzWith K' g := by
  intro h
  have h1 := (h (ContinuousLinearMap.id ℝ ℝ) 1 (1 / 2) (by norm_num)
    (by simpa using AntilipschitzWith.id)).self_of_nhds.le_mul_dist 1 0
  norm_num at h1

#print axioms wrong_direction

/-- The `gcongr` tag works. -/
example {α β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β] {K K' : ℝ≥0} {f : α → β}
    (h : K ≤ K') (hf : AntilipschitzWith K f) : AntilipschitzWith K' f := by
  revert hf
  gcongr
