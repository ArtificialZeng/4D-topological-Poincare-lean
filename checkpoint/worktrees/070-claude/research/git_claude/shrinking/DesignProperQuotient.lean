import DesignCoreBoundary

/-!
# Closed quotient maps from explicit collapse metrics (CL-003-DESIGNAMBIENT, module 2 material)

* `isClosedMap_of_modulus`: a continuous surjection `π : X → Y` of metric spaces is a closed map as soon as it has a
  lower modulus relative to a nonempty compact set `K`: for every `ε > 0` there is `δ > 0` with
  `dist (π x) (π y) < δ → min (dist x y) (infDist x K) < ε`. Proof by sequences. Away from `K` the modulus forces
  convergence in `X`. Near `K`, nearest points in the compact `K` give a convergent subsequence.
* `isClosedMap_collapseMap`: the explicit single-set collapse of `WhiteheadQuotient.lean` has this modulus with
  `δ = ε`, because its distance is `min (dist x y) (infDist x K + infDist y K)`. So it is closed, for compact
  nonempty `K`.
* `Whitehead.isClosedMap_whQuotMap`: the actual single-continuum quotient map is closed.

* `Whitehead.DesignTree.isClosedMap_designQuotMap`: the actual ramified design quotient map is closed, from
  `designQuotMap_lowerBound` of `DesignQuotient.lean` (modulus `δ = min ε 1`, compact set `D.stage e 0`). That
  lower bound was added to `DesignQuotient.lean` on 2026-10-19 under the user's authorization
  (`design-ambient-build/HANDOFF.md`).
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Function Filter

section Criterion

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- **Closedness from a lower modulus relative to a nonempty compact set.** -/
theorem isClosedMap_of_modulus {π : X → Y} (hπ : Continuous π) (hsurj : Surjective π) {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty)
    (hmod : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y, dist (π x) (π y) < δ → min (dist x y) (infDist x K) < ε) :
    IsClosedMap π := by
  intro F hF
  refine isClosed_of_closure_subset fun y hy => ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hy
  choose x hxF hxu using hu
  obtain ⟨x₀, rfl⟩ := hsurj y
  by_cases hx₀ : x₀ ∈ K
  · have hnear : Tendsto (fun n => infDist (x n) K) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hδmod⟩ := hmod ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim δ hδ
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hδmod (x n) x₀ (by rw [hxu n]; exact hN n hn)
      have h2 : infDist (x n) K ≤ dist (x n) x₀ := infDist_le_dist_of_mem hx₀
      rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
      rwa [min_eq_right h2] at h1
    choose k hkK hkd using fun n => hK.exists_infDist_eq_dist hne (x n)
    obtain ⟨a, haK, φ, hφ, hkφ⟩ := hK.tendsto_subseq hkK
    have hxφ : Tendsto (x ∘ φ) atTop (𝓝 a) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have h1 : Tendsto (fun n => dist (x (φ n)) (k (φ n))) atTop (𝓝 0) := by
        simp_rw [← hkd]
        exact hnear.comp hφ.tendsto_atTop
      have h2 : Tendsto (fun n => dist (k (φ n)) a) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hkφ
      refine squeeze_zero (fun n => dist_nonneg) (fun n => dist_triangle _ (k (φ n)) _) ?_
      simpa using h1.add h2
    have haF : a ∈ F := hF.mem_of_tendsto hxφ (Eventually.of_forall fun n => hxF _)
    refine ⟨a, haF, ?_⟩
    have h1 : Tendsto (π ∘ x ∘ φ) atTop (𝓝 (π a)) := (hπ.tendsto a).comp hxφ
    have h2 : Tendsto (π ∘ x ∘ φ) atTop (𝓝 (π x₀)) := by
      have : π ∘ x ∘ φ = u ∘ φ := by
        funext n
        exact hxu (φ n)
      rw [this]
      exact hlim.comp hφ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  · have hη : 0 < infDist x₀ K := (hK.isClosed.notMem_iff_infDist_pos hne).1 hx₀
    have hconv : Tendsto x atTop (𝓝 x₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hδmod⟩ := hmod (min ε (infDist x₀ K)) (lt_min hε hη)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim δ hδ
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hδmod x₀ (x n) (by rw [hxu n, dist_comm]; exact hN n hn)
      rw [dist_comm]
      rcases min_lt_iff.1 h1 with h | h
      · exact lt_of_lt_of_le h (min_le_left _ _)
      · exact absurd (lt_of_lt_of_le h (min_le_right _ _)) (lt_irrefl _)
    exact ⟨x₀, hF.mem_of_tendsto hconv (Eventually.of_forall hxF), rfl⟩

end Criterion

namespace Whitehead

/-- **The explicit single-set collapse is a closed map** (compact nonempty `K`). -/
theorem isClosedMap_collapseMap {X : Type*} [MetricSpace X] {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) :
    IsClosedMap (collapseMap K) :=
  isClosedMap_of_modulus (continuous_collapseMap K) (surjective_collapseMap K) hK hne fun ε hε =>
    ⟨ε, hε, fun x y h => by
      rw [dist_collapseMap] at h
      exact lt_of_le_of_lt (min_le_min le_rfl (le_add_of_nonneg_right infDist_nonneg)) h⟩

/-- **The actual single-continuum quotient map is closed.** -/
theorem isClosedMap_whQuotMap : IsClosedMap whQuotMap :=
  isClosedMap_collapseMap isCompact_whiteheadContinuum whiteheadContinuum_nonempty

namespace DesignTree

variable (D : DesignTree) {X : Type*} [MetricSpace X] (e : OpenPartialHomeomorph Ambient X)
  (he : solidTorus 2 ⊆ e.source)

include he

/-- **The actual ramified design quotient map is closed.** -/
theorem isClosedMap_designQuotMap : IsClosedMap (D.designQuotMap e he) := by
  have hne : (D.stage e 0).Nonempty := by
    rw [D.stage_zero_eq e]
    exact (isConnected_solidTorus (by norm_num)).nonempty.image _
  refine isClosedMap_of_modulus (D.continuous_designQuotMap e he) (D.surjective_designQuotMap e he)
    (D.isCompact_stage e he 0) hne fun ε hε => ⟨min ε 1, lt_min hε one_pos, fun x y h => ?_⟩
  have h1 := lt_of_le_of_lt (D.designQuotMap_lowerBound e he x y) h
  rcases min_choice 1 (min (dist x y) (infDist x (D.stage e 0))) with h2 | h2
  · rw [h2] at h1
    exact absurd (lt_of_lt_of_le h1 (min_le_right _ _)) (lt_irrefl _)
  · rw [h2] at h1
    exact lt_of_lt_of_le h1 (min_le_left _ _)

end DesignTree

end Whitehead

#print axioms Poincare4D.BingShrinking.isClosedMap_of_modulus
#print axioms Poincare4D.BingShrinking.Whitehead.isClosedMap_collapseMap
#print axioms Poincare4D.BingShrinking.Whitehead.isClosedMap_whQuotMap
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.designQuotMap_lowerBound
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.isClosedMap_designQuotMap

end Poincare4D.BingShrinking
