/-
Copyright (c) 2026 Poincare formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.DiscreteSubset

/-!
# Finite fibres on compact sets

Isolation of every point of a fibre, together with continuity on a compact set,
implies that the fibre in that set is finite. An injective derivative within that
set on a finite-dimensional source supplies this isolation. An injective strict
derivative additionally supplies local injectivity. The target may be an arbitrary
normed space; neither surjectivity nor equality of dimensions is required.

The fibre argument reuses `HasFDerivWithinAt.eventually_ne` and
`LinearMap.injective_iff_antilipschitz`. The separate local injectivity argument uses
`HasStrictFDerivAt.approximates_deriv_on_nhds`, and
`AntilipschitzWith.add_lipschitzWith`. The compactness argument reuses
`IsCompact.finite` for a discrete compact subset.
-/

@[expose] public section

open Set Filter Topology
open scoped NNReal

section Topological

variable {X Y : Type*} [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [T1Space Y] {f : X → Y} {K : Set X}

/-- A continuous function has a finite fibre on a compact set if each point of the
fibre is isolated from the remaining points of that fibre, relative to the compact set. -/
theorem IsCompact.finite_fiber_of_eventually_ne (hK : IsCompact K)
    (hf : ContinuousOn f K) (y : Y)
    (hisolated : ∀ x ∈ K, f x = y → ∀ᶠ z in 𝓝[K \ {x}] x, f z ≠ y) :
    (K ∩ f ⁻¹' {y}).Finite := by
  have hC : IsCompact (K ∩ f ⁻¹' {y}) := hK.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton) inter_subset_left
  apply hC.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  have hnear : ∀ᶠ z in 𝓝 x, z ∈ K \ {x} → f z ≠ y :=
    eventually_nhdsWithin_iff.mp (hisolated x hx.1 hx.2)
  obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp hnear
  refine ⟨V, hVopen, ?_⟩
  ext z
  constructor
  · rintro ⟨hzV, hzK, hzf⟩
    by_contra hne
    exact hVsub hzV ⟨hzK, hne⟩ hzf
  · rintro rfl
    exact ⟨hxV, hx⟩

end Topological

section StrictDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : E → F} {f' : E →L[𝕜] F} {x : E}

/-- An injective strict derivative on a finite-dimensional source makes the function
injective on some neighborhood. The target need not be complete or finite-dimensional. -/
theorem HasStrictFDerivAt.exists_injOn_of_injective (hf : HasStrictFDerivAt f f' x)
    (hf' : Function.Injective f') : ∃ U ∈ 𝓝 x, InjOn f U := by
  obtain ⟨K, hK, hanti⟩ := f'.toLinearMap.injective_iff_antilipschitz.mp hf'
  let c : ℝ≥0 := K⁻¹ / 2
  have hc : 0 < c := half_pos (inv_pos.mpr hK)
  obtain ⟨U, hxU, happrox⟩ := hf.approximates_deriv_on_nhds (Or.inr hc)
  have hcK : c < K⁻¹ := NNReal.half_lt_self (ne_of_gt (inv_pos.mpr hK))
  have hsum := (hanti.domRestrict U).add_lipschitzWith happrox.lipschitzWith_sub hcK
  have hinj : Function.Injective (U.domRestrict f) := by
    convert hsum.injective using 1
    simp [Set.domRestrict]
    rfl
  exact ⟨U, hxU, injOn_iff_injective.mpr hinj⟩

/-- A fibre on a compact set is finite if its points have injective derivatives within
that set. The target need not be complete or finite-dimensional, and no strict or
continuous differentiability hypothesis is required. -/
theorem IsCompact.finite_fiber_of_hasFDerivWithinAt {K : Set E} (hK : IsCompact K)
    (hf : ContinuousOn f K) (y : F)
    (hregular : ∀ x ∈ K, f x = y →
      ∃ L : E →L[𝕜] F, HasFDerivWithinAt f L K x ∧ Function.Injective L) :
    (K ∩ f ⁻¹' {y}).Finite := by
  apply hK.finite_fiber_of_eventually_ne hf y
  intro x hx hxy
  obtain ⟨L, hL, hLinj⟩ := hregular x hx hxy
  obtain ⟨C, _, hanti⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hLinj
  exact hL.eventually_ne ⟨C, hanti⟩

/-- An injective ordinary Fréchet derivative at every point of a compact fibre
makes that fibre finite. -/
theorem IsCompact.finite_fiber_of_hasFDerivAt {K : Set E} (hK : IsCompact K)
    (hf : ContinuousOn f K) (y : F)
    (hregular : ∀ x ∈ K, f x = y →
      ∃ L : E →L[𝕜] F, HasFDerivAt f L x ∧ Function.Injective L) :
    (K ∩ f ⁻¹' {y}).Finite := by
  apply hK.finite_fiber_of_hasFDerivWithinAt (𝕜 := 𝕜) hf y
  intro x hx hxy
  obtain ⟨L, hL, hLinj⟩ := hregular x hx hxy
  exact ⟨L, hL.hasFDerivWithinAt, hLinj⟩

/-- Strict derivatives also give finite compact fibres, while their stronger local
injectivity consequence is available separately. -/
theorem IsCompact.finite_fiber_of_hasStrictFDerivAt {K : Set E} (hK : IsCompact K)
    (hf : ContinuousOn f K) (y : F)
    (hregular : ∀ x ∈ K, f x = y →
      ∃ L : E →L[𝕜] F, HasStrictFDerivAt f L x ∧ Function.Injective L) :
    (K ∩ f ⁻¹' {y}).Finite := by
  apply hK.finite_fiber_of_hasFDerivAt (𝕜 := 𝕜) hf y
  intro x hx hxy
  obtain ⟨L, hL, hLinj⟩ := hregular x hx hxy
  exact ⟨L, hL.hasFDerivAt, hLinj⟩

end StrictDerivative

section ContDiff

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : E → F} {K : Set E}

/-- A continuous map on a compact set has a finite fibre if it is `C¹` at every point
of that fibre and its derivatives there are injective. No target dimension bound is needed. -/
theorem IsCompact.finite_fiber_of_contDiffAt (hK : IsCompact K) (hf : ContinuousOn f K)
    (y : F) (hregular : ∀ x ∈ K, f x = y →
      ContDiffAt 𝕜 1 f x ∧ Function.Injective (fderiv 𝕜 f x)) :
    (K ∩ f ⁻¹' {y}).Finite := by
  apply hK.finite_fiber_of_hasFDerivAt (𝕜 := 𝕜) hf y
  intro x hx hxy
  obtain ⟨hdiff, hinj⟩ := hregular x hx hxy
  exact ⟨fderiv 𝕜 f x, (hdiff.differentiableAt one_ne_zero).hasFDerivAt, hinj⟩

end ContDiff
