/-
Copyright (c) 2026 Poincare formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import CompactSelfIntersections
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Double values of a proper immersion on a compact target set

Properness captures every preimage of the compact target set in one compact
source set. The existing finite-self-pair theorem therefore controls all
source points, without choosing a bounded second-source region.
-/

public section

open Set

/-- The double values of a proper `C¹` immersion in a compact target set are
finite when every distinct coincidence has injective difference derivative.
Away from those double values, fibres are unique in the entire source space.
The normed target need not be complete or finite-dimensional. -/
theorem IsProperMap.finite_doubleValues_of_injective_fderiv_difference
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hproper : IsProperMap f) (hf : ContDiff ℝ 1 f)
    (hinj : ∀ x, Function.Injective (fderiv ℝ f x))
    (hpair : ∀ p : E × E, p.1 ≠ p.2 → f p.1 = f p.2 →
      Function.Injective (fderiv ℝ (fun q : E × E ↦ f q.1 - f q.2) p))
    {C : Set F} (hC : IsCompact C) :
    let D : Set F := {y | y ∈ C ∧ ∃ x z, x ≠ z ∧ f x = y ∧ f z = y}
    D.Finite ∧ ∀ x, f x ∈ C \ D → ∀ z, f z = f x → z = x := by
  let D : Set F := {y | y ∈ C ∧ ∃ x z, x ≠ z ∧ f x = y ∧ f z = y}
  let P : Set (E × E) :=
    {p | p.1 ∈ f ⁻¹' C ∧ p.2 ∈ f ⁻¹' C ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2}
  have hP : P.Finite :=
    (hproper.isCompact_preimage hC).finite_selfPairs_of_injective_fderiv_difference hf
      (fun x _ ↦ hinj x) (fun p _ _ ↦ hpair p)
  have hD : D = (fun p : E × E ↦ f p.1) '' P := by
    ext y
    constructor
    · rintro ⟨hy, x, z, hne, hx, hz⟩
      exact ⟨(x, z), ⟨by simpa only [mem_preimage, hx] using hy,
        by simpa only [mem_preimage, hz] using hy, hne, hx.trans hz.symm⟩, hx⟩
    · rintro ⟨p, ⟨hx, _, hne, he⟩, rfl⟩
      exact ⟨hx, p.1, p.2, hne, rfl, he.symm⟩
  change D.Finite ∧ _
  refine ⟨?_, ?_⟩
  · rw [hD]
    exact hP.image _
  · intro x hx z he
    by_contra hne
    exact hx.2 ⟨hx.1, z, x, hne, he, rfl⟩
