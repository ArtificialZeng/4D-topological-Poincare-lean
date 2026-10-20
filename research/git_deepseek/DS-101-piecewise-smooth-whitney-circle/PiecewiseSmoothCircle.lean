import LocalDerivativeHint
import ActualWhitneyCircle

/-!
# Piecewise smooth regular embedded circles from two smooth arcs

This module supplies the generic circle glue required by DS101.  Two globally
smooth curves `A B : ℝ → X` with injective images, everywhere nonzero actual
velocities, common endpoints, and endpoint-only crossings on the unit interval
are restricted to the unit interval as `Path`s.  The already compiled DS095
quotient theorem
`Poincare4D.WhitneyBoundaryCircle.exists_embedded_circle_of_two_arcs` produces
the embedded quotient circle `e`, and its exact half-parameter laws are used to
identify the real lift `fun t : ℝ => e (t : loopCircle)` with the affine
compositions `A ∘ (2 * ·)` and `B ∘ (2 - 2 * ·)` on the two closed halves.

The new content is the smoothness and everywhere-nonzero actual velocity of
that SAME real lift on each OPEN half only.  No smoothness or regularity is
asserted at either corner, and the glued circle is not claimed to be globally
smooth.  The derivative conclusion is transported through the existing
`LocalDerivativeHint` bank (local equality and the affine chain rule), so no
tangent-space cast is handled here.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff Classical
open DifferentialGeometry.Topology
open Poincare4D.WhitneyBoundaryCircle
open Poincare4D.WhitneyCircleLocalDerivativeHint

namespace Poincare4D.PiecewiseSmoothWhitneyCircle

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

/-- Two globally smooth regular injective real arcs with common endpoints and
endpoint-only crossings on `[0,1]` produce one closed embedded quotient circle
whose real lift is smooth with nonzero actual velocity on each of the two open
halves.  The closed-half value formulas include the corners; no derivative or
smoothness statement is made there. -/
theorem exists_piecewise_smooth_embedded_circle_of_two_curves
    (A B : ℝ → X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hAinj : Function.Injective A) (hBinj : Function.Injective B)
    (hvA : ∀ t : ℝ, mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A t (1 : ℝ) ≠ 0)
    (hvB : ∀ t : ℝ, mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) B t (1 : ℝ) ≠ 0)
    (h0 : A 0 = B 0) (h1 : A 1 = B 1)
    (hcross : ∀ s t : unitInterval, A (s : ℝ) = B (t : ℝ) ↔
      (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) :
    ∃ e : C(loopCircle, X), IsClosedEmbedding e ∧
      (∀ s : unitInterval, e (firstHalf s) = A (s : ℝ)) ∧
      (∀ s : unitInterval, e (secondHalf s) = B (s : ℝ)) ∧
      Set.range e =
        Set.range (fun s : unitInterval => A (s : ℝ)) ∪
        Set.range (fun s : unitInterval => B (s : ℝ)) ∧
      (∀ t ∈ Icc (0 : ℝ) (1/2), e (t : loopCircle) = A (2*t)) ∧
      (∀ t ∈ Icc (1/2 : ℝ) 1, e (t : loopCircle) = B (2-2*t)) ∧
      ContMDiffOn 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞
        (fun t : ℝ => e (t : loopCircle)) (Ioo (0 : ℝ) (1/2)) ∧
      ContMDiffOn 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞
        (fun t : ℝ => e (t : loopCircle)) (Ioo (1/2 : ℝ) 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) (1/2),
        mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
          (fun s : ℝ => e (s : loopCircle)) t (1 : ℝ) ≠ 0) ∧
      (∀ t ∈ Ioo (1/2 : ℝ) 1,
        mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
          (fun s : ℝ => e (s : loopCircle)) t (1 : ℝ) ≠ 0) := by
  classical
  -- Restrict the two real curves to the unit interval as `Path`s.
  let γ : Path (A 0) (A 1) :=
    { toFun := fun s : unitInterval => A (s : ℝ)
      continuous_toFun := hA.continuous.comp continuous_subtype_val
      source' := rfl
      target' := rfl }
  let δ₀ : Path (B 0) (B 1) :=
    { toFun := fun s : unitInterval => B (s : ℝ)
      continuous_toFun := hB.continuous.comp continuous_subtype_val
      source' := rfl
      target' := rfl }
  -- Put the second path on the same endpoints as the first.
  let δ : Path (A 0) (A 1) := δ₀.cast h0 h1
  have hγinj : Function.Injective γ := by
    intro s t hst
    exact Subtype.ext (hAinj hst)
  have hδ₀inj : Function.Injective δ₀ := by
    intro s t hst
    exact Subtype.ext (hBinj hst)
  have hδinj : Function.Injective δ := by
    change Function.Injective δ₀
    exact hδ₀inj
  have hcross' : ∀ s t : unitInterval, γ s = δ t ↔
      (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
    intro s t
    change A (s : ℝ) = B (t : ℝ) ↔
      (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)
    exact hcross s t
  -- Reuse the existing DS095 quotient construction and its exact laws.
  obtain ⟨e, he, hfirst, hsecond, hrange⟩ :=
    exists_embedded_circle_of_two_arcs γ δ hγinj hδinj hcross'
  -- Closed first-half value formula, including the endpoints.
  have hleft : ∀ t ∈ Icc (0 : ℝ) (1/2), e (t : loopCircle) = A (2*t) := by
    intro t ht
    let s : unitInterval := ⟨2*t, by
      constructor <;> linarith [ht.1, ht.2]⟩
    have hsval : (s : ℝ) = 2*t := rfl
    have harg : (s : ℝ) / 2 = t := by rw [hsval]; ring
    have hcoe : firstHalf s = (t : loopCircle) :=
      congrArg (fun u : ℝ => (u : loopCircle)) harg
    have h := hfirst s
    rw [hcoe] at h
    change e (t : loopCircle) = A (s : ℝ) at h
    rw [hsval] at h
    exact h
  -- Closed second-half value formula, including the endpoints.
  have hright : ∀ t ∈ Icc (1/2 : ℝ) 1, e (t : loopCircle) = B (2-2*t) := by
    intro t ht
    let s : unitInterval := ⟨2-2*t, by
      constructor <;> linarith [ht.1, ht.2]⟩
    have hsval : (s : ℝ) = 2-2*t := rfl
    have harg : 1 - (s : ℝ) / 2 = t := by rw [hsval]; ring
    have hcoe : secondHalf s = (t : loopCircle) :=
      congrArg (fun u : ℝ => (u : loopCircle)) harg
    have h := hsecond s
    rw [hcoe] at h
    change e (t : loopCircle) = B (s : ℝ) at h
    rw [hsval] at h
    exact h
  -- Exact union range, transported from the quotient theorem.
  have hrange' : Set.range e =
      Set.range (fun s : unitInterval => A (s : ℝ)) ∪
      Set.range (fun s : unitInterval => B (s : ℝ)) := by
    rw [hrange]
    rfl
  -- Smoothness of the two affine composites of the original smooth curves.
  have hAaff : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (fun s : ℝ => A (2*s)) := by
    have hc : ContDiff ℝ ∞ (fun s : ℝ => (2 : ℝ) * s) :=
      contDiff_const.mul contDiff_id
    simpa [Function.comp_def] using hA.comp hc.contMDiff
  have hBaff : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (fun s : ℝ => B (2-2*s)) := by
    have hc : ContDiff ℝ ∞ (fun s : ℝ => (2 : ℝ) - 2*s) := by
      simpa using (contDiff_const.sub (contDiff_const.mul contDiff_id) :
        ContDiff ℝ ∞ (fun s : ℝ => (2 : ℝ) - 2*s))
    simpa [Function.comp_def] using hB.comp hc.contMDiff
  -- Smoothness on the two open halves, by pointwise congruence with the
  -- corresponding affine composite (the closed formulas hold there).
  have hsmoothL : ContMDiffOn 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞
      (fun t : ℝ => e (t : loopCircle)) (Ioo (0 : ℝ) (1/2)) :=
    hAaff.contMDiffOn.congr
      (fun t ht => hleft t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
  have hsmoothR : ContMDiffOn 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞
      (fun t : ℝ => e (t : loopCircle)) (Ioo (1/2 : ℝ) 1) :=
    hBaff.contMDiffOn.congr
      (fun t ht => hright t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
  -- Nonzero actual velocities on each open half, through local equality and
  -- the already compiled affine chain rule.
  have hvelL : ∀ t ∈ Ioo (0 : ℝ) (1/2),
      mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
        (fun s : ℝ => e (s : loopCircle)) t (1 : ℝ) ≠ 0 := by
    intro t ht
    have hloc : (fun s : ℝ => e (s : loopCircle)) =ᶠ[𝓝 t]
        (fun s : ℝ => A (2*s)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hleft s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hv : mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (fun s : ℝ => A (2*s+0)) t (1 : ℝ) ≠ 0 :=
      affine_mfderiv_apply_one_ne_zero A hA hvA 2 0 (by norm_num) t
    have hfun : (fun s : ℝ => A (2*s+0)) = (fun s : ℝ => A (2*s)) := by
      funext s
      simp
    rw [hfun] at hv
    exact eventuallyEq_mfderiv_apply_one_ne_zero
      (fun s : ℝ => e (s : loopCircle)) (fun s : ℝ => A (2*s)) t hloc hv
  have hvelR : ∀ t ∈ Ioo (1/2 : ℝ) 1,
      mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
        (fun s : ℝ => e (s : loopCircle)) t (1 : ℝ) ≠ 0 := by
    intro t ht
    have hloc : (fun s : ℝ => e (s : loopCircle)) =ᶠ[𝓝 t]
        (fun s : ℝ => B (2-2*s)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hright s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hv : mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (fun s : ℝ => B ((-2)*s+2)) t (1 : ℝ) ≠ 0 :=
      affine_mfderiv_apply_one_ne_zero B hB hvB (-2) 2 (by norm_num) t
    have hfun : (fun s : ℝ => B ((-2)*s+2)) = (fun s : ℝ => B (2-2*s)) := by
      funext s
      congr 1
      ring
    rw [hfun] at hv
    exact eventuallyEq_mfderiv_apply_one_ne_zero
      (fun s : ℝ => e (s : loopCircle)) (fun s : ℝ => B (2-2*s)) t hloc hv
  exact ⟨e, he, hfirst, hsecond, hrange', hleft, hright,
    hsmoothL, hsmoothR, hvelL, hvelR⟩

end Poincare4D.PiecewiseSmoothWhitneyCircle
