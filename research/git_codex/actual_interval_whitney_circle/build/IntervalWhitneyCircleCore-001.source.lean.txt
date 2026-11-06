import IntervalWhitneyCircleLiteral

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff
open DifferentialGeometry.Topology
open Poincare4D.WhitneyBoundaryCircle
open Poincare4D.WhitneyCircleLocalDerivativeHint

namespace Poincare4D.ActualIntervalWhitneyCircle

/- The pointwise affine calculation is adapted from LocalDerivativeHint.
The circle proof follows DS101, replacing global injectivity and regularity
with the two actual closed-interval restrictions. -/
private theorem affine_velocity_ne_zero_at
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold (𝓡∂ 4) ∞ X]
    (A : ℝ → X) (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (a b : ℝ) (ha : a ≠ 0) (t : ℝ)
    (hv : mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A (a*t+b) (1 : ℝ) ≠ 0) :
    mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (fun s => A (a*s+b)) t (1 : ℝ) ≠ 0 := by
  have hc : ContDiff ℝ ∞ (fun s : ℝ => a*s+b) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hd : HasDerivAt (fun s : ℝ => a*s+b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  have hlin : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun s : ℝ => a*s+b) t (1 : ℝ) = a := by
    rw [mfderiv_eq_fderiv]
    change (fderiv ℝ (fun s : ℝ => a*s+b) t) (1 : ℝ) = a
    rw [fderiv_apply_one_eq_deriv, hd.deriv]
  have hchain := mfderiv_comp_apply (g := A) (f := fun s : ℝ => a*s+b) (x := t)
    (hA.mdifferentiableAt (by simp)) (hc.contMDiff.mdifferentiableAt (by simp)) (1 : ℝ)
  have hvalue : mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (fun s => A (a*s+b)) t (1 : ℝ) =
      a • mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A (a*t+b) (1 : ℝ) := by
    calc
      _ = (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A (a*t+b))
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun s : ℝ => a*s+b) t (1 : ℝ)) := hchain
      _ = (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A (a*t+b)) a :=
        congrArg (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A (a*t+b)) hlin
      _ = a • mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A (a*t+b) (1 : ℝ) := by
        have hs := (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A (a*t+b)).map_smul a (1 : ℝ)
        change (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A (a*t+b)) (a * (1 : ℝ)) =
          a • mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A (a*t+b) (1 : ℝ) at hs
        simpa only [mul_one] using hs
  rw [hvalue]
  exact smul_ne_zero ha hv

theorem actual_interval_whitney_circle : intervalWhitneyCircleTarget := by
  intro X _ _ _ _ A B hA hB hAinj hBinj hvA hvB h0 h1 hcross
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
    exact Subtype.ext (hAinj s.property t.property hst)
  have hδ₀inj : Function.Injective δ₀ := by
    intro s t hst
    exact Subtype.ext (hBinj s.property t.property hst)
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
    have hParameter : 2*t+0 ∈ Icc (0:ℝ) 1 :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hv : mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (fun s : ℝ => A (2*s+0)) t (1 : ℝ) ≠ 0 :=
      affine_velocity_ne_zero_at A hA 2 0 (by norm_num) t (hvA _ hParameter)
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
    have hParameter : (-2)*t+2 ∈ Icc (0:ℝ) 1 :=
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hv : mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (fun s : ℝ => B ((-2)*s+2)) t (1 : ℝ) ≠ 0 :=
      affine_velocity_ne_zero_at B hB (-2) 2 (by norm_num) t (hvB _ hParameter)
    have hfun : (fun s : ℝ => B ((-2)*s+2)) = (fun s : ℝ => B (2-2*s)) := by
      funext s
      congr 1
      ring
    rw [hfun] at hv
    exact eventuallyEq_mfderiv_apply_one_ne_zero
      (fun s : ℝ => e (s : loopCircle)) (fun s : ℝ => B (2-2*s)) t hloc hv
  exact ⟨e, he, hfirst, hsecond, hrange', hleft, hright,
    hsmoothL, hsmoothR, hvelL, hvelR⟩

end Poincare4D.ActualIntervalWhitneyCircle
#print axioms Poincare4D.ActualIntervalWhitneyCircle.actual_interval_whitney_circle
