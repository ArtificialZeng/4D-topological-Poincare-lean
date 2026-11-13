import HMNeatR21Set

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.HM
open DifferentialGeometry.Topology NativeComparisonTransport

theorem patchCutoff_deriv_zero (s : ℝ) (h : patchCutoff s = 0 ∨ patchCutoff s = 1) :
    deriv patchCutoff s = 0 := by
  rcases h with h | h
  · have hm : IsLocalMin patchCutoff s := by
      filter_upwards [] with t
      rw [h]
      exact (patchCutoff_bounds t).1
    exact hm.deriv_eq_zero
  · have hm : IsLocalMax patchCutoff s := by
      filter_upwards [] with t
      rw [h]
      exact (patchCutoff_bounds t).2
    exact hm.deriv_eq_zero

theorem patchCutoff_hasDeriv_zero (s : ℝ) (h : patchCutoff s = 0 ∨ patchCutoff s = 1) :
    HasDerivAt patchCutoff 0 s := by
  have hd := (patchCutoff_smooth.differentiable (by norm_num) s).hasDerivAt
  simpa only [patchCutoff_deriv_zero s h] using hd

theorem right_deriv_nonneg {g : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt g d 1) (hg1 : g 1 = 0)
    (hg : ∀ᶠ t in 𝓝[>] (1:ℝ), 0 ≤ g t) : 0 ≤ d := by
  by_contra hn
  have hdn : d < 0 := lt_of_not_ge hn
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hle : 𝓝[>] (1:ℝ) ≤ 𝓝[≠] (1:ℝ) :=
    nhdsWithin_mono _ (fun t ht => ne_of_gt ht)
  have hl := hd.mono_left hle
  have hs := hl.eventually (Iio_mem_nhds hdn)
  obtain ⟨t,hts,htg,ht⟩ := (hs.and (hg.and self_mem_nhdsWithin)).exists
  have hp : 0 < t-1 := sub_pos.mpr ht
  have hnon : 0 ≤ slope g 1 t := by
    rw [slope_def_field,hg1,sub_zero]
    exact div_nonneg htg hp.le
  exact (not_lt_of_ge hnon) hts

theorem convex_blend_zero {a b q : ℝ} (hq : 0 < q ∧ q < 1)
    (hs : 0 ≤ a ↔ 0 ≤ b) (h : (1-q)*a+q*b = 0) : a = 0 ∧ b = 0 := by
  have hb : 0 ≤ b := (nonneg_convex_blend a b q ⟨hq.1.le,hq.2.le⟩ hs).mp h.ge
  have ha := hs.mpr hb
  have hqa := mul_nonneg (sub_pos.mpr hq.2).le ha
  have hqb := mul_nonneg hq.1.le hb
  have hza : (1-q)*a = 0 := by linarith
  have hzb : q*b = 0 := by linarith
  exact ⟨(mul_eq_zero.mp hza).resolve_left (sub_pos.mpr hq.2).ne',
    (mul_eq_zero.mp hzb).resolve_left hq.1.ne'⟩

theorem blend_hasDeriv {g m q : ℝ → ℝ} {gd md qd : ℝ}
    (hg : HasDerivAt g gd 1) (hm : HasDerivAt m md 1) (hq : HasDerivAt q qd 1) :
    HasDerivAt (fun t => (1-q t)*g t+q t*m t)
      ((1-q 1)*gd+q 1*md+qd*(m 1-g 1)) 1 := by
  have h := (((hasDerivAt_const 1 1).sub hq).mul hg).add (hq.mul hm)
  convert h using 1 <;> (try funext t) <;> simp [Pi.add_apply,Pi.sub_apply,Pi.mul_apply] <;> ring

section Manifold
variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace Q] [ChartedSpace H Q]

/-- Vector-valued manifold derivatives have the same zero predicate as manifold derivatives. -/
theorem critical_iff_mvfderiv_zero (f : Q → ℝ) (x : Q) :
    Morse.IsCriticalPointAt I f x ↔ mvfderiv I f x = 0 := by
  constructor
  · intro h
    change mfderiv I 𝓘(ℝ) f x = 0 at h
    simp [mvfderiv,h]
  · intro h
    change mfderiv I 𝓘(ℝ) f x = 0
    ext v
    apply (NormedSpace.fromTangentSpace (f x)).injective
    have hv := congrArg (fun l => l v) h
    simpa [mvfderiv] using hv

theorem mvfderiv_cutoff_zero (s : Q → ℝ) (x : Q)
    (hs : MDifferentiableAt I 𝓘(ℝ) s x)
    (h : patchCutoff (s x) = 0 ∨ patchCutoff (s x) = 1) :
    mvfderiv I (patchCutoff ∘ s) x = 0 := by
  have hd := patchCutoff_hasDeriv_zero (s x) h
  have hscalar : mfderiv 𝓘(ℝ) 𝓘(ℝ) patchCutoff (s x) = 0 := by
    rw [mfderiv_eq_fderiv,hd.hasFDerivAt.fderiv]
    simp
  have hmd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) patchCutoff (s x) :=
    patchCutoff_smooth.contMDiff.contMDiffAt.mdifferentiableAt (by norm_num)
  rw [mvfderiv,mfderiv_comp x hmd hs,hscalar]
  simp

theorem mvfderiv_blend_zero {g m q : Q → ℝ} {x : Q}
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) (hm : MDifferentiableAt I 𝓘(ℝ) m x)
    (hq : MDifferentiableAt I 𝓘(ℝ) q x) (hval : q x = 0) (hd : mvfderiv I q x = 0) :
    mvfderiv I (fun y => g y+q y*(m y-g y)) x = mvfderiv I g x := by
  change mvfderiv I (g+q*(m-g)) x = mvfderiv I g x
  rw [mvfderiv_add hg (hq.mul (hm.sub hg)),mvfderiv_mul hq (hm.sub hg)]
  simp [hval,hd]

theorem mvfderiv_blend_one {g m q : Q → ℝ} {x : Q}
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) (hm : MDifferentiableAt I 𝓘(ℝ) m x)
    (hq : MDifferentiableAt I 𝓘(ℝ) q x) (hval : q x = 1) (hd : mvfderiv I q x = 0) :
    mvfderiv I (fun y => g y+q y*(m y-g y)) x = mvfderiv I m x := by
  change mvfderiv I (g+q*(m-g)) x = mvfderiv I m x
  rw [mvfderiv_add hg (hq.mul (hm.sub hg)),mvfderiv_mul hq (hm.sub hg),
    mvfderiv_sub hm hg]
  simp [hval,hd]

end Manifold
end Poincare4D.H1.Handle.HM
