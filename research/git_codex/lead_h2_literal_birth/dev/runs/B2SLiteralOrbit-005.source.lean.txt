import B2SBirthCore
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Set Function Filter
open scoped Topology
namespace Poincare4D.B2S

def literalOrbitCoordinate (r t : ℝ) : ℝ :=
  r*((1-Real.exp (-6*r*t))/(1+Real.exp (-6*r*t)))

def literalOrbit (r : ℝ) (t : ℝ) : E5 := axis (literalOrbitCoordinate r t)

private theorem literalOrbitCoordinate_deriv (r t : ℝ) :
    HasDerivAt (literalOrbitCoordinate r) (3*r^2-3*(literalOrbitCoordinate r t)^2) t := by
  have he := ((hasDerivAt_id t).const_mul (-6*r)).exp
  have hd : 1+Real.exp (-6*r*t) ≠ 0 := by positivity
  have h := ((he.const_sub 1).div (he.const_add 1) hd).const_mul r
  change HasDerivAt (literalOrbitCoordinate r) _ t at h
  convert h using 1
  simp only [literalOrbitCoordinate, id, mul_one]
  field_simp [hd]
  ring

theorem literalOrbit_equation (r t : ℝ) :
    HasDerivAt (literalOrbit r) (birthVector (3*r^2) (literalOrbit r t)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  by_cases hi : i = 0
  · subst i
    simpa [literalOrbit,axis,birthVector] using literalOrbitCoordinate_deriv r t
  · simpa [literalOrbit,axis,birthVector,hi] using (hasDerivAt_const t (0 : ℝ))

theorem literalOrbit_in_segment {r : ℝ} (hr : 0 < r) (t : ℝ) :
    literalOrbit r t ∈ axis '' Icc (-r) r := by
  have he := Real.exp_pos (-6*r*t)
  have hd : 0 < 1+Real.exp (-6*r*t) := by positivity
  have hl : -1 ≤ (1-Real.exp (-6*r*t))/(1+Real.exp (-6*r*t)) := by
    rw [le_div_iff₀ hd]
    linarith
  have hu : (1-Real.exp (-6*r*t))/(1+Real.exp (-6*r*t)) ≤ 1 := by
    rw [div_le_iff₀ hd]
    linarith
  refine ⟨literalOrbitCoordinate r t,⟨?_,?_⟩,rfl⟩
  · simpa [literalOrbitCoordinate] using mul_le_mul_of_nonneg_left hl hr.le
  · simpa [literalOrbitCoordinate] using mul_le_mul_of_nonneg_left hu hr.le

private theorem literalOrbitCoordinate_neg (r t : ℝ) :
    literalOrbitCoordinate r (-t) = -literalOrbitCoordinate r t := by
  have he := Real.exp_pos (-6*r*t)
  have hd : 1+Real.exp (-6*r*t) ≠ 0 := by positivity
  have hdinv : 1+(Real.exp (-6*r*t))⁻¹ ≠ 0 := by positivity
  rw [literalOrbitCoordinate,literalOrbitCoordinate,
    show -6*r*(-t) = -(-6*r*t) by ring,Real.exp_neg]
  field_simp
  ring

private theorem literalOrbitCoordinate_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (literalOrbitCoordinate r) atTop (𝓝 r) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-6*r*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (show -6*r < 0 by linarith))
  have hn := he.const_sub 1
  have hd := he.const_add 1
  have h := (hn.div hd (show 1+(0 : ℝ) ≠ 0 by norm_num)).const_mul r
  unfold literalOrbitCoordinate
  simpa [neg_mul] using h

theorem literalOrbit_limits {r : ℝ} (hr : 0 < r) :
    Tendsto (literalOrbit r) atBot (𝓝 (axis (-r))) ∧
    Tendsto (literalOrbit r) atTop (𝓝 (axis r)) := by
  have ha : Continuous axis := continuous_pi fun i => by
    by_cases hi : i = 0
    · simp only [axis,hi,ite_true]
      change Continuous (id : ℝ → ℝ)
      exact continuous_id
    · simpa [axis,hi] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  have ht := literalOrbitCoordinate_atTop hr
  have hb : Tendsto (literalOrbitCoordinate r) atBot (𝓝 (-r)) := by
    have h := ht.neg.comp (show Tendsto (fun t : ℝ => -t) atBot atTop from tendsto_neg_atBot_atTop)
    change Tendsto (fun t : ℝ => -literalOrbitCoordinate r (-t)) atBot (𝓝 (-r)) at h
    simpa only [literalOrbitCoordinate_neg,neg_neg] using h
  exact ⟨(ha.tendsto _).comp hb,(ha.tendsto _).comp ht⟩

private theorem linear_orbit_zero {k : ℝ} {f : ℝ → ℝ} {l : Filter ℝ} [NeBot l]
    (hd : ∀ t, HasDerivAt f (k*f t) t) (hf : Tendsto f l (𝓝 0))
    (he : Tendsto (fun t : ℝ => Real.exp (-k*t)) l (𝓝 0)) :
    ∀ t, f t = 0 := by
  let g (t : ℝ) := f t * Real.exp (-k*t)
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    have h := (hd t).mul (((hasDerivAt_id t).const_mul (-k)).exp)
    change HasDerivAt g _ t at h
    convert h using 1
    simp only [id,mul_one]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv)
  intro t
  have hlim : Tendsto g l (𝓝 (g t)) := by
    rw [show g = fun _ => g t from funext (fun z => hconst z t)]
    exact tendsto_const_nhds
  have hzero : Tendsto g l (𝓝 0) := by simpa [g] using hf.mul he
  exact (mul_eq_zero.mp (tendsto_nhds_unique hlim hzero)).resolve_right
    (Real.exp_ne_zero _)

private theorem scalar_birth_unique {r t₀ : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (3*r^2-3*(f t)^2) t)
    (hg : ∀ t, HasDerivAt g (3*r^2-3*(g t)^2) t)
    (he : f t₀ = g t₀) : f = g := by
  let k (t : ℝ) := 3*(f t+g t)
  have hfc : Differentiable ℝ f := fun t => (hf t).differentiableAt
  have hgc : Differentiable ℝ g := fun t => (hg t).differentiableAt
  have hk : Continuous k := (hfc.continuous.add hgc.continuous).const_mul 3
  let A (t : ℝ) := ∫ u in 0..t, k u
  have hA (t : ℝ) : HasDerivAt A (k t) t :=
    intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable _ _)
      hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  let err (t : ℝ) := (f t-g t)*Real.exp (A t)
  have herr (t : ℝ) : HasDerivAt err 0 t := by
    convert ((hf t).sub (hg t)).mul (hA t).exp using 1
    dsimp [k]
    ring
  have hc := is_const_of_deriv_eq_zero (fun t => (herr t).differentiableAt)
    (fun t => (herr t).deriv)
  funext t
  have hz := hc t t₀
  have h0 : err t₀ = 0 := by simp [err,he]
  rw [h0] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (Real.exp_ne_zero _))

/-- Every complete frozen-model connecting orbit is a translate of the explicit axis orbit. -/
theorem literalOrbit_unique {r : ℝ} (hr : 0 < r) (c : ℝ → E5)
    (hc : ∀ t, HasDerivAt c (birthVector (3*r^2) (c t)) t)
    (hb : Tendsto c atBot (𝓝 (axis (-r)))) (ht : Tendsto c atTop (𝓝 (axis r))) :
    ∃ a : ℝ, ∀ t, c t = literalOrbit r (t+a) := by
  have hd t i := hasDerivAt_pi.mp (hc t) i
  have hbot i := tendsto_pi_nhds.mp hb i
  have htop i := tendsto_pi_nhds.mp ht i
  have hexpTop : Tendsto (fun t : ℝ => Real.exp (-(2 : ℝ)*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hexpBot : Tendsto (fun t : ℝ => Real.exp (-(-2 : ℝ)*t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos (by norm_num)).mpr tendsto_id)
  have h1 : ∀ t, c t 1 = 0 := linear_orbit_zero
    (fun t => by simpa [birthVector] using hd t 1) (by simpa [axis] using htop 1) hexpTop
  have h2 : ∀ t, c t 2 = 0 := linear_orbit_zero
    (fun t => by simpa [birthVector] using hd t 2) (by simpa [axis] using htop 2) hexpTop
  have h3 : ∀ t, c t 3 = 0 := linear_orbit_zero
    (fun t => by simpa [birthVector] using hd t 3) (by simpa [axis] using hbot 3) hexpBot
  have h4 : ∀ t, c t 4 = 0 := linear_orbit_zero
    (fun t => by simpa [birthVector] using hd t 4) (by simpa [axis] using hbot 4) hexpBot
  have hf (t : ℝ) : HasDerivAt (fun z => c z 0) (3*r^2-3*(c t 0)^2) t := by
    simpa [birthVector] using hd t 0
  have hbot0 : Tendsto (fun t => c t 0) atBot (𝓝 (-r)) := by simpa [axis] using hbot 0
  have htop0 : Tendsto (fun t => c t 0) atTop (𝓝 r) := by simpa [axis] using htop 0
  obtain ⟨u,hu⟩ := (hbot0.eventually_lt_const (neg_neg_of_pos hr)).exists
  obtain ⟨v,hv⟩ := (htop0.eventually_const_lt hr).exists
  have hcont : Continuous (fun t => c t 0) :=
    continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)
  obtain ⟨t₀,hzero⟩ := intermediate_value_univ u v hcont (show 0 ∈ Icc (c u 0) (c v 0) from
    ⟨hu.le,hv.le⟩)
  have hshift (t : ℝ) :
      HasDerivAt (fun z => literalOrbitCoordinate r (z + -t₀))
        (3*r^2-3*(literalOrbitCoordinate r (t + -t₀))^2) t := by
    simpa [id, Function.comp_def] using (literalOrbitCoordinate_deriv r (t + -t₀)).comp t
      ((hasDerivAt_id t).add_const (-t₀))
  have heq := scalar_birth_unique hf hshift (t₀ := t₀) (by
    change c t₀ 0 = 0 at hzero
    rw [hzero]
    simp [literalOrbitCoordinate])
  refine ⟨-t₀,?_⟩
  intro t
  funext i
  fin_cases i
  · simpa [literalOrbit,axis] using congrFun heq t
  · simp [literalOrbit,axis,h1]
  · simp [literalOrbit,axis,h2]
  · simp [literalOrbit,axis,h3]
  · simp [literalOrbit,axis,h4]

end Poincare4D.B2S
