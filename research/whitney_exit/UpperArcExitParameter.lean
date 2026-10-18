import HalfDiskSourceGeometry
import HalfDiskClearingInputs
import CleanDiskExitArc
import Mathlib.Order.Interval.Set.Infinite

/-! Actual upper-arc exit parameters. The reparameterization is a literal
rational inverse of the existing circle coordinates on an actual smooth open
neighborhood; no global injectivity or global smoothness of phi is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.WhitneyExit.UpperArcExitParameter
open Set Filter Metric Topology Function
open WhitneyBoundaryConsumer.HalfDiskParameter
open WhitneyBoundaryRealization
open Poincare4D.CoreReembedding.CleanDiskExitArc
open scoped ContDiff

private theorem fixed_of_unit_upper {z : ℂ} (hz : ‖z‖ = 1) (him : 0 ≤ z.im) :
    phi z = z ∧ psi z = z := by
  have hn : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  have hs : height z = z.im ^ 2 := by
    have hh : z.re ^ 2 + z.im ^ 2 = 1 := by
      simpa only [Complex.normSq_apply, pow_two] using hn
    dsimp [height]
    nlinarith
  have hroot : Real.sqrt (height z) = z.im := by rw [hs, Real.sqrt_sq him]
  have hpsi : psi z = z := by
    apply Complex.ext
    · rfl
    · change 2 * z.im - Real.sqrt (height z) = z.im
      rw [hroot]
      ring
  refine ⟨?_, hpsi⟩
  calc
    phi z = phi (psi z) := congrArg phi hpsi.symm
    _ = z := phi_psi_of_mem_closedHalfDisk ⟨hz.le, him⟩

/-- Every open upper-arc parameter is a noncorner unit-circle point fixed by
both actual disk/half-disk coordinate maps. -/
theorem circle_data (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ‖UpperArc.circle t‖ = 1 ∧ 0 < (UpperArc.circle t).im ∧
      phi (UpperArc.circle t) = UpperArc.circle t ∧
      psi (UpperArc.circle t) = UpperArc.circle t ∧ UpperArc.circle t ∉ corners := by
  have him : 0 < (UpperArc.circle t).im := by
    change 0 < (1-t^2)/(1+t^2)
    apply div_pos _ (UpperArc.denominator_pos t)
    have hprod : 0 < (1-t)*(1+t) := mul_pos (by linarith [ht.2]) (by linarith [ht.1])
    nlinarith
  obtain ⟨hphi, hpsi⟩ := fixed_of_unit_upper (UpperArc.norm_circle t) him.le
  refine ⟨UpperArc.norm_circle t, him, hphi, hpsi, ?_⟩
  intro hc
  simp only [corners, mem_insert_iff, mem_singleton_iff] at hc
  rcases hc with hc | hc <;> rw [hc] at him <;> norm_num at him

/-- The actual inverse circle coordinate of the standard rotated boundary
curve. It is required to be smooth only on its genuine nonzero-denominator domain. -/
def exitParameter (t u : ℝ) : ℝ :=
  (boundaryCurve (UpperArc.circle t) u).re / (1 + (boundaryCurve (UpperArc.circle t) u).im)

/-- A fixed open smooth neighborhood, nonzero velocity, and the exact boundary
germ are all constructed from the same literal reparameterization. -/
theorem exitParameter_data (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ∃ V : Set ℝ, IsOpen V ∧ (0 : ℝ) ∈ V ∧
      ContDiffOn ℝ ∞ (exitParameter t) V ∧ exitParameter t 0 = t ∧
      deriv (exitParameter t) 0 ≠ 0 ∧
      (∀ᶠ u in 𝓝 (0 : ℝ),
        phi (boundaryCurve (UpperArc.circle t) u) = UpperArc.circle (exitParameter t u)) ∧
      (∀ᶠ u in 𝓝 (0 : ℝ), exitParameter t u ∈ Ioo (-1 : ℝ) 1) := by
  let q := UpperArc.circle t
  have hq := circle_data t ht
  have hγ : ContDiff ℝ ∞ (boundaryCurve q) := contDiff_boundaryCurve q
  have hre : ContDiff ℝ ∞ (fun u : ℝ => (boundaryCurve q u).re) :=
    Complex.reCLM.contDiff.comp hγ
  have hden : ContDiff ℝ ∞ (fun u : ℝ => 1 + (boundaryCurve q u).im) :=
    contDiff_const.add (Complex.imCLM.contDiff.comp hγ)
  let V : Set ℝ := {u | 1 + (boundaryCurve q u).im ≠ 0}
  have hV : IsOpen V := (isClosed_singleton.preimage hden.continuous).isOpen_compl
  have h0V : (0 : ℝ) ∈ V := by
    change 1 + (boundaryCurve q 0).im ≠ 0
    rw [boundaryCurve_zero]
    exact ne_of_gt (by dsimp [q]; linarith [hq.2.1])
  have hr : ContDiffOn ℝ ∞ (exitParameter t) V :=
    hre.contDiffOn.div hden.contDiffOn (fun _ hu => hu)
  have hrAt : ContDiffAt ℝ ∞ (exitParameter t) 0 := hr.contDiffAt (hV.mem_nhds h0V)
  have hr0 : exitParameter t 0 = t := by
    simpa only [exitParameter, boundaryCurve_zero] using UpperArc.circle_parameter t
  have hpos : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < (boundaryCurve q u).im :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp hγ.continuous)).mem_nhds
      (by
        change 0 < (boundaryCurve q 0).im
        rw [boundaryCurve_zero]
        exact hq.2.1)
  have hcurve : boundaryCurve q =ᶠ[𝓝 (0 : ℝ)] (UpperArc.circle ∘ exitParameter t) := by
    filter_upwards [hpos] with u hu
    have hnorm : Complex.normSq (boundaryCurve q u) = 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_boundaryCurve hq.1, one_pow]
    obtain ⟨s, _, hs⟩ := WhitneyFillingPosition.circle_parameter_of_upper hnorm hu.le
    have hparam : exitParameter t u = s := by
      change (boundaryCurve q u).re / (1+(boundaryCurve q u).im) = s
      rw [← hs, UpperArc.circle_parameter]
    change boundaryCurve q u = UpperArc.circle (exitParameter t u)
    rw [hparam, hs]
  have hderiv : deriv (exitParameter t) 0 ≠ 0 := by
    intro he
    have hc := (UpperArc.hasDerivAt_circle (exitParameter t 0)).scomp 0
      (hrAt.differentiableAt (by simp)).hasDerivAt
    have hz : deriv (boundaryCurve q) 0 = 0 := by
      rw [hcurve.deriv_eq, hc.deriv, he, zero_smul]
    have hqne : q ≠ 0 := by
      intro hzero
      have hn : ‖q‖ = 1 := hq.1
      rw [hzero, norm_zero] at hn
      norm_num at hn
    exact (mul_ne_zero hqne Complex.I_ne_zero)
      ((deriv_boundaryCurve_zero q).symm.trans hz)
  refine ⟨V, hV, h0V, hr, hr0, hderiv, ?_, ?_⟩
  · filter_upwards [hpos, hcurve] with u hu hcu
    exact (fixed_of_unit_upper (norm_boundaryCurve hq.1 u) hu.le).1.trans hcu
  · exact hrAt.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hr0.symm ▸ ht))

/-- A genuine open upper-arc parameter avoids the complete finite parameter
exception set. No restriction of that exceptional set is substituted. -/
theorem exists_avoiding_exceptional (E : Set ℂ) (hE : E.Finite) :
    ∃ t ∈ Ioo (-1 : ℝ) 1, UpperArc.circle t ∉ exceptionalParameters E := by
  have hbad : (UpperArc.circle ⁻¹' exceptionalParameters E).Finite :=
    (finite_exceptionalParameters hE).preimage UpperArc.circle_injective.injOn
  exact (Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).exists_notMem_finite hbad

end Poincare4D.WhitneyExit.UpperArcExitParameter
