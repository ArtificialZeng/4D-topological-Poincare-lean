import OriginalEndpointClockTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace Poincare4D.ActualOriginalCornerEndpointClocks
open CleanArcRealization WhitneyBoundaryRealization

/-- Equality only on the closed real interval still determines the first
column at both endpoints, by uniqueness of the derivative within that interval.
No equality on an open neighbourhood of the endpoint is assumed. -/
theorem first_column_of_closed_axis_eq (f g : Plane → FourSpace)
    (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1)
    (hf : DifferentiableAt ℝ f (t : Plane))
    (hg : DifferentiableAt ℝ g (t : Plane))
    (he : EqOn (fun u : ℝ => f (u : Plane))
      (fun u : ℝ => g (u : Plane)) (Icc (-1 : ℝ) 1)) :
    fderiv ℝ f (t : Plane) 1 = fderiv ℝ g (t : Plane) 1 := by
  have hi : DifferentiableAt ℝ (Complex.ofReal : ℝ → Plane) t :=
    Complex.ofRealCLM.differentiableAt
  have hf' : DifferentiableAt ℝ (f ∘ Complex.ofReal) t := hf.comp t hi
  have hg' : DifferentiableAt ℝ (g ∘ Complex.ofReal) t := hg.comp t hi
  have hu : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) t :=
    uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) t ht
  have hh : fderiv ℝ (f ∘ Complex.ofReal) t =
      fderiv ℝ (g ∘ Complex.ofReal) t := by
    rw [← fderivWithin_eq_fderiv hu hf', ← fderivWithin_eq_fderiv hu hg']
    exact fderivWithin_congr' he ht
  have hv := DFunLike.congr_fun hh (1 : ℝ)
  have hiD : fderiv ℝ Complex.ofReal t = Complex.ofRealCLM :=
    Complex.ofRealCLM.hasFDerivAt.fderiv
  rw [fderiv_comp t hf hi, fderiv_comp t hg hi,
    hiD] at hv
  simpa using hv

/-- The actual radial map fixes the two endpoints and has its genuine
two-dimensional derivative there. Only local differentiability is needed. -/
theorem fderiv_comp_radial_endpoint (δ : Plane → FourSpace) (e : ℝ)
    (he : e = -1 ∨ e = 1) (hδ : DifferentiableAt ℝ δ (e : Plane)) :
    fderiv ℝ (δ ∘ UpperArc.radial) (e : Plane) =
      (fderiv ℝ δ (e : Plane)).comp (UpperArc.derivative e) := by
  have hfix : UpperArc.radial (e : Plane) = (e : Plane) := by
    rw [UpperArc.radial_real]
    rcases he with rfl | rfl <;> simp
  have hd : HasFDerivAt δ (fderiv ℝ δ (e : Plane)) (UpperArc.radial (e : Plane)) := by
    rw [hfix]
    exact hδ.hasFDerivAt
  exact (hd.comp (e : Plane) (UpperArc.hasFDerivAt_radial e)).fderiv

/-- The real clocks of a diameter and an upper semicircle force these four
literal tangent equalities. The last sign is the true right-end reversal. -/
theorem endpoint_clocks_of_closed_axis_eq (δ χ σ : Plane → FourSpace)
    (hδ : ∀ e : ℝ, e = -1 ∨ e = 1 → DifferentiableAt ℝ δ (e : Plane))
    (hχ : ∀ e : ℝ, e = -1 ∨ e = 1 → DifferentiableAt ℝ χ (e : Plane))
    (hσ : ∀ e : ℝ, e = -1 ∨ e = 1 → DifferentiableAt ℝ σ (e : Plane))
    (hdiam : EqOn (fun t : ℝ => χ (t : Plane))
      (fun t : ℝ => δ (t : Plane)) (Icc (-1 : ℝ) 1))
    (hcircle : EqOn (fun t : ℝ => σ (t : Plane))
      (fun t : ℝ => δ (UpperArc.radial (t : Plane))) (Icc (-1 : ℝ) 1)) :
    fderiv ℝ δ (-1 : Plane) 1 = fderiv ℝ χ (-1 : Plane) 1 ∧
    fderiv ℝ δ (1 : Plane) 1 = fderiv ℝ χ (1 : Plane) 1 ∧
    fderiv ℝ δ (-1 : Plane) Complex.I = fderiv ℝ σ (-1 : Plane) 1 ∧
    fderiv ℝ δ (1 : Plane) Complex.I = -fderiv ℝ σ (1 : Plane) 1 := by
  have hrL : UpperArc.radial (-1 : Plane) = (-1 : Plane) := by
    simpa using (UpperArc.radial_real (-1))
  have hrR : UpperArc.radial (1 : Plane) = (1 : Plane) := by
    simpa using (UpperArc.radial_real 1)
  have hcomp (e : ℝ) (he : e = -1 ∨ e = 1) :
      DifferentiableAt ℝ (δ ∘ UpperArc.radial) (e : Plane) := by
    have hx : UpperArc.radial (e : Plane) = (e : Plane) := by
      rcases he with rfl | rfl
      · simpa only [Complex.ofReal_neg, Complex.ofReal_one] using hrL
      · exact hrR
    exact (hx.symm ▸ hδ e he).comp (e : Plane)
      (UpperArc.hasFDerivAt_radial e).differentiableAt
  have hsL := first_column_of_closed_axis_eq σ (δ ∘ UpperArc.radial)
    (-1) (by simp) (hσ (-1) (Or.inl rfl)) (hcomp (-1) (Or.inl rfl)) hcircle
  have hsR := first_column_of_closed_axis_eq σ (δ ∘ UpperArc.radial)
    1 (by simp) (hσ 1 (Or.inr rfl)) (hcomp 1 (Or.inr rfl)) hcircle
  have dL : UpperArc.derivative (-1) (1 : Plane) = Complex.I := by
    apply Complex.ext <;> norm_num [UpperArc.derivative, UpperArc.velocity, UpperArc.circle]
  have dR : UpperArc.derivative 1 (1 : Plane) = -Complex.I := by
    apply Complex.ext <;> norm_num [UpperArc.derivative, UpperArc.velocity, UpperArc.circle]
  have hcL := fderiv_comp_radial_endpoint δ (-1) (Or.inl rfl) (hδ (-1) (Or.inl rfl))
  have hcR := fderiv_comp_radial_endpoint δ 1 (Or.inr rfl) (hδ 1 (Or.inr rfl))
  rw [hcL, ContinuousLinearMap.comp_apply, dL] at hsL
  rw [hcR, ContinuousLinearMap.comp_apply, dR, map_neg] at hsR
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using (first_column_of_closed_axis_eq χ δ (-1) (by simp)
      (hχ (-1) (Or.inl rfl)) (hδ (-1) (Or.inl rfl)) hdiam).symm
  · simpa using (first_column_of_closed_axis_eq χ δ 1 (by simp)
      (hχ 1 (Or.inr rfl)) (hδ 1 (Or.inr rfl)) hdiam).symm
  · simpa using hsL.symm
  · simpa using (congrArg Neg.neg hsR).symm

end Poincare4D.ActualOriginalCornerEndpointClocks
