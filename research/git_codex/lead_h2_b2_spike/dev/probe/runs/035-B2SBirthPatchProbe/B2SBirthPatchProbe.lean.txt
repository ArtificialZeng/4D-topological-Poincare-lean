import B2SBirthDerivative
noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.B2S

def blend (χ : E5 → ℝ) (s : ℝ) (x : E5) : ℝ :=
  x 0 + χ x * (birth s x - x 0)

def blendD (χ : E5 → ℝ) (s : ℝ) (x : E5) (dχ : E5 →L[ℝ] ℝ) : E5 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj 0 + χ x • (birthD s x - ContinuousLinearMap.proj 0) +
    (birth s x - x 0) • dχ

theorem hasFDerivAt_blend {χ : E5 → ℝ} {x : E5} {dχ : E5 →L[ℝ] ℝ}
    (hχ : HasFDerivAt χ dχ x) (s : ℝ) :
    HasFDerivAt (blend χ s) (blendD χ s x dχ) x := by
  have h0 : HasFDerivAt (fun y : E5 => y 0) (ContinuousLinearMap.proj 0) x :=
    (ContinuousLinearMap.proj 0 : E5 →L[ℝ] ℝ).hasFDerivAt
  convert h0.add (hχ.mul ((hasFDerivAt_birth s x).sub h0)) using 1
  all_goals first | rfl | (ext v; simp [blendD]; ring)

theorem blend_eq_on_core {χ : E5 → ℝ} {O : Set E5} (hχ : EqOn χ 1 O) (s : ℝ) :
    EqOn (blend χ s) (birth s) O := by
  intro x hx
  simp [blend,hχ hx]

theorem blend_eq_outside {χ : E5 → ℝ} {K : Set E5} (hχ : EqOn χ 0 Kᶜ) (s : ℝ) :
    EqOn (blend χ s) (fun x => x 0) Kᶜ := by
  intro x hx
  simp [blend,hχ hx]

/-- Exact annular derivative that a compact-gluing argument must control.
Smoothness and support of χ alone do not establish that this is nonzero. -/
theorem blend_axis_derivative {χ : E5 → ℝ} {x : E5} {dχ : E5 →L[ℝ] ℝ}
    (hχ : HasFDerivAt χ dχ x) (s : ℝ) :
    fderiv ℝ (blend χ s) x (Pi.single 0 1) =
      1 + χ x * (3*x 0^2-s-1) + (birth s x-x 0)*dχ (Pi.single 0 1) := by
  rw [(hasFDerivAt_blend hχ s).fderiv]
  simp [blendD,birthD]

theorem blend_noncritical_of_axis {χ : E5 → ℝ} {x : E5} {dχ : E5 →L[ℝ] ℝ}
    (hχ : HasFDerivAt χ dχ x) (s : ℝ)
    (hne : 1 + χ x*(3*x 0^2-s-1) + (birth s x-x 0)*dχ (Pi.single 0 1) ≠ 0) :
    fderiv ℝ (blend χ s) x ≠ 0 := by
  intro h
  have hv := congrArg (fun L : E5 →L[ℝ] ℝ => L (Pi.single 0 1)) h
  rw [blend_axis_derivative hχ s] at hv
  exact hne hv
end Poincare4D.B2S
