import B2SBirthSlopeT
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff
namespace Poincare4D.B2S
abbrev BirthTrans := EuclideanSpace ℝ (Fin 4)
abbrev BirthSpace := ℝ × BirthTrans

def transverseQ (y : BirthTrans) : ℝ := -y 0^2-y 1^2+y 2^2+y 3^2

def transverseGradient (y : BirthTrans) : BirthTrans :=
  WithLp.toLp 2 (fun i => if i = 0 ∨ i = 1 then -2*y i else 2*y i)

def transverseD (y : BirthTrans) : BirthTrans →L[ℝ] ℝ :=
  InnerProductSpace.toDual ℝ BirthTrans (transverseGradient y)

theorem transverseGradient_norm (y : BirthTrans) : ‖transverseGradient y‖ = 2*‖y‖ := by
  have hs : ‖transverseGradient y‖^2 = 4*‖y‖^2 := by
    simp [EuclideanSpace.real_norm_sq_eq,transverseGradient,Fin.sum_univ_succ]
    ring
  nlinarith [norm_nonneg (transverseGradient y),norm_nonneg y]

theorem transverseD_norm (y : BirthTrans) : ‖transverseD y‖ = 2*‖y‖ := by
  simpa [transverseD] using transverseGradient_norm y

theorem transverseD_zero_iff (y : BirthTrans) : transverseD y = 0 ↔ y = 0 := by
  constructor
  · intro h
    have hn := transverseD_norm y
    rw [h,norm_zero] at hn
    exact norm_eq_zero.mp (by linarith)
  · rintro rfl
    have hg : transverseGradient (0 : BirthTrans) = 0 := by
      ext i
      simp [transverseGradient]
    simp [transverseD,hg]

theorem transverseD_apply (y z : BirthTrans) :
    transverseD y z = -2*y 0*z 0-2*y 1*z 1+2*y 2*z 2+2*y 3*z 3 := by
  simp [transverseD,InnerProductSpace.toDual_apply_apply,PiLp.inner_apply,
    transverseGradient,Fin.sum_univ_succ]
  ring

theorem hasFDerivAt_transverseQ (y : BirthTrans) : HasFDerivAt transverseQ (transverseD y) y := by
  have h0 : HasFDerivAt (fun z : BirthTrans => z 0) (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 0) y :=
    (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 0 : BirthTrans →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun z : BirthTrans => z 1) (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 1) y :=
    (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 1 : BirthTrans →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun z : BirthTrans => z 2) (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 2) y :=
    (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 2 : BirthTrans →L[ℝ] ℝ).hasFDerivAt
  have h3 : HasFDerivAt (fun z : BirthTrans => z 3) (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 3) y :=
    (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 3 : BirthTrans →L[ℝ] ℝ).hasFDerivAt
  convert ((((h0.pow 2).neg).sub (h1.pow 2)).add (h2.pow 2)).add (h3.pow 2) using 1
  all_goals first | rfl | (ext z; simp [transverseD_apply])

/-- Analytic cutoff data with all endpoint derivative conditions explicit.
This record does not assert its own existence. -/
structure ProductCutoffs (a R c : ℝ) where
  u : ℝ → ℝ
  du : ℝ → ℝ
  v : BirthTrans → ℝ
  dv : BirthTrans → BirthTrans →L[ℝ] ℝ
  u_smooth : ContDiff ℝ ∞ u
  v_smooth : ContDiff ℝ ∞ v
  u_deriv : ∀ t, HasDerivAt u (du t) t
  v_deriv : ∀ y, HasFDerivAt v (dv y) y
  u_range : ∀ t, u t ∈ Icc 0 1
  v_range : ∀ y, v y ∈ Icc 0 1
  du_bound : ∀ t, |du t| ≤ c/a
  dv_bound : ∀ y, ‖dv y‖ ≤ c/R
  u_core : ∀ t, |t| ≤ a → u t = 1 ∧ du t = 0
  u_outer : ∀ t, 2*a ≤ |t| → u t = 0 ∧ du t = 0
  v_core : ∀ y, ‖y‖ ≤ R → v y = 1 ∧ dv y = 0
  v_outer : ∀ y, 2*R ≤ ‖y‖ → v y = 0 ∧ dv y = 0

def productBirth {a R c : ℝ} (C : ProductCutoffs a R c) (s0 s1 : ℝ) (p : BirthSpace) : ℝ :=
  p.1^3+(s0-C.u p.1*C.v p.2*(s0+s1))*p.1+transverseQ p.2

def productDX {a R c : ℝ} (C : ProductCutoffs a R c) (s0 s1 : ℝ) (p : BirthSpace) : ℝ :=
  productSlopeX s0 s1 p.1 (C.u p.1) (C.du p.1) (C.v p.2)

def productDT {a R c : ℝ} (C : ProductCutoffs a R c) (s0 s1 : ℝ) (p : BirthSpace) : BirthTrans →L[ℝ] ℝ :=
  transverseD p.2-((s0+s1)*p.1*C.u p.1) • C.dv p.2

def productD {a R c : ℝ} (C : ProductCutoffs a R c) (s0 s1 : ℝ) (p : BirthSpace) : BirthSpace →L[ℝ] ℝ :=
  productDX C s0 s1 p • ContinuousLinearMap.fst ℝ ℝ BirthTrans +
    (productDT C s0 s1 p).comp (ContinuousLinearMap.snd ℝ ℝ BirthTrans)
end Poincare4D.B2S
