import OutsideJacobian

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOutsideStripImmersion
open Set GlobalSelfPlumbing BoundaryPeriodicOutside BoundaryPeriodicOutsideInverse

theorem hump_deriv (t : ℝ) : HasDerivAt hump (1-2*t) t := by
  convert (hasDerivAt_id t).mul ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)) using 1
  · rfl
  · dsimp; ring

theorem gammaX_derivT (t u : ℝ) : HasDerivAt (fun t => gammaX t u) (dxT t u) t := by
  convert ((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).const_mul 2)).mul
    (((hasDerivAt_const t (1:ℝ)).add ((hump_deriv t).const_mul 2)).sub
      (((hasDerivAt_const t portRadius).add ((hump_deriv t).const_mul (5*portRadius))).mul_const (Real.sin (u/2))))
    using 1
  · rfl
  · dsimp [dxT,portRadius,hump]; ring

theorem gammaY_derivT (t u : ℝ) : HasDerivAt (fun t => gammaY t u) (dyT t u) t := by
  convert (((hasDerivAt_const t portRadius).add ((hump_deriv t).const_mul (3*portRadius))).mul_const
    (Real.cos (u/2))).sub (((hump_deriv t).pow 2).const_mul (4*u)) using 1
  · rfl
  · dsimp [dyT,portRadius]; ring

theorem gammaX_derivU (t u : ℝ) : HasDerivAt (fun u => gammaX t u) (dxU t u) u := by
  convert ((hasDerivAt_const u (1+2*hump t)).sub
    (((hasDerivAt_id u).div_const 2).sin.const_mul (portRadius+5*portRadius*hump t))).const_mul (1-2*t)
    using 1
  · rfl
  · dsimp [dxU,portRadius]; ring

theorem gammaY_derivU (t u : ℝ) : HasDerivAt (fun u => gammaY t u) (dyU t u) u := by
  convert ((((hasDerivAt_id u).div_const 2).cos.const_mul (portRadius+3*portRadius*hump t))).sub
    (((hasDerivAt_id u).const_mul 4).mul_const ((hump t)^2)) using 1
  · rfl
  · dsimp [dyU,portRadius]; ring

def stripDerivative (t u : ℝ) : PlanarSource →L[ℝ] Plane :=
  fderiv ℝ planarMap (t,u)

theorem stripDerivative_first (t u : ℝ) :
    (stripDerivative t u (1,0)).re = dxT t u ∧
    (stripDerivative t u (1,0)).im = dyT t u := by
  have h := (contDiff_gamma.differentiable (by simp) (t,u)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t u))
  have hx := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have hy := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  simp only [Function.comp_def, id_eq, Complex.reCLM_apply, Complex.imCLM_apply, gamma_re, gamma_im] at hx hy
  exact ⟨hx.unique (gammaX_derivT t u),hy.unique (gammaY_derivT t u)⟩

theorem stripDerivative_second (t u : ℝ) :
    (stripDerivative t u (0,1)).re = dxU t u ∧
    (stripDerivative t u (0,1)).im = dyU t u := by
  have h := (contDiff_gamma.differentiable (by simp) (t,u)).hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_const u t).prodMk (hasDerivAt_id u))
  have hx := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u h
  have hy := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u h
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply, gamma_re, gamma_im] at hx hy
  exact ⟨hx.unique (gammaX_derivU t u),hy.unique (gammaY_derivU t u)⟩

theorem stripDerivative_injective {t u : ℝ} (ht : t ∈ Icc 0 1)
    (hu : |u| ≤ BoundaryPeriodicLocal.gap/2) : Function.Injective (stripDerivative t u) := by
  have hdet : jacobian t u ≠ 0 := (jacobian_pos ht hu).ne'
  have hker (p : PlanarSource) (hp : stripDerivative t u p = 0) : p = 0 := by
    have he : p = p.1 • (1,0) + p.2 • (0,1) := by ext <;> simp
    rw [he,map_add,map_smul,map_smul] at hp
    have hx := congrArg Complex.re hp
    have hy := congrArg Complex.im hp
    simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
      Complex.zero_re,Complex.zero_im,smul_eq_mul] at hx hy
    rw [(stripDerivative_first t u).1,(stripDerivative_second t u).1] at hx
    rw [(stripDerivative_first t u).2,(stripDerivative_second t u).2] at hy
    have h1 : jacobian t u * p.1 = 0 := by
      dsimp [jacobian]
      linear_combination dyU t u * hx - dxU t u * hy
    have h2 : jacobian t u * p.2 = 0 := by
      dsimp [jacobian]
      linear_combination dxT t u * hy - dyT t u * hx
    exact Prod.ext ((mul_eq_zero.mp h1).resolve_left hdet) ((mul_eq_zero.mp h2).resolve_left hdet)
  intro p q hpq
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub,hpq,sub_self]

end Poincare4D.ActualOutsideStripImmersion
