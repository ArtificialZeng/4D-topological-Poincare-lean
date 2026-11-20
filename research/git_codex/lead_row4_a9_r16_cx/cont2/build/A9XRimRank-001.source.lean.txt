import A9XRepairContract

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2

private theorem circle_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => (Circle.exp y : ℂ)) ((Circle.exp x : ℂ) * Complex.I) x := by
  simpa only [Circle.coe_exp, id, Function.comp_def, one_mul] using
    (((Complex.hasDerivAt_exp ((x : ℂ) * Complex.I)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).mul_const Complex.I)).comp_ofReal)

private theorem circle_ne_zero (u : S1) : (u : ℂ) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp u.property]; exact one_ne_zero)

/-- The full normalized rim germ has rank two at every angular and meridian
parameter. The radial and phase derivatives cannot vanish together. -/
theorem inwardRoundingRead_rank (β : S1) {δ : ℝ} (hδ : 0 < δ) (b : Bool) (p : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (inwardRoundingRead β δ b) p) := by
  let V : ℝ → ℝ := inwardPositive δ
  let r (s : ℝ) := (1 + V s)⁻¹
  let v' := deriv V p.2
  let r' := -v' / (1 + V p.2)^2
  let k : ℝ := if b then 1 else -1
  let α (s : ℝ) := roundingAngle b s (V s)
  let α' : ℝ := k * ((1 - v') / 2)
  let ξ : ℂ := (Circle.exp p.1 : ℂ) * Complex.I
  let ζ : ℂ := (β : ℂ) * ((2 * Real.pi * α') •
    ((Circle.exp (2 * Real.pi * α p.2) : ℂ) * Complex.I))
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hv : ∀ s, 0 < 1 + V s := fun s => by
    linarith [(inwardPositive_bounds (s := s) hδ).1]
  have hrpos (s : ℝ) : 0 < r s := inv_pos.mpr (hv s)
  have hV : HasDerivAt V v' p.2 := ((inwardPositive_smooth δ).differentiable (by simp) p.2).hasDerivAt
  have hR : HasDerivAt r r' p.2 := (hV.const_add 1).inv (hv p.2).ne'
  have hα : HasDerivAt α α' p.2 := by
    exact (((hasDerivAt_id p.2).sub hV).div_const 2).const_mul k
  have hβ : HasDerivAt (fun s : ℝ => (compressionPhase β (α s) : ℂ)) ζ p.2 := by
    exact ((circle_hasDerivAt (2 * Real.pi * α p.2)).scomp p.2
      (hα.const_mul (2 * Real.pi))).const_mul (β : ℂ)
  have hfirst : HasFDerivAt (fun q : ℝ × ℝ => (Circle.exp q.1 : ℂ)) (A.smulRight ξ) p := by
    exact (circle_hasDerivAt p.1).hasFDerivAt.comp p A.hasFDerivAt
  have hsecond : HasFDerivAt (fun q : ℝ × ℝ => (compressionPhase β (α q.2) : ℂ))
      (B.smulRight ζ) p := by
    exact hβ.hasFDerivAt.comp p B.hasFDerivAt
  have hrad : HasFDerivAt (fun q : ℝ × ℝ => r q.2) (r' • B) p :=
    hR.comp_hasFDerivAt p B.hasFDerivAt
  have hD : fderiv ℝ (inwardRoundingRead β δ b) p =
      (r p.2 • A.smulRight ξ + (r' • B).smulRight (Circle.exp p.1 : ℂ)).prod (B.smulRight ζ) :=
    ((hrad.smul hfirst).prodMk hsecond).fderiv
  have hnorm (q : ℝ × ℝ) : ‖(inwardRoundingRead β δ b q).1‖ = r q.2 := by
    change ‖r q.2 • (Circle.exp q.1 : ℂ)‖ = _
    rw [norm_smul,Real.norm_of_nonneg (hrpos q.2).le,Circle.norm_coe,mul_one]
  apply (injective_iff_map_eq_zero _).mpr
  intro q hq
  have hq₂ : q.2 • ζ = 0 := by
    rw [hD] at hq
    exact congrArg Prod.snd hq
  have hqrad : r' * q.2 = 0 := by
    let g := inwardRoundingRead β δ b
    let N : FourSpace → ℝ := fun w => ‖w.1‖
    have hN : DifferentiableAt ℝ N (g p) := by
      refine (ContDiffAt.norm ℂ (contDiffAt_fst (n := ∞)) ?_).differentiableAt (by simp)
      exact norm_pos_iff.mp (by rw [hnorm]; exact hrpos _)
    have he : N ∘ g = fun w => r w.2 := funext hnorm
    have hd : fderiv ℝ (N ∘ g) p = r' • B := by
      rw [he]
      exact hrad.fderiv
    have hk : fderiv ℝ (N ∘ g) p q = 0 := by
      rw [fderiv_comp p hN ((inwardRoundingRead_smooth β hδ b).differentiable (by simp) p)]
      change fderiv ℝ N (g p) (fderiv ℝ g p q) = 0
      rw [show fderiv ℝ g p q = 0 from hq,map_zero]
    rw [hd] at hk
    exact hk
  have hq0 : q.2 = 0 := by
    by_contra hne
    have hr0 : r' = 0 := (mul_eq_zero.mp hqrad).resolve_right hne
    have hv0 : v' = 0 := by
      have hs : -v' = 0 := (div_eq_zero_iff.mp hr0).resolve_right (pow_ne_zero _ (hv _).ne')
      exact neg_eq_zero.mp hs
    have ha0 : α' ≠ 0 := by
      change k * ((1 - v') / 2) ≠ 0
      rw [hv0,sub_zero]
      exact mul_ne_zero (by cases b <;> norm_num [k]) (by norm_num)
    have hζ : ζ ≠ 0 := mul_ne_zero (circle_ne_zero β) (smul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_pos.ne') ha0)
      (mul_ne_zero (circle_ne_zero _) Complex.I_ne_zero))
    exact hζ ((smul_eq_zero.mp hq₂).resolve_left hne)
  have hq₁ : r p.2 • (q.1 • ξ) + (r' * q.2) • (Circle.exp p.1 : ℂ) = 0 := by
    rw [hD] at hq
    exact congrArg Prod.fst hq
  rw [hq0,mul_zero,zero_smul,add_zero] at hq₁
  have hξ : ξ ≠ 0 := mul_ne_zero (circle_ne_zero _) Complex.I_ne_zero
  exact Prod.ext ((smul_eq_zero.mp ((smul_eq_zero.mp hq₁).resolve_left (hrpos _).ne')).resolve_right hξ) hq0

end Poincare4D.A9X
