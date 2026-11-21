import A9XCommonTorus5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set Topology
open scoped ContDiff
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2

/-- Two torus radii can test transversality. They annihilate the tangent
plane of the torus, and their restriction to the core must be an isomorphism. -/
theorem coprod_det_of_radial_read (F G : Plane → FourSpace)
    (H : FourSpace → ℝ × ℝ) (p q : Plane) (h₀ : F p = G q)
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G q)
    (hH : DifferentiableAt ℝ H (F p))
    (hT : Function.Injective (fderiv ℝ F p))
    (hF₀ : fderiv ℝ (H ∘ F) p = 0)
    (hG₀ : Function.Injective (fderiv ℝ (H ∘ G) q)) :
    LinearMap.det ((fderiv ℝ F p).coprod (fderiv ℝ G q)).toLinearMap ≠ 0 := by
  have hH' : DifferentiableAt ℝ H (G q) := h₀ ▸ hH
  have hf : (fderiv ℝ H (F p)).comp (fderiv ℝ F p) = 0 :=
    (fderiv_comp p hH hF).symm.trans hF₀
  have hg : Function.Injective ((fderiv ℝ H (F p)).comp (fderiv ℝ G q)) := by
    rw [h₀,← fderiv_comp q hH' hG]
    exact hG₀
  let L := (fderiv ℝ F p).coprod (fderiv ℝ G q)
  have hL : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ hxy
    change fderiv ℝ F p x + fderiv ℝ G q y = 0 at hxy
    have he := congrArg (fderiv ℝ H (F p)) hxy
    have hfx : fderiv ℝ H (F p) (fderiv ℝ F p x) = 0 := by
      simpa using congrArg (fun D : Plane →L[ℝ] (ℝ × ℝ) => D x) hf
    have hgy : fderiv ℝ H (F p) (fderiv ℝ G q y) = 0 := by
      simpa only [map_add,map_zero,hfx,zero_add] using he
    have hy := (injective_iff_map_eq_zero _).mp hg y hgy
    have hx := (injective_iff_map_eq_zero _).mp hT x
      (by simpa only [hy,map_zero,add_zero] using hxy)
    exact Prod.ext hx hy
  exact fun h => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hL)

def coreContactRadii (u : ℝ × ℝ) : ℝ × ℝ :=
  (u.1*GlobalSelfPlumbing.normalRadius,
    u.1*GlobalSelfPlumbing.normalRadius+(2-u.1)*u.2)

theorem coreContactRadii_regular (q : ℝ × ℝ) (hq : q.1 < 1) :
    HasFDerivAt coreContactRadii (fderiv ℝ coreContactRadii q) q ∧
      Function.Bijective (fderiv ℝ coreContactRadii q) := by
  let A : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have ha : HasFDerivAt Prod.fst A q := A.hasFDerivAt
  have hb : HasFDerivAt Prod.snd B q := B.hasFDerivAt
  have h₁ := ha.mul_const GlobalSelfPlumbing.normalRadius
  have h₂ := h₁.add ((ha.const_sub 2).mul hb)
  have hd : HasFDerivAt coreContactRadii _ q := h₁.prodMk h₂
  refine ⟨hd.fderiv ▸ hd,?_⟩
  rw [hd.fderiv]
  have hI : Function.Injective ((GlobalSelfPlumbing.normalRadius • A).prod
      (GlobalSelfPlumbing.normalRadius • A + ((2-q.1) • B + q.2 • (-A)))) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ h
    have hₓ : GlobalSelfPlumbing.normalRadius*x = 0 := congrArg Prod.fst h
    have hx := (mul_eq_zero.mp hₓ).resolve_left (by norm_num [GlobalSelfPlumbing.normalRadius])
    have hᵧ : GlobalSelfPlumbing.normalRadius*x + ((2-q.1)*y + q.2*(-x)) = 0 := congrArg Prod.snd h
    have hy : y = 0 := by
      rw [hx] at hᵧ
      simp only [mul_zero,neg_zero,add_zero,zero_add] at hᵧ
      exact (mul_eq_zero.mp hᵧ).resolve_left (by linarith)
    exact Prod.ext hx hy
  exact ⟨hI,LinearMap.injective_iff_surjective.mp hI⟩

end Poincare4D.A9X
