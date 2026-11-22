import B2SRadialAmbientVelocity
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.FiniteOrder.CompactSupportFlow

noncomputable section
set_option autoImplicit false

open Set Metric Manifold Bundle
open scoped ContDiff Manifold

namespace Poincare4D.B2S

open DifferentialGeometry.Analysis.ODE

attribute [local instance] finrank_real_complex_fact'

local notation "Iₜ" => 𝓘(ℝ,ℝ)
local notation "I₄" => 𝓘(ℝ,E4)
local notation "Iᴺ" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E4))

/-- The flow of the ambient velocity extends the original radial movie, with
the same physical chart, radius, and circle parameters. -/
theorem b2s5Extend_holds : B2S5Extend := by
  intro L _ _ _ _ _ D R
  obtain ⟨r, e, V, K, hr, _, he, hei, _, hclosed, hstart, hend, hV, hK, hsafe, hzero, hread⟩ :=
    exists_small_physical_radial_ambient_velocity D R
  let X : ℝ → (x : L) → TangentSpace I₄ x := fun t x => V (t, x)
  let Ksp : Set L := Prod.snd '' K
  have hKsp : IsCompact Ksp := hK.image continuous_snd
  have hKsafe : Ksp ⊆ D.V \ D.A := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hsafe hq).2
  have hXzero (t : ℝ) (x : L) (hx : x ∉ Ksp) : X t x = 0 :=
    hzero (t, x) (fun hq => hx (mem_image_of_mem Prod.snd hq))
  have hX : ContMDiff Iᴺ (I₄).tangent ∞
      (fun q : ℝ × L => (⟨q.2, X q.1 q.2⟩ : TangentBundle I₄ L)) := hV
  have hSusp := contMDiff_one_autonomizedFlowVF_section (by simp : (1 : ℕ∞ω) ≤ ∞) X hX
  have hΦ := contMDiff_finiteOrderFlow (n := (⊤ : ℕ∞)) (by simp) X hX hKsp hXzero
  have hforward : ContMDiff Iᴺ I₄ ∞ (fun q : ℝ × L => finiteOrderFlow X 0 q.1 q.2) :=
    hΦ.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
  have hinverse : ContMDiff Iᴺ I₄ ∞ (fun q : ℝ × L => finiteOrderFlow X q.1 0 q.2) :=
    hΦ.comp ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd)
  let H (t : ℝ) : L ≃ₘ⟮I₄,I₄⟯ L :=
    { toFun := finiteOrderFlow X 0 t
      invFun := finiteOrderFlow X t 0
      left_inv := fun x =>
        (finiteOrderFlow_trans X hSusp hKsp hXzero 0 t 0 x).trans
          (finiteOrderFlow_self X hSusp hKsp hXzero 0 x)
      right_inv := fun x =>
        (finiteOrderFlow_trans X hSusp hKsp hXzero t 0 t x).trans
          (finiteOrderFlow_self X hSusp hKsp hXzero t x)
      contMDiff_toFun := hforward.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hinverse.comp (contMDiff_const.prodMk contMDiff_id) }
  have hMovie (z : Circle) (t : ℝ) :
      radialMovie R r (t, z) = finiteOrderFlow X 0 t (radialMovie R r (0, z)) := by
    let γ : ℝ → L := fun s => radialMovie R r (s, z)
    have hγ : ContMDiff Iₜ I₄ ∞ γ :=
      (radialMovie_smooth R r).comp (contMDiff_id.prodMk contMDiff_const)
    have hODE (s : ℝ) : HasMFDerivAt Iₜ I₄ γ s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (γ s))) := by
      have hderiv := ((hγ s).mdifferentiableAt (by simp)).hasMFDerivAt
      have hlinear : mfderiv Iₜ I₄ γ s =
          (1 : ℝ →L[ℝ] ℝ).smulRight (X s (γ s)) := by
        apply ContinuousLinearMap.ext_ring
        change mfderiv Iₜ I₄ γ s 1 = (1 : ℝ) • X s (γ s)
        rw [one_smul]
        exact ((hread s z).trans (radialMovieVelocity_eq_time_derivative R r (s, z))).symm
      rw [← hlinear]
      exact hderiv
    exact eq_finiteOrderFlow_of_hasMFDerivAt X hSusp hODE 0 t
  have hcircle (z : Circle) : (r • z.val, (0 : ℂ)) ∈ e.source := by
    have hz : r • z.val ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le,
        mem_sphere_zero_iff_norm.mp z.property, mul_one]
    exact (hclosed _ hz).1
  refine ⟨{
    H := H
    forward := hforward
    inverse := hinverse
    initial := finiteOrderFlow_self X hSusp hKsp hXzero 0
    K := Ksp
    compact := hKsp
    support_in := hKsafe
    fixed := fun t x hx =>
      finiteOrderFlow_eq_self_of_forall_eq_zero X hSusp (fun s => hXzero s x hx) 0 t
    chart := e
    chart_smooth := he
    inverse_smooth := hei
    radius := r
    positive := hr
    circle_in := hcircle
    terminal := ?_ }⟩
  intro z
  change finiteOrderFlow X 0 1 (e (r • z.val, 0)) = D.F z.val
  rw [← hstart 0 le_rfl z, ← hMovie z 1, hend 1 le_rfl z]

end Poincare4D.B2S
