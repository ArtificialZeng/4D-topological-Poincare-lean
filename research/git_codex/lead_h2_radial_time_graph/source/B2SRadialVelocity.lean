import B2SRadialTimeGraph
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section
set_option autoImplicit false

open Set Function Manifold Bundle
open scoped ContDiff Manifold

namespace Poincare4D.B2S

attribute [local instance] finrank_real_complex_fact'

local notation "Iₜ" => 𝓘(ℝ,ℝ)
local notation "I𝕊" => (𝓡 1)
local notation "I₄" => 𝓘(ℝ,E4)

variable {L : Type} [TopologicalSpace L] [ChartedSpace E4 L]
variable {D : DiskInput L}

/-- The derivative of the movie in the actual time direction. -/
def radialMovieVelocity (R : RadialDisk D) (r : ℝ) (p : ℝ × Circle) :
    TangentSpace I₄ (radialMovie R r p) :=
  mfderiv ((Iₜ).prod I𝕊) I₄ (radialMovie R r) p (1, 0)

theorem radialMovieVelocity_eq_time_derivative (R : RadialDisk D) (r : ℝ) (p : ℝ × Circle) :
    radialMovieVelocity R r p =
      mfderiv Iₜ I₄ (fun t : ℝ => radialMovie R r (t, p.2)) p.1 1 := by
  have hk := ((radialMovie_smooth R r) p).mdifferentiableAt (by simp)
  have he := mfderiv_prod_eq_add_apply
    (v := ((1, 0) : TangentSpace ((Iₜ).prod I𝕊) p)) hk
  change radialMovieVelocity R r p =
    mfderiv Iₜ I₄ (fun t : ℝ => radialMovie R r (t, p.2)) p.1 1 +
    mfderiv I𝕊 I₄ (fun z : Circle => radialMovie R r (p.1, z)) p.2
      (0 : TangentSpace I𝕊 p.2) at he
  rwa [map_zero, add_zero] at he

private theorem constant_time_fibre_smooth (v : ℝ) :
    ContMDiff ((Iₜ).prod I𝕊) (Iₜ).tangent ∞
      (fun p : ℝ × Circle => (⟨p.1, v⟩ : TangentBundle Iₜ ℝ)) := by
  intro p
  refine Bundle.contMDiffAt_totalSpace.mpr ⟨contMDiffAt_fst, ?_⟩
  simpa only [trivializationAt_model_space_apply] using
    (contMDiffAt_const : ContMDiffAt ((Iₜ).prod I𝕊) Iₜ ∞ (fun _ : ℝ × Circle => v) p)

private theorem time_direction_smooth :
    ContMDiff ((Iₜ).prod I𝕊) ((Iₜ).prod I𝕊).tangent ∞
      (fun p : ℝ × Circle => (⟨p, (1, 0)⟩ : TangentBundle ((Iₜ).prod I𝕊) _)) := by
  have ht := constant_time_fibre_smooth 1
  have hz : ContMDiff I𝕊 (I𝕊).tangent ∞
      (fun z : Circle => (⟨z, 0⟩ : TangentBundle I𝕊 Circle)) :=
    Bundle.contMDiff_zeroSection (IB := I𝕊) ℝ (TangentSpace I𝕊)
  exact (contMDiff_equivTangentBundleProd_symm (I := Iₜ) (I' := I𝕊)).comp
    (ht.prodMk (hz.comp contMDiff_snd))

/-- The vertical tangent section along the actual time graph. The time
component is zero, and the spatial component is the movie's time derivative. -/
def radialGraphVelocity (R : RadialDisk D) (r : ℝ) (p : ℝ × Circle) :
    TangentBundle ((Iₜ).prod I₄) (ℝ × L) :=
  ⟨radialMovieGraph R r p, (0, radialMovieVelocity R r p)⟩

theorem radialGraphVelocity_smooth [IsManifold I₄ ∞ L] (R : RadialDisk D) (r : ℝ) :
    ContMDiff ((Iₜ).prod I𝕊) ((Iₜ).prod I₄).tangent ∞ (radialGraphVelocity R r) := by
  have ht := constant_time_fibre_smooth 0
  have hv : ContMDiff ((Iₜ).prod I𝕊) (I₄).tangent ∞
      (fun p : ℝ × Circle => (⟨radialMovie R r p, radialMovieVelocity R r p⟩ :
        TangentBundle I₄ L)) :=
    ((radialMovie_smooth R r).contMDiff_tangentMap (m := ∞) (by simp)).comp time_direction_smooth
  exact (contMDiff_equivTangentBundleProd_symm (I := Iₜ) (I' := I₄)).comp (ht.prodMk hv)

private theorem radialMovieRadius_deriv_zero (r t : ℝ) (ht : t ≤ 0 ∨ 1 ≤ t) :
    deriv (radialMovieRadius r) t = 0 := by
  rcases ht with ht | ht
  · have he (y : ℝ) (hy : y ∈ Iic (0 : ℝ)) : radialMovieRadius r y = r := by
      simp [radialMovieRadius, Real.smoothTransition.zero_of_nonpos hy]
    have h : HasDerivWithinAt (radialMovieRadius r) 0 (Iic 0) t :=
      (hasDerivWithinAt_const (x := t) (s := Iic 0) (c := r)).congr he (he t ht)
    exact h.deriv_eq_zero (uniqueDiffOn_Iic 0 t ht)
  · have he (y : ℝ) (hy : y ∈ Ici (1 : ℝ)) : radialMovieRadius r y = 1 := by
      rw [radialMovieRadius, Real.smoothTransition.one_of_one_le hy, mul_one]
      ring
    have h : HasDerivWithinAt (radialMovieRadius r) 0 (Ici 1) t :=
      (hasDerivWithinAt_const (x := t) (s := Ici 1) (c := (1 : ℝ))).congr he (he t ht)
    exact h.deriv_eq_zero (uniqueDiffOn_Ici 1 t ht)

theorem radialMovieVelocity_zero_of_plateau (R : RadialDisk D) (r : ℝ) (p : ℝ × Circle)
    (ht : p.1 ≤ 0 ∨ 1 ≤ p.1) : radialMovieVelocity R r p = 0 := by
  let q : ℝ → ℂ := fun t => radialMovieRadius r t • p.2.val
  have hρ := ((radialMovieRadius_contDiff r).differentiable (by simp) p.1).hasDerivAt
  have hq : HasDerivAt q (0 : ℂ) p.1 := by
    rw [radialMovieRadius_deriv_zero r p.1 ht] at hρ
    simpa only [zero_smul] using hρ.smul_const p.2.val
  rw [radialMovieVelocity_eq_time_derivative]
  change (mfderiv Iₜ I₄ (R.G ∘ q) p.1) 1 = 0
  rw [mfderiv_comp p.1 ((R.smooth _).mdifferentiableAt (by simp))
    hq.differentiableAt.mdifferentiableAt, ContinuousLinearMap.comp_apply,
    mfderiv_eq_fderiv, hq.hasFDerivAt.fderiv]
  simp

theorem radialGraphVelocity_zero_of_plateau (R : RadialDisk D) (r : ℝ) (p : ℝ × Circle)
    (ht : p.1 ≤ 0 ∨ 1 ≤ p.1) :
    radialGraphVelocity R r p =
      (⟨radialMovieGraph R r p, 0⟩ : TangentBundle ((Iₜ).prod I₄) (ℝ × L)) := by
  unfold radialGraphVelocity
  rw [radialMovieVelocity_zero_of_plateau R r p ht]
  rfl

end Poincare4D.B2S
