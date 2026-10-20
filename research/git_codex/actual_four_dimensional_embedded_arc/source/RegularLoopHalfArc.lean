import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff

namespace Poincare4D.RegularLoopHalfArc

/-- The first half of a period, with its parameter expanded to the unit interval. -/
def halfArc {M : Type*} (c : ℝ → M) (t : ℝ) : M := c (t / 2)

@[simp] theorem halfArc_zero {M : Type*} (c : ℝ → M) : halfArc c 0 = c 0 := by
  simp [halfArc]

@[simp] theorem halfArc_one {M : Type*} (c : ℝ → M) : halfArc c 1 = c (1 / 2) := rfl

private def halfDiffeomorph : ℝ ≃ₘ[ℝ] ℝ where
  toEquiv :=
    { toFun := fun t => t / 2
      invFun := fun t => 2 * t
      left_inv := fun t => by ring
      right_inv := fun t => by ring }
  contMDiff_toFun := (contDiff_id.div_const (2 : ℝ)).contMDiff
  contMDiff_invFun := (contDiff_const.mul contDiff_id).contMDiff

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  (I4 : ModelWithCorners ℝ (Fin 4 → ℝ) H) [ChartedSpace H M]

/-- Half-period reparameterization is smooth on the whole real line. -/
theorem contMDiff_halfArc {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I4 ∞ c) :
    ContMDiff 𝓘(ℝ, ℝ) I4 ∞ (halfArc c) :=
  hc.comp halfDiffeomorph.contMDiff

include I4 in
omit [TopologicalSpace M] in
/-- A period-one curve which is injective modulo integers is injective on this half-period. -/
theorem halfArc_injOn {c : ℝ → M}
    (hinjmodZ : ∀ t s, c t = c s → ∃ k : ℤ, s = t + (k : ℝ)) :
    InjOn (halfArc c) (Icc (0 : ℝ) 1) := by
  intro t ht s hs heq
  obtain ⟨k, hk⟩ := hinjmodZ (t / 2) (s / 2) heq
  have hlo : (-1 : ℤ) < k := by
    exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith [ht.1, ht.2, hs.1, hs.2])
  have hhi : k < (1 : ℤ) := by
    exact_mod_cast (show (k : ℝ) < (1 : ℝ) by linarith [ht.1, ht.2, hs.1, hs.2])
  have hk0 : k = 0 := by omega
  rw [hk0, Int.cast_zero, add_zero] at hk
  linarith

/-- Nonzero velocity on the loop gives nonzero velocity on the entire reparameterized line.
The proof uses the differential of a genuine real diffeomorphism and linearity;
no unbundled identification of manifold and Frechet derivatives is used. -/
theorem halfArc_immersion {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I4 ∞ c)
    (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I4 c t (1 : ℝ) ≠ 0) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I4 (halfArc c) t (1 : ℝ) ≠ 0 := by
  let A : ℝ ≃L[ℝ] ℝ := halfDiffeomorph.mfderivToContinuousLinearEquiv (by simp) t
  let v : ℝ := A (1 : ℝ)
  have hv : v ≠ 0 := by
    intro hz
    have hh : A (1 : ℝ) = A (0 : ℝ) := by
      rw [map_zero]
      exact hz
    exact (show (1 : ℝ) ≠ 0 from one_ne_zero) (A.injective hh)
  have hchain := mfderiv_comp_apply t
    (hc.mdifferentiable (by simp) (halfDiffeomorph t))
    (halfDiffeomorph.mdifferentiable (by simp) t) (1 : ℝ)
  let T : ℝ →L[ℝ] TangentSpace I4 (c (halfDiffeomorph t)) :=
    mfderiv 𝓘(ℝ, ℝ) I4 c (halfDiffeomorph t)
  have hnonzero : T v ≠ 0 := by
    have heq : v = v • (1 : ℝ) := by simp
    rw [heq, map_smul]
    exact smul_ne_zero hv (himm (halfDiffeomorph t))
  intro hz
  apply hnonzero
  exact hchain.symm.trans hz

/-- The helper supplies exactly the regular interval data used after endpoint correction. -/
theorem halfArc_regular {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I4 ∞ c)
    (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I4 c t (1 : ℝ) ≠ 0)
    (hinjmodZ : ∀ t s, c t = c s → ∃ k : ℤ, s = t + (k : ℝ)) :
    ContMDiff 𝓘(ℝ, ℝ) I4 ∞ (halfArc c) ∧
      halfArc c 0 = c 0 ∧ halfArc c 1 = c (1 / 2) ∧
      InjOn (halfArc c) (Icc (0 : ℝ) 1) ∧
      ∀ t, mfderiv 𝓘(ℝ, ℝ) I4 (halfArc c) t (1 : ℝ) ≠ 0 :=
  ⟨contMDiff_halfArc I4 hc, halfArc_zero c, halfArc_one c,
    halfArc_injOn I4 hinjmodZ, halfArc_immersion I4 hc himm⟩

end Poincare4D.RegularLoopHalfArc
