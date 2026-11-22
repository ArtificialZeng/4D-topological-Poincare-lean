import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Set Filter
open scoped Topology
namespace Poincare4D.B7A

local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "H" => Set.ofPred (fun y : E => 0 ≤ y 0)

/-- A map from a four-dimensional half-space whose first and third coordinates
have opposite one-sided bounds at zero cannot have an injective derivative there. -/
theorem not_injective_of_halfSpace_bounds {x : E} (hx : x ∈ H)
    {f : E → E} {D : E →L[ℝ] E} (hf : HasFDerivWithinAt f D H x)
    (h₀ : f x 0 = 0) (h₂ : f x 2 = 0)
    (hb : ∀ᶠ y in 𝓝[H] x, 0 ≤ f y 0 ∧ f y 2 ≤ 0) :
    ¬ Function.Injective D := by
  have tangent_vanishes (v : E) (hv : v 0 = 0) : D v 0 = 0 ∧ D v 2 = 0 := by
    let l : ℝ → E := fun t => x + t • v
    have hl0 : l 0 = x := by simp [l]
    have hlD : HasDerivAt l v 0 := by
      simpa [l] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    have hlH (t : ℝ) : l t ∈ H := by
      change 0 ≤ x 0 at hx
      change 0 ≤ x 0 + t * v 0
      simpa [hv] using hx
    have hl : Tendsto l (𝓝 0) (𝓝[H] x) := by
      rw [tendsto_nhdsWithin_iff, ← hl0]
      exact ⟨hlD.continuousAt, Eventually.of_forall hlH⟩
    have hb' := hl.eventually hb
    have hmin : IsLocalMin (fun t => f (l t) 0) 0 := by
      exact hb'.mono fun t ht => by simpa only [hl0, h₀] using ht.1
    have hmax : IsLocalMax (fun t => f (l t) 2) 0 := by
      exact hb'.mono fun t ht => by simpa only [hl0, h₂] using ht.2
    have hfl : HasFDerivWithinAt f D H (l 0) := hl0.symm ▸ hf
    have hc := hfl.comp_hasDerivAt (0 : ℝ) hlD (Eventually.of_forall hlH)
    have hd₀ : HasDerivAt (fun t => f (l t) 0) (D v 0) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt 0 hc
    have hd₂ : HasDerivAt (fun t => f (l t) 2) (D v 2) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp_hasDerivAt 0 hc
    exact ⟨hmin.hasDerivAt_eq_zero hd₀, hmax.hasDerivAt_eq_zero hd₂⟩
  intro hinj
  have hsurj : Function.Surjective D :=
    LinearMap.surjective_of_injective (f := D.toLinearMap) hinj
  let e₀ : E := EuclideanSpace.single 0 1
  let e₂ : E := EuclideanSpace.single 2 1
  obtain ⟨u, hu⟩ := hsurj e₀
  obtain ⟨v, hv⟩ := hsurj e₂
  have hw : (v 0 • u - u 0 • v) 0 = 0 := by
    change v 0 * u 0 - u 0 * v 0 = 0
    ring
  have hzero := (tangent_vanishes (v 0 • u - u 0 • v) hw).2
  rw [map_sub, map_smul, map_smul, hu, hv] at hzero
  change v 0 * e₀ 2 - u 0 * e₂ 2 = 0 at hzero
  have hu0 : u 0 = 0 := by
    simpa [e₀, e₂, PiLp.single_apply, Pi.single_apply] using hzero
  have hcontra := (tangent_vanishes u hu0).1
  rw [hu] at hcontra
  simp [e₀] at hcontra

end Poincare4D.B7A
