import TriadContractR3Target
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology
namespace Poincare4D.TriadContractR3.OnePair.CornerObstruction

abbrev E := Fin 5 → ℝ
abbrev F := Fin 4 → ℝ

def normal : E →L[ℝ] ℝ := ContinuousLinearMap.proj 0

theorem ray_derivative {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} {f' : V →L[ℝ] ℝ} (hf : HasFDerivAt f f' 0) (v : V) :
    HasDerivAt (fun t : ℝ => f (t • v)) (f' v) 0 := by
  have hd : HasFDerivAt f f' ((fun t : ℝ => t • v) 0) := by simpa using hf
  convert hd.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).smul_const v) using 1 <;>
    first | rfl | simp only [one_smul]

/-- Equality on an incoming ray suffices to determine its derivative. -/
theorem right_ray_unique {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (hfg : f =ᶠ[𝓝[Ici (0 : ℝ)] 0] g) (hzero : f 0 = g 0) : a = b := by
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0)
    hf.hasDerivWithinAt (hg.hasDerivWithinAt.congr_of_eventuallyEq hfg hzero)

/-- A smooth old-face patch touching the final boundary has zero normal differential. -/
theorem old_patch_normal_zero {H : F → E} {D : F →L[ℝ] E}
    (hd : HasFDerivAt H D 0) (hz : normal (H 0) = 0)
    (hn : ∀ᶠ w in 𝓝 (0 : F), 0 ≤ normal (H w)) : normal.comp D = 0 := by
  have hm : IsLocalMin (normal ∘ H) (0 : F) := by
    filter_upwards [hn] with w hw
    simpa only [Function.comp_apply, hz] using hw
  exact hm.hasFDerivAt_eq_zero (normal.hasFDerivAt.comp 0 hd)

/-- Local model at a 3-foot/free corner lying inside the earlier 2-free face.
The four positive foot rays continue through a smooth old-face patch H.
The remaining positive ray is in the final free face. These requirements
force loss of rank for the last handle's derivative. -/
theorem no_immersed_last_handle_corner
    (G : E → E) (D : E →L[ℝ] E) (H : F → E) (DH : F →L[ℝ] E)
    (hG : HasFDerivAt G D 0) (hH : HasFDerivAt H DH 0)
    (hseam0 : G 0 = H 0) (hboundary : normal (G 0) = 0)
    (hold : ∀ᶠ w in 𝓝 (0 : F), 0 ≤ normal (H w))
    (hfree : (fun t : ℝ => normal (G (t • Pi.single 0 1)))
      =ᶠ[𝓝[Ici (0 : ℝ)] 0] (fun _ => 0))
    (hfoot : ∀ i : Fin 4,
      (fun t : ℝ => G (t • Pi.single i.succ 1))
        =ᶠ[𝓝[Ici (0 : ℝ)] 0] (fun t => H (t • Pi.single i 1))) :
    ¬ Injective D := by
  have hHnormal : normal.comp DH = 0 :=
    old_patch_normal_zero hH (hseam0 ▸ hboundary) hold
  have hnormalG : HasFDerivAt (normal ∘ G) (normal.comp D) 0 :=
    normal.hasFDerivAt.comp 0 hG
  have hnormalH : HasFDerivAt (normal ∘ H) (normal.comp DH) 0 :=
    normal.hasFDerivAt.comp 0 hH
  have hfirst : (normal.comp D) (Pi.single 0 1) = 0 := by
    apply right_ray_unique (ray_derivative hnormalG (Pi.single 0 1))
      (hasDerivAt_const 0 (0 : ℝ)) hfree
    simpa using hboundary
  have hrest (i : Fin 4) : (normal.comp D) (Pi.single i.succ 1) = 0 := by
    have he := right_ray_unique
      (ray_derivative hnormalG (Pi.single i.succ 1))
      (ray_derivative hnormalH (Pi.single i 1))
      (hfoot i |>.mono (fun _ ht => congrArg normal ht))
      (by simpa using congrArg normal hseam0)
    simpa [hHnormal] using he
  have hzero : (normal.comp D).toLinearMap = 0 := by
    apply (Pi.basisFun ℝ (Fin 5)).ext
    intro i
    simp only [Pi.basisFun_apply, ContinuousLinearMap.coe_coe, LinearMap.zero_apply]
    exact Fin.cases hfirst hrest i
  intro hinj
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective (f := D.toLinearMap) hinj
    (Pi.single 0 1)
  have hn : normal (D v) = 0 := congrArg (fun l : E →ₗ[ℝ] ℝ => l v) hzero
  change D v = Pi.single 0 1 at hv
  rw [hv] at hn
  norm_num [normal] at hn

end Poincare4D.TriadContractR3.OnePair.CornerObstruction
