import I3CRegularCircleParameter
import DifferentialGeometry.Topology.Manifold.ImmersionDifferential

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I3C
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold

/-- A periodic read of a regular level component. The radial kernel
guarantees that its squared radius has nonzero derivative at every
unit-circle crossing. -/
theorem regular_level_periodic_read {f : Disk 2 → ℝ} {c : ℝ}
    (hf : ContDiff ℝ ∞ f) (hReg : ∀ x, f x = c → fderiv ℝ f x ≠ 0)
    (hRadial : ∀ x, ‖x‖ = 1 → f x = c → fderiv ℝ f x x = 0)
    (hCpt : IsCompact {x | f x = c}) {p : Disk 2} (hp : f p = c) :
    ∃ γ : ℝ → Disk 2, ContDiff ℝ ∞ γ ∧ Periodic γ 1 ∧
      (∀ a, InjOn γ (Ico a (a+1))) ∧
      range γ = connectedComponentIn {x | f x = c} p ∧
      ∀ t, ‖γ t‖ = 1 → deriv (fun s => ‖γ s‖^2) t ≠ 0 := by
  obtain ⟨g,hg,hRange⟩ := regular_level_component_circle hf hReg hCpt hp
  let co : ℝ → AddCircle (1:ℝ) := fun t => t
  let γ := g ∘ co
  have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ co := AddCircle.contMDiff_coe
  have hSmooth : ContDiff ℝ ∞ γ := contMDiff_iff_contDiff.mp (hg.contMDiff.comp hc)
  have hC : range γ = connectedComponentIn {x | f x = c} p := by
    rw [show γ = g ∘ co from rfl,range_comp,QuotientAddGroup.mk_surjective.range_eq,image_univ,hRange]
  have hPer : Periodic γ 1 := by
    intro t
    exact congrArg g (AddCircle.coe_add_period (1:ℝ) t)
  have hInj (a : ℝ) : InjOn γ (Ico a (a+1)) := by
    intro x hx y hy h
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hx hy).mp (hg.isEmbedding.injective h)
  refine ⟨γ,hSmooth,hPer,hInj,hC,?_⟩
  intro t ht
  let D := fderiv ℝ f (γ t)
  let v := deriv γ t
  have hVal (s : ℝ) : f (γ s) = c := by
    have hs : γ s ∈ connectedComponentIn {x | f x = c} p := hC ▸ mem_range_self s
    exact connectedComponentIn_subset {x : Disk 2 | f x = c} p hs
  have hD := radial_kernel_pair_injective ht (hReg _ (hVal t)) (hRadial _ ht (hVal t))
  have hNv : v ≠ 0 := by
    have hM₁ := hg.isImmersion.mfderiv_injective (by simp) (co t)
    have hM₂ := (AddCircle.bijective_mfderiv_coe t).1
    have hChain := mfderiv_comp t (hg.contMDiff.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))
    have hF : Injective (fderiv ℝ γ t) := by
      rw [show fderiv ℝ γ t = mfderiv 𝓘(ℝ) 𝓘(ℝ,Disk 2) γ t from mfderiv_eq_fderiv.symm,hChain]
      exact hM₁.comp hM₂
    intro e
    have he : fderiv ℝ γ t 1 = fderiv ℝ γ t 0 := by
      change v = fderiv ℝ γ t 0
      simp [e]
    exact one_ne_zero (hF he)
  have hγd := (hSmooth.differentiable (by simp) t).hasDerivAt
  have hEq (s : ℝ) : (f ∘ γ) s = c := hVal s
  have hF := ((hf.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t hγd).deriv
  have hDv : D v = 0 := by
    rw [show f ∘ γ = fun _ => c from funext hEq,deriv_const] at hF
    exact hF.symm
  have hR := ((hasStrictFDerivAt_norm_sq (γ t)).hasFDerivAt.comp_hasDerivAt t hγd).deriv
  intro hZero
  apply hNv
  apply hD
  have hR0 : fderiv ℝ (fun z : Disk 2 => ‖z‖^2) (γ t) v = 0 := by
    rw [fderiv_norm_sq_apply]
    exact hR.symm.trans hZero
  rw [map_zero]
  change (D v,fderiv ℝ (fun z : Disk 2 => ‖z‖^2) (γ t) v) = ((0:ℝ),(0:ℝ))
  exact Prod.ext hDv hR0

end Poincare4D.H1.Handle.I3C
