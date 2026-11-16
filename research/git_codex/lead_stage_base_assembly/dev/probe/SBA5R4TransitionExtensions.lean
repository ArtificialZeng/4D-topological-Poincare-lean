import SBA5R4OpenBound
noncomputable section
set_option autoImplicit false
open Set
open scoped Manifold ContDiff
namespace Poincare4D.SBA5.R4
open SmoothStageLead InteriorHalfSpace

theorem transition_smooth_of_extension {X : Type*} [TopologicalSpace X]
    (e f : OpenPartialHomeomorph X H4) (F : E4 → E4)
    (hs : ∀ x ∈ e.source, x ∈ f.source → ContDiffAt ℝ ∞ F (e x).val)
    (hv : ∀ x ∈ e.source, x ∈ f.source → F (e x).val = (f x).val) :
    ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ (e.symm ≫ₕ f) ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ f).source ∩ range (𝓡∂ 4)) := by
  let S := (𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ f).source ∩ range (𝓡∂ 4)
  have info (y : E4) (hy : y ∈ S) :
      ContDiffAt ℝ ∞ F y ∧ ((𝓡∂ 4) ∘ (e.symm ≫ₕ f) ∘ (𝓡∂ 4).symm) y = F y := by
    have hu := hy.1
    change (𝓡∂ 4).symm y ∈ e.target ∧ e.symm ((𝓡∂ 4).symm y) ∈ f.source at hu
    have he := e.map_target hu.1
    have hval : (e (e.symm ((𝓡∂ 4).symm y))).val = y := by
      rw [e.right_inv hu.1]
      exact (𝓡∂ 4).right_inv hy.2
    have hsm := hs _ he hu.2
    have heq := hv _ he hu.2
    rw [hval] at hsm heq
    exact ⟨hsm,heq.symm⟩
  have hf : ContDiffOn ℝ ∞ F S := fun y hy => (info y hy).1.contDiffWithinAt
  exact hf.congr fun y hy => (info y hy).2

theorem compat_of_transition_extensions {X : Type*} [TopologicalSpace X]
    (e f : OpenPartialHomeomorph X H4) (F G : E4 → E4)
    (hF : ∀ x ∈ e.source, x ∈ f.source → ContDiffAt ℝ ∞ F (e x).val)
    (hG : ∀ x ∈ f.source, x ∈ e.source → ContDiffAt ℝ ∞ G (f x).val)
    (hvF : ∀ x ∈ e.source, x ∈ f.source → F (e x).val = (f x).val)
    (hvG : ∀ x ∈ f.source, x ∈ e.source → G (f x).val = (e x).val) : Compat e f := by
  apply mem_groupoid_of_pregroupoid.mpr
  refine ⟨transition_smooth_of_extension e f F hF hvF,?_⟩
  have h := transition_smooth_of_extension f e G hG hvG
  change ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ (e.symm ≫ₕ f).symm ∘ (𝓡∂ 4).symm)
    ((𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ f).target ∩ range (𝓡∂ 4))
  rw [← OpenPartialHomeomorph.symm_source,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm]
  exact h
end Poincare4D.SBA5.R4
