import H1I3OriginalMarkedNormalField
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
open Set Filter Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I3MarkedAmbient

/-- Recover the local real parameter by projecting to a transverse linear
coordinate and inverting the resulting scalar map on an open Euclidean set. -/
theorem local_parameter_recovery
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E} {Q : Set ℝ} (hQ : IsOpen Q) {a : ℝ} (haQ : a ∈ Q)
    (hf : ContDiffOn ℝ ∞ f Q) (hi : Injective (fderiv ℝ f a)) :
    ∃ (r : E → ℝ) (O : Set E) (A : Set ℝ), IsOpen O ∧ f a ∈ O ∧
      IsOpen A ∧ a ∈ A ∧ A ⊆ Q ∧ ContDiffOn ℝ ∞ r O ∧
      MapsTo r O A ∧ MapsTo f A O ∧ ∀ t ∈ A, r (f t) = t := by
  obtain ⟨L,hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  let g : ℝ → ℝ := fun x => L (f x)
  have hg : ContDiffOn ℝ ∞ g Q := L.contDiff.comp_contDiffOn hf
  have hs : ContDiffAt ℝ ∞ g a := (hg a haQ).contDiffAt (hQ.mem_nhds haQ)
  have hd : HasFDerivAt g (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ) a := by
    have hd' := ((hf a haQ).contDiffAt (hQ.mem_nhds haQ)).differentiableAt (by simp)
    have hh := L.hasFDerivAt.comp a hd'.hasFDerivAt
    have heq : L.comp (fderiv ℝ f a) = (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ) := by
      apply ContinuousLinearMap.ext
      intro v
      exact hL v
    exact heq ▸ hh
  let e := hs.toOpenPartialHomeomorph g hd (by simp)
  have hae : a ∈ e.source := hs.mem_toOpenPartialHomeomorph_source hd (by simp)
  have heq : (e : ℝ → ℝ) = g := rfl
  let A := e.source ∩ (Q ∩ {x | (fderiv ℝ g x).IsInvertible})
  have hD : ContinuousOn (fderiv ℝ g) Q :=
    (hg.fderiv_of_isOpen hQ (m := ∞) (by simp)).continuousOn
  have hA : IsOpen A := e.open_source.inter (hD.isOpen_inter_preimage hQ
    ContinuousLinearMap.isOpen_setOfPred_isInvertible)
  have haA : a ∈ A := ⟨hae,haQ,⟨ContinuousLinearEquiv.refl ℝ ℝ,hd.fderiv.symm⟩⟩
  let O := L ⁻¹' (e '' A)
  let r : E → ℝ := fun x => e.symm (L x)
  have hO : IsOpen O := (e.isOpen_image_of_subset_source hA inter_subset_left).preimage L.continuous
  refine ⟨r,O,A,hO,⟨a,haA,rfl⟩,hA,haA,fun _ ht => ht.2.1,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := hy
    have hex : e.symm (L y) = x := (congrArg e.symm hxy.symm).trans (e.left_inv hx.1)
    obtain ⟨D,hD⟩ := hx.2.2
    have hyc : ContDiffAt ℝ ∞ g x := (hg x hx.2.1).contDiffAt (hQ.mem_nhds hx.2.1)
    have hyd : HasFDerivAt e (D : ℝ →L[ℝ] ℝ) (e.symm (L y)) := by
      rw [heq,hex,hD]
      exact (hyc.differentiableAt (by simp)).hasFDerivAt
    have hyv : ContDiffAt ℝ ∞ e (e.symm (L y)) := by rw [heq,hex]; exact hyc
    have hyt : L y ∈ e.target := hxy ▸ e.map_source hx.1
    exact ((e.contDiffAt_symm hyt hyd hyv).comp y L.contDiff.contDiffAt).contDiffWithinAt
  · intro y hy
    obtain ⟨t,ht,hEq⟩ := hy
    exact (show r y = t from (congrArg e.symm hEq.symm).trans (e.left_inv ht.1)).symm ▸ ht
  · intro t ht
    exact ⟨t,ht,rfl⟩
  · intro t ht
    exact e.left_inv ht.1

end Poincare4D.H1.Handle.I3MarkedAmbient
