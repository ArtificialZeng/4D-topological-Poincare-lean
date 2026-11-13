import HTPCenter
import Mathlib.Analysis.Normed.Operator.Banach

/-! Ordinary Euclidean normal completion. No boundary inverse theorem is used.
The complement and the conversion to capped chart coordinates remain separate obligations. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped ContDiff
namespace Poincare4D.H1.Handle

variable {E Z F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Complete an injective differential by the prescribed finite-dimensional normal space. -/
theorem htp_exists_linear_completion [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]
    [FiniteDimensional ℝ F] (d : E →L[ℝ] F) (hi : Injective d)
    (hdim : Module.finrank ℝ E + Module.finrank ℝ Z = Module.finrank ℝ F) :
    ∃ L : (E × Z) ≃L[ℝ] F, ∀ v, L (v, 0) = d v := by
  obtain ⟨K, hK⟩ := d.range.exists_isCompl
  have hrange : Module.finrank ℝ d.range = Module.finrank ℝ E :=
    LinearMap.finrank_range_of_inj hi
  have hdimK : Module.finrank ℝ Z = Module.finrank ℝ K := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hK
    omega
  let eZ : Z ≃L[ℝ] K := ContinuousLinearEquiv.ofFinrankEq hdimK
  let l0 : (E × K) ≃L[ℝ] F :=
    d.coprodSubtypeLEquivOfIsCompl hK (d.ker_eq_bot_of_injective hi)
  let L : (E × Z) ≃L[ℝ] F :=
    (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ E) eZ).trans l0
  refine ⟨L, ?_⟩
  intro v
  change d v + ((eZ 0 : K) : F) = d v
  simp

/-- Completing an immersed plane by a supplied linear complement gives an explicit ordinary
normal chart, with a smooth inverse on an open image and support in a prescribed open set. -/
theorem htp_normal_completion_chart (f : E → F) (hf : ContDiff ℝ ∞ f) (a : E)
    (L : (E × Z) ≃L[ℝ] F) (hL : ∀ v, L (v, 0) = fderiv ℝ f a v)
    (G : Set F) (hG : IsOpen G) (haG : f a ∈ G) :
    ∃ (e : OpenPartialHomeomorph (E × Z) F) (O : Set (E × Z)),
      (∀ q, e q = f q.1 + L (0, q.2)) ∧ IsOpen O ∧ (a, 0) ∈ O ∧ O ⊆ e.source ∧
      ContDiffOn ℝ ∞ e O ∧ ContDiffOn ℝ ∞ e.symm (e '' O) ∧
      IsOpen (e '' O) ∧ e '' O ⊆ G ∧ ∀ x, e (x, 0) = f x := by
  let c : E × Z → F := fun q => f q.1 + L (0, q.2)
  have hcs : ContDiff ℝ ∞ c :=
    (hf.comp contDiff_fst).add (L.contDiff.comp (contDiff_const.prodMk contDiff_snd))
  let n : (E × Z) →L[ℝ] F :=
    (L : (E × Z) →L[ℝ] F).comp
      ((0 : (E × Z) →L[ℝ] E).prod (ContinuousLinearMap.snd ℝ E Z))
  have hdf : HasFDerivAt (fun q : E × Z => f q.1)
      ((fderiv ℝ f a).comp (ContinuousLinearMap.fst ℝ E Z)) (a, 0) :=
    (hf.differentiable (by simp) a).hasFDerivAt.comp (a, 0)
      (ContinuousLinearMap.fst ℝ E Z).hasFDerivAt
  have hd : HasFDerivAt c (L : (E × Z) →L[ℝ] F) (a, 0) := by
    have h := hdf.add n.hasFDerivAt
    have heq : (fderiv ℝ f a).comp (ContinuousLinearMap.fst ℝ E Z) + n =
        (L : (E × Z) →L[ℝ] F) := by
      apply ContinuousLinearMap.ext
      intro q
      change fderiv ℝ f a q.1 + L (0, q.2) = L q
      rw [← hL]
      simpa using (map_add L (q.1, 0) (0, q.2)).symm
    exact heq ▸ h
  let e := hcs.contDiffAt.toOpenPartialHomeomorph c hd (by simp)
  have heq : (e : E × Z → F) = c := rfl
  have hae : (a, 0) ∈ e.source := hcs.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp)
  let O := (e.source ∩ {q | (fderiv ℝ c q).IsInvertible}) ∩ c ⁻¹' G
  have hO : IsOpen O := (e.open_source.inter
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
      (contDiff_infty_iff_fderiv.mp hcs).2.continuous)).inter
        (hG.preimage hcs.continuous)
  have haO : (a, 0) ∈ O :=
    ⟨⟨hae, ⟨L, hd.fderiv.symm⟩⟩, by
      change f a + L (0 : E × Z) ∈ G
      simpa using haG⟩
  have hOe : O ⊆ e.source := fun _ h => h.1.1
  refine ⟨e, O, (fun _ => rfl), hO, haO, hOe, ?_, ?_,
    e.isOpen_image_of_subset_source hO hOe, ?_, ?_⟩
  · rw [heq]; exact hcs.contDiffOn
  · intro y hy
    obtain ⟨q, hq, hqy⟩ := hy
    have heinv : e.symm y = q := by rw [← hqy]; exact e.left_inv (hOe hq)
    obtain ⟨D, hD⟩ := hq.1.2
    have hyd : HasFDerivAt e (D : (E × Z) →L[ℝ] F) (e.symm y) := by
      rw [heq, heinv, hD]; exact (hcs.differentiable (by simp) q).hasFDerivAt
    have hyc : ContDiffAt ℝ ∞ e (e.symm y) := by
      rw [heq, heinv]; exact hcs.contDiffAt
    exact (e.contDiffAt_symm (hqy ▸ e.map_source (hOe hq)) hyd hyc).contDiffWithinAt
  · rintro y ⟨q, hq, rfl⟩
    exact hq.2
  · intro x
    change f x + L (0 : E × Z) = f x
    simp

end Poincare4D.H1.Handle
