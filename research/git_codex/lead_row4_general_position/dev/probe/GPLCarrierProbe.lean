import GPLTransport

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

/-- The stored compatible metric supplies Hausdorffness for chart pasting. -/
theorem Geometry.ambient_t2 {X : Type*} [TopologicalSpace X]
    {M : IntersectionAmbient X} (D : Geometry M) : T2Space M.Space := by
  have ht : @T2Space M.Space D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
    let : MetricSpace M.Space := D.metric
    infer_instance
  rwa [D.compatible] at ht

/-- A whole supported ambient family lifts jointly to the original carrier.
No successful native family is assumed; the embedding topology gives continuity. -/
theorem exists_joint_native_lift {X : Type*} [TopologicalSpace X]
    (M : IntersectionAmbient X) (H : ℝ → M.Space ≃ₜ M.Space) {K : Set M.Space}
    (hK : K ⊆ range M.into) (hf : ∀ t x, x ∉ K → H t x = x)
    (hc : Continuous (fun p : ℝ × M.Space => H p.1 p.2))
    (hci : Continuous (fun p : ℝ × M.Space => (H p.1).symm p.2)) :
    ∃ k : ℝ → X ≃ₜ X,
      (∀ t x, M.into (k t x) = H t (M.into x)) ∧
      Continuous (fun p : ℝ × X => k p.1 p.2) ∧
      Continuous (fun p : ℝ × X => (k p.1).symm p.2) := by
  choose k hm using fun t => exists_native_lift M (H t) hK (hf t)
  have hmi (t : ℝ) (x : X) : M.into ((k t).symm x) = (H t).symm (M.into x) := by
    apply (H t).injective
    rw [← hm, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  refine ⟨k, hm, ?_, ?_⟩
  · apply M.embedding.toIsInducing.continuous_iff.mpr
    have h := hc.comp (continuous_fst.prodMk (M.into.continuous.comp continuous_snd))
    simpa only [Function.comp_def, hm] using h
  · apply M.embedding.toIsInducing.continuous_iff.mpr
    have h := hci.comp (continuous_fst.prodMk (M.into.continuous.comp continuous_snd))
    simpa only [Function.comp_def, hmi] using h

/-- Native temporal equalities follow from the marking and the original embedding. -/
theorem native_eq_of_ambient_eq {X : Type*} [TopologicalSpace X]
    (M : IntersectionAmbient X) {H : ℝ → M.Space ≃ₜ M.Space} {k : ℝ → X ≃ₜ X}
    (hm : ∀ t x, M.into (k t x) = H t (M.into x)) {s t : ℝ} (he : H s = H t) : k s = k t := by
  apply Homeomorph.ext
  intro x
  apply M.embedding.injective
  rw [hm, hm, he]

theorem native_identity_of_ambient_identity {X : Type*} [TopologicalSpace X]
    (M : IntersectionAmbient X) {H : ℝ → M.Space ≃ₜ M.Space} {k : ℝ → X ≃ₜ X}
    (hm : ∀ t x, M.into (k t x) = H t (M.into x)) {t : ℝ}
    (he : H t = Homeomorph.refl M.Space) : k t = Homeomorph.refl X := by
  apply Homeomorph.ext
  intro x
  apply M.embedding.injective
  rw [hm, he]
  rfl

end Poincare4D.GPL.Global
