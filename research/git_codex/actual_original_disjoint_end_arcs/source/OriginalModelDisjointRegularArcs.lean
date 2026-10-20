import FiniteDisjointRegularArcFamily
import ActualOriginalRegularEndArcs

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff

namespace Poincare4D.ActualOriginalDisjointEndArcs

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]

/-- The full family conclusion on the original Euclidean model. -/
structure OriginalRegularArcFamily {N : ℕ} (D : Set M)
    (p q : Fin N → M) (γ : Fin N → ℝ → M) : Prop where
  smooth : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Euclidean4) ∞ (γ i)
  source : ∀ i, γ i 0 = p i
  target : ∀ i, γ i 1 = q i
  stays : ∀ i t, t ∈ Icc (0 : ℝ) 1 → γ i t ∈ D
  injOn : ∀ i, InjOn (γ i) (Icc (0 : ℝ) 1)
  velocity : ∀ i t, t ∈ Icc (0 : ℝ) 1 →
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Euclidean4) (γ i) t (1 : ℝ) ≠ 0
  disjoint : ∀ i j, i ≠ j →
    Disjoint (γ i '' Icc (0 : ℝ) 1) (γ j '' Icc (0 : ℝ) 1)

variable [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- Consume the frozen actual finite-family producer, transporting smoothness
and nonzero velocity back to the original model. The maps and their literal
interval images are unchanged by this model transport. -/
theorem exists_original_model_disjoint_regular_arcs
    {N : ℕ} (p q : Fin N → M) {D : Set M} (hD : IsOpen D)
    (hend : Injective (FiniteDisjointRegularArcFamily.endpoint p q))
    (hjoin : ∀ i, JoinedIn D (p i) (q i)) :
    ∃ γ : Fin N → ℝ → M, OriginalRegularArcFamily D p q γ := by
  let e : Euclidean4 ≃L[ℝ] (Fin 4 → ℝ) := EuclideanSpace.equiv (Fin 4) ℝ
  let I4 := (𝓘(ℝ, Euclidean4)).transContinuousLinearEquiv e
  letI : I4.Boundaryless := by
    constructor
    change range ((𝓘(ℝ, Euclidean4)).transContinuousLinearEquiv e) = univ
    rw [ModelWithCorners.transContinuousLinearEquiv_range,
      ModelWithCorners.range_eq_univ, image_univ, e.surjective.range_eq]
  obtain ⟨γ, hγ, hdisj⟩ :=
    FiniteDisjointRegularArcFamily.exists_finite_disjoint_regular_arcs I4 p q hD hend hjoin
  have hsm (i : Fin N) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Euclidean4) ∞ (γ i) := by
    simpa only [I4, ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right]
      using (hγ i).1
  refine ⟨γ, hsm, fun i => (hγ i).2.1, fun i => (hγ i).2.2.1,
    fun i => (hγ i).2.2.2.1, fun i => (hγ i).2.2.2.2.1, ?_, hdisj⟩
  intro i t ht hz
  let d : M ≃ₘ⟮𝓘(ℝ, Euclidean4), I4⟯ M :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv (𝓘(ℝ, Euclidean4)) M e
  have hc := mfderiv_comp_apply t
    (d.mdifferentiable (by simp) (γ i t))
    ((hsm i).mdifferentiable (by simp) t) (1 : ℝ)
  have heq : d ∘ γ i = γ i := rfl
  rw [heq, hz, map_zero] at hc
  exact (hγ i).2.2.2.2.2 t ht hc

end Poincare4D.ActualOriginalDisjointEndArcs
