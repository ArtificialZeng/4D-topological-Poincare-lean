import PositiveCylinderLocalCompact
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualPositiveTimeCylinderCover
open Set Metric Function Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour)

/-- Finite unions of finite compact smooth plane image covers. -/
theorem finite_covers_union (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] {J : Type} [Fintype J] (A : J → Set X)
    (hA : ∀ j, ∃ n : ℕ, ∃ e : Fin n → ℂ → X, ∃ L : Fin n → Set ℂ,
      (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (L i)) ∧
      A j ⊆ ⋃ i, e i '' L i) :
    ∃ n : ℕ, ∃ e : Fin n → ℂ → X, ∃ L : Fin n → Set ℂ,
      (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (L i)) ∧
      (⋃ j, A j) ⊆ ⋃ i, e i '' L i := by
  classical
  choose n e L he hL hcover using hA
  let S := Σ j, Fin (n j)
  let eqv := Fintype.equivFin S
  refine ⟨Fintype.card S,fun i => e (eqv.symm i).1 (eqv.symm i).2,
    fun i => L (eqv.symm i).1 (eqv.symm i).2,
    fun i => he _ _,fun i => hL _ _,?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover j hj)
  refine mem_iUnion.mpr ⟨eqv ⟨j,i⟩,?_⟩
  have hcancel : eqv.symm (eqv (⟨j,i⟩ : S)) = (⟨j,i⟩ : S) := eqv.symm_apply_apply _
  change x ∈ e (eqv.symm (eqv (⟨j,i⟩ : S))).1 (eqv.symm (eqv (⟨j,i⟩ : S))).2 ''
    L (eqv.symm (eqv (⟨j,i⟩ : S))).1 (eqv.symm (eqv (⟨j,i⟩ : S))).2
  rw [hcancel]
  exact hi
end Poincare4D.ActualPositiveTimeCylinderCover
