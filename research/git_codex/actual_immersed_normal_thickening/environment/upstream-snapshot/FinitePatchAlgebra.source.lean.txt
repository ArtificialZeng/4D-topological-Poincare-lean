import FinitePatchFamilyTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.FiniteNativePatchFamily
open ManifoldRelativeImmersion CoreReembedding.WhitneyGeneralPosition
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
variable {n : ℕ} (e : Fin n→PartialDiffeomorph JFour ICoord X Ambient ∞)
  (ρ : Fin n→ℂ→ℝ) (d : ℂ→X)

theorem patchStep_of_zero (i : Fin n) (v : Parameters n) (f : ℂ→X) (hv : v i=0) :
    patchStep e ρ i v f=f := by
  funext x
  apply PartialDiffeomorph.patchMap_eq_self
  rw [hv,smul_zero,sub_zero]

theorem patchStep_fixed (i : Fin n) (v : Parameters n) (f : ℂ→X) (x : ℂ)
    (hx : x∉tsupport (ρ i)) : patchStep e ρ i v f x=f x := by
  apply PartialDiffeomorph.patchMap_eq_self
  rw [image_eq_zero_of_notMem_tsupport hx,zero_smul,sub_zero]

theorem ordered_append_singleton (l : List (Fin n)) (i : Fin n) (v : Parameters n) :
    orderedFamily e ρ d (l++[i]) v=patchStep e ρ i v (orderedFamily e ρ d l v) := by
  simp only [orderedFamily,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem ordered_zero_on_list (l : List (Fin n)) (v : Parameters n)
    (hv : ∀i∈l,v i=0) : orderedFamily e ρ d l v=d := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | @append_singleton l i ih =>
    rw [ordered_append_singleton,patchStep_of_zero e ρ i v _ (hv i (by simp))]
    exact ih (fun j hj=>hv j (by simp [hj]))

theorem ordered_zero (l : List (Fin n)) : orderedFamily e ρ d l 0=d :=
  ordered_zero_on_list e ρ d l 0 (fun _ _=>rfl)

theorem ordered_fixed (l : List (Fin n)) (v : Parameters n) (x : ℂ)
    (hx : ∀i,x∉tsupport (ρ i)) : orderedFamily e ρ d l v x=d x := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | @append_singleton l i ih =>
    rw [ordered_append_singleton,patchStep_fixed e ρ i v _ x (hx i)]
    exact ih

theorem ordered_parameter_congr (l : List (Fin n)) (v w : Parameters n)
    (hvw : ∀i∈l,v i=w i) : orderedFamily e ρ d l v=orderedFamily e ρ d l w := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | @append_singleton l i ih =>
    rw [ordered_append_singleton,ordered_append_singleton,
      ih (fun j hj=>hvw j (by simp [hj]))]
    unfold patchStep
    rw [hvw i (by simp)]

/-- Any zero-parameter suffix is literally inactive in the actual ordered fold. -/
theorem ordered_append_zero_suffix (l r : List (Fin n)) (v : Parameters n)
    (hr : ∀i∈r,v i=0) : orderedFamily e ρ d (l++r) v=orderedFamily e ρ d l v := by
  simpa only [orderedFamily,List.foldl_append] using
    ordered_zero_on_list e ρ (orderedFamily e ρ d l v) r v hr

end Poincare4D.FiniteNativePatchFamily
