import IdealHandleDecomposition
import IdealHandleSanity

/-! Sanity check: the equivalence closure cannot enlarge the central cell. -/
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set
open Poincare4D.IdealDesign (Step)

theorem annular_nonempty : annularDomain.Nonempty :=
  ⟨(0,(1/2 : ℝ),0), by constructor <;> norm_num [annularDomain]⟩

theorem chart_image_nonempty : (range chart).Nonempty := by
  obtain ⟨x,hx⟩ := annular_nonempty
  exact ⟨chart ⟨x,hx⟩, mem_range_self _⟩

theorem typeIII_mem_iff_of_alphaRel (P : List Bool → Set (List Step))
    (θ : List Bool → List Step → ℝ × ℝ → ℝ) {x y : Handle}
    (h : HandleAlphaRel P θ x y) : x ∈ typeIII ↔ y ∈ typeIII := by
  change Relation.EqvGen (HandleAlphaGen P θ) x y at h
  induction h with
  | rel x y h =>
    rcases h with ⟨X,Y,_,rfl,rfl⟩ | ⟨hx,hy⟩
    · have hx : chart X ∉ typeIII := fun hc =>
        Set.disjoint_left.1 typeIII_disjoint_chart hc (mem_range_self X)
      have hy : chart Y ∉ typeIII := fun hc =>
        Set.disjoint_left.1 typeIII_disjoint_chart hc (mem_range_self Y)
      simp only [hx,hy]
    · exact iff_of_true hx hy
  | refl x => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

theorem typeIII_exact_element (P : List Bool → Set (List Step))
    (θ : List Bool → List Step → ℝ × ℝ → ℝ) {x : Handle} (hx : x ∈ typeIII) :
    handleAlphaElement P θ x = typeIII := by
  ext y
  constructor
  · intro h
    exact (typeIII_mem_iff_of_alphaRel P θ h).1 hx
  · intro hy
    exact Relation.EqvGen.rel _ _ (Or.inr ⟨hx,hy⟩)

end Poincare4D.IdealHandleModel
