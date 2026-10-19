import ActualTopLevelChart

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelBoundary
open ProperCobordism

/-- Restrict the standard halfspace model to its true positive interior.
This is the topological model conversion used with the EXISTING interior
E4 atlas, not another proof of its regular-level IFT. -/
def positiveHalfSpacePartialChart : OpenPartialHomeomorph Euclidean4 (EuclideanHalfSpace 4) where
  toFun := (𝓡∂ 4).symm
  invFun := Subtype.val
  source := {v | 0<v 0}
  target := {w | 0<w.val 0}
  map_source' := by
    intro v hv
    change 0<((𝓡∂ 4).symm v).val 0
    rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hv.le]
    exact hv
  map_target' := by intro w hw; exact hw
  left_inv' := by
    intro v hv
    rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hv.le]
  right_inv' := by
    intro w _
    apply Subtype.ext
    rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le w.property]
  open_source := isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0)
  open_target := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).comp continuous_subtype_val)
  continuousOn_toFun := (𝓡∂ 4).continuous_symm.continuousOn
  continuousOn_invFun := continuous_subtype_val.continuousOn

variable {X : Type} [TopologicalSpace X]

/-- A given genuine E4 chart becomes a positive-interior halfspace chart
around the SAME selected point by an explicit ordinary translation. -/
theorem exists_positive_halfspace_chart_of_euclidean
    (C : OpenPartialHomeomorph X Euclidean4) (x : X) (hx : x∈C.source) :
    ∃ E : OpenPartialHomeomorph X (EuclideanHalfSpace 4), x∈E.source ∧
      E.source⊆C.source ∧ ∀ y∈E.source, 0<(E y).val 0 := by
  let t : Euclidean4 := EuclideanSpace.single 0 1-C x
  let T := (Homeomorph.addRight t).toOpenPartialHomeomorph
  let E := C.trans (T.trans positiveHalfSpacePartialChart)
  have hcenter : T (C x)=EuclideanSpace.single 0 1 := by
    change C x+(EuclideanSpace.single 0 1-C x)=EuclideanSpace.single 0 1
    abel
  refine ⟨E,?_,fun _ hy => hy.1,?_⟩
  · refine ⟨hx,mem_univ _,?_⟩
    change 0<(T (C x)) 0
    rw [hcenter]
    simp
  · intro y hy
    exact positiveHalfSpacePartialChart.map_source hy.2.2

end Poincare4D.ActualRegularMiddleLevelBoundary
