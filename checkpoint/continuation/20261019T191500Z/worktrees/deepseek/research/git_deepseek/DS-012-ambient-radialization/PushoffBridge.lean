import Chain
import WholeOriginalHolesPushOff

/-! The push-off bridge: the chain's ray charts become `OpenPartialHomeomorph` charts of `E4`,
so the whole-hole push-off applies to the chain's radialized centres.  The `E4 ≃ₜ ℝ × E³` split is a
parameter (constructed separately). -/

open Set

namespace DSCenterChain

/-- The chart `E4 → M` attached to a ray chart, via a split homeomorphism `e`. -/
noncomputable def toChart {M : Type*} [TopologicalSpace M]
    (e : DSTubeModel.E4 ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    (r : LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart M 3) :
    OpenPartialHomeomorph DSTubeModel.E4 M :=
  (r.openEmbedding.comp e.isOpenEmbedding).toOpenPartialHomeomorph

theorem toChart_apply {M : Type*} [TopologicalSpace M]
    (e : DSTubeModel.E4 ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    (r : LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart M 3) (x : DSTubeModel.E4) :
    toChart e r x = r.F (e x) := rfl

theorem toChart_source {M : Type*} [TopologicalSpace M]
    (e : DSTubeModel.E4 ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    (r : LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart M 3) :
    (toChart e r).source = univ := rfl

theorem toChart_zero {M : Type*} [TopologicalSpace M]
    (e : DSTubeModel.E4 ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    (r : LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart M 3)
    (he0 : e 0 = ((1 : ℝ), 0)) : toChart e r 0 = r.center := by
  rw [toChart_apply, he0]
  rfl

theorem toChart_image_closedBall_subset {M : Type*} [TopologicalSpace M]
    (e : DSTubeModel.E4 ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    (r : LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart M 3) :
    toChart e r '' Metric.closedBall (0 : DSTubeModel.E4) 2 ⊆ Set.range r.F := by
  rintro y ⟨x, -, rfl⟩
  exact ⟨e x, rfl⟩

end DSCenterChain
