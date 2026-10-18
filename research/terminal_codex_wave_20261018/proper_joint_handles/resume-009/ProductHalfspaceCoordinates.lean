import ActualNativeComparisonSuspensions
import NativeCoordinateTransport

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeSuspensionFlow
open NativeBoundaryFlow NativeComparisonTransport

abbrev suspensionModel := nativeModel.prod 𝓘(ℝ,ℝ)
abbrev SuspensionAmbient := (Euclidean4 × EuclideanSpace ℝ (Fin 1)) × ℝ
abbrev SuspensionHorizontal := Euclidean4 × ℝ

/-- Only the ambient linear coordinates are reordered. The original product
atlas and model on W×R are unchanged; the parameter is horizontal. -/
def suspensionLinearCoordinates : SuspensionAmbient ≃L[ℝ] (SuspensionHorizontal × ℝ) :=
  (ContinuousLinearEquiv.prodCongr nativeLinearCoordinates
    (ContinuousLinearEquiv.refl ℝ ℝ)).trans
  ({ toFun := fun q => ((q.1.1,q.2),q.1.2)
     invFun := fun q => ((q.1.1,q.2),q.1.2)
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } :
    ((Euclidean4×ℝ)×ℝ) ≃ₗ[ℝ] ((Euclidean4×ℝ)×ℝ)).toContinuousLinearEquiv

@[simp] theorem suspensionLinearCoordinates_apply (q:SuspensionAmbient) :
    suspensionLinearCoordinates q=((q.1.1,q.2),q.1.2 0) := rfl

@[simp] theorem suspensionLinearCoordinates_symm_apply (q:SuspensionHorizontal×ℝ) :
    suspensionLinearCoordinates.symm q=((q.1.1,WithLp.toLp 2 (fun _:Fin 1=>q.2)),q.1.2) := rfl

theorem suspensionLinearCoordinates_mem_range (q:SuspensionHorizontal×ℝ) :
    suspensionLinearCoordinates.symm q∈range suspensionModel ↔ 0≤q.2 := by
  rw [ModelWithCorners.range_prod]
  have hr : range 𝓘(ℝ,ℝ)=(univ:Set ℝ) := ModelWithCorners.Boundaryless.range_eq_univ
  rw [hr]
  change nativeLinearCoordinates.symm (q.1.1,q.2)∈range nativeModel ∧ q.1.2∈(univ:Set ℝ) ↔ _
  rw [nativeLinearCoordinates_mem_range]
  simp

variable {M:Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd (ModelProd Euclidean4 (EuclideanHalfSpace 1)) ℝ) M]

theorem suspension_boundary_center_normal_zero (p:M)
    (hp:suspensionModel.IsBoundaryPoint p) :
    (suspensionLinearCoordinates (extChartAt suspensionModel p p)).2=0 := by
  have hm : extChartAt suspensionModel p p∈range suspensionModel := ⟨(chartAt _ p) p,rfl⟩
  have hn := (suspensionModel.isBoundaryPoint_iff.mp hp).2
  have hpos : ¬0<(extChartAt suspensionModel p p).1.2 0 := by
    intro h
    apply hn
    simp only [suspensionModel,nativeModel,ModelWithCorners.range_prod,interior_prod_eq,
      ModelWithCorners.Boundaryless.range_eq_univ,interior_univ,
      interior_range_modelWithCornersEuclideanHalfSpace,mem_prod,mem_univ,true_and,and_true]
    exact h
  have hnonneg : 0≤(extChartAt suspensionModel p p).1.2 0 := by
    simpa only [suspensionModel,nativeModel,ModelWithCorners.range_prod,
      ModelWithCorners.Boundaryless.range_eq_univ,range_modelWithCornersEuclideanHalfSpace,
      mem_prod,mem_univ,true_and,and_true,mem_ofPred_eq] using hm
  exact le_antisymm (le_of_not_gt hpos) hnonneg

theorem exists_suspension_chart_halfspace_neighborhood (p:M) :
    ∃A:Set (SuspensionHorizontal×ℝ),IsOpen A ∧
      suspensionLinearCoordinates (extChartAt suspensionModel p p)∈A ∧
      ∀q∈A,0≤q.2→suspensionLinearCoordinates.symm q∈
        (extChartAt suspensionModel p).target := by
  obtain ⟨s,hs,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (extChartAt_target_mem_nhdsWithin (I:=suspensionModel) p)
  obtain ⟨B,hBs,hB,hpB⟩ := mem_nhds_iff.mp hs
  refine ⟨suspensionLinearCoordinates.symm ⁻¹' B,hB.preimage suspensionLinearCoordinates.symm.continuous,
    ?_,?_⟩
  · change suspensionLinearCoordinates.symm (suspensionLinearCoordinates (extChartAt suspensionModel p p))∈B
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hpB
  · intro q hq hq0
    exact hsub ⟨hBs hq,(suspensionLinearCoordinates_mem_range q).mpr hq0⟩
end Poincare4D.NativeSuspensionFlow
