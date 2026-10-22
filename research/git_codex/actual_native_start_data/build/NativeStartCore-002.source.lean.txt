import NativeStartTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeStartData
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open NormalTubeParallelTransversality ActualNativeDualClearingNext
open ManifoldArcRealization.FiniteFamilyDiskClearing
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

instance sphereComplexModel_boundaryless : sphereComplexModel.Boundaryless where
  range_eq_univ := by
    rw [sphereComplexModel, ModelWithCorners.transContinuousLinearEquiv_range,
      ModelWithCorners.range_eq_univ, image_univ]
    exact sphereComplexCoordinates.surjective.range_eq

section ModelTransport
variable {N : Type*} [TopologicalSpace N] [ChartedSpace E2 N]

/-- The identity on the unchanged source, with genuinely transported model. -/
def sphereModelChange : N ≃ₘ^∞⟮𝓘(ℝ,E2),sphereComplexModel⟯ N :=
  ContinuousLinearEquiv.toTransContinuousLinearEquiv 𝓘(ℝ,E2) N sphereComplexCoordinates

instance sphereComplexModel_isManifold [IsManifold 𝓘(ℝ,E2) ∞ N] :
    IsManifold sphereComplexModel ∞ N := by
  unfold sphereComplexModel
  infer_instance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable {J : ModelWithCorners ℝ E H}

theorem smooth_complex_model {f : N → M} (hf : ContMDiff 𝓘(ℝ,E2) J ∞ f) :
    ContMDiff sphereComplexModel J ∞ f :=
  (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left sphereComplexCoordinates).mpr hf

/-- The actual derivative changes only by the derivative of the identity
model equivalence on the original source. -/
theorem mfderiv_complex_model {f : N → M} (hf : ContMDiff 𝓘(ℝ,E2) J ∞ f) (x : N) :
    mfderiv sphereComplexModel J f x =
      (mfderiv 𝓘(ℝ,E2) J f x).comp
        (mfderiv sphereComplexModel 𝓘(ℝ,E2) (sphereModelChange (N:=N)).symm x) := by
  exact mfderiv_comp x (hf.mdifferentiableAt (by simp))
    ((sphereModelChange (N:=N)).symm.contMDiff.mdifferentiableAt (by simp))

/-- Reindexing model coordinates preserves the literal ambient tangent plane. -/
theorem range_mfderiv_complex_model {f : N → M}
    (hf : ContMDiff 𝓘(ℝ,E2) J ∞ f) (x : N) :
    (mfderiv sphereComplexModel J f x).range = (mfderiv 𝓘(ℝ,E2) J f x).range := by
  have hs : Surjective
      (mfderiv sphereComplexModel 𝓘(ℝ,E2) (sphereModelChange (N:=N)).symm x) :=
    (((sphereModelChange (N:=N)).symm.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
      (by simp)).surjective
  apply SetLike.coe_injective
  change Set.range (mfderiv sphereComplexModel J f x) = Set.range (mfderiv 𝓘(ℝ,E2) J f x)
  rw [mfderiv_complex_model hf x]
  exact hs.range_comp _

theorem injective_mfderiv_complex_model {f : N → M}
    (hf : ContMDiff 𝓘(ℝ,E2) J ∞ f) (x : N)
    (hinj : Injective (mfderiv 𝓘(ℝ,E2) J f x)) :
    Injective (mfderiv sphereComplexModel J f x) := by
  rw [mfderiv_complex_model hf x]
  exact hinj.comp (((sphereModelChange (N:=N)).symm.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective

/-- The unchanged clearing consumer applied to the genuine E2 source. -/
theorem exists_start_data_native [IsManifold 𝓘(ℝ,E2) ∞ N] [FiniteDimensional ℝ E]
    (f : N → M) (hf : ContMDiff 𝓘(ℝ,E2) J ∞ f)
    (hreg : ∀ x, Injective (mfderiv 𝓘(ℝ,E2) J f x))
    (δ : ℂ → M) (p : ℂ) (x : N) (hxp : f x = δ p)
    (hunique : ∀ y, f y = δ p → y = x)
    (htrans : Disjoint (mfderiv 𝓘(ℝ,ℂ) J δ p).range (mfderiv 𝓘(ℝ,E2) J f x).range)
    (U : Set N) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ d : StartData (I:=sphereComplexModel) (J:=J) f δ p,
      d.chart.source ⊆ U ∧ d.chart.symm 0 = x := by
  have himm : ∀ y, IsDiffImmersionAt sphereComplexModel J f y := by
    intro y
    exact ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
      (injective_mfderiv_complex_model hf y (hreg y))
  have ht : Disjoint (mfderiv 𝓘(ℝ,ℂ) J δ p).range
      (tangentPlane (I:=sphereComplexModel) (J:=J) f x) := by
    change Disjoint _ (mfderiv sphereComplexModel J f x).range
    rw [range_mfderiv_complex_model hf x]
    exact htrans
  exact exists_start_data_of_interior f (smooth_complex_model hf) himm δ p x
    BoundarylessManifold.isInteriorPoint hxp hunique ht U hU hxU

end ModelTransport

end Poincare4D.ActualNativeStartData
