import ActualChartDerivatives

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.TransverseSphereIntersections
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open OriginalSmoothSphereTubes

section WrittenCoordinates
variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H')
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- Actual chart Jacobians represent the ACTUAL mfderiv as the genuine
ordinary derivative of the same map in its actual preferred coordinates. -/
theorem represented_derivative_eq_written
    (f : M→N) (x : M) (hf : MDifferentiableAt I J f x) :
    representDerivative (chartTangentEquiv I x).symm (chartTangentEquiv J (f x))
      (mfderiv I J f x)=
      fderiv ℝ (writtenInExtChartAt I J x f) (extChartAt I x x) := by
  rw [chartTangentEquiv_eq_model,chartTangentEquiv_eq_model,hf.mfderiv,
    ModelWithCorners.range_eq_univ,fderivWithin_univ]
  ext v
  rfl
end WrittenCoordinates

section Spheres
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
  (e f : CellBoundary 3→X)

/-- Transversality in the ACTUAL common tangent fiber. Equality h must be
supplied and is used to transport the second derivative to the first point. -/
def MeetTransverseAt (u v : CellBoundary 3) (h : e u=f v) : Prop :=
  IsCompl (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) e u).range
    (((equalTangentFiber (𝓡∂ 4) h.symm).toContinuousLinearMap).comp
      (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) f v)).range

/-- Genuine same-coordinate transverse matrices are obtained from actual
immersion proofs and actual tangent complementarity, not assumed by rank. -/
theorem transverse_written_derivatives
    (he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e)
    (hf : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ f)
    (Ce : ContinuousNormalFrame e) (Cf : ContinuousNormalFrame f)
    (u v : CellBoundary 3) (h : e u=f v) (ht : MeetTransverseAt e f u v h) :
    Injective (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ,E2) (𝓡∂ 4) u e) (extChartAt 𝓘(ℝ,E2) u u)) ∧
    Injective (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ,E2) (𝓡∂ 4) v f) (extChartAt 𝓘(ℝ,E2) v v)) ∧
    IsCompl
      (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ,E2) (𝓡∂ 4) u e) (extChartAt 𝓘(ℝ,E2) u u)).range
      (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ,E2) (𝓡∂ 4) v f) (extChartAt 𝓘(ℝ,E2) v v)).range := by
  let S := (chartTangentEquiv 𝓘(ℝ,E2) u).symm
  let T := (chartTangentEquiv 𝓘(ℝ,E2) v).symm
  let C := chartTangentEquiv (𝓡∂ 4) (e u)
  let D := chartTangentEquiv (𝓡∂ 4) (f v)
  let de := mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) e u
  let df := mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) f v
  let E := equalTangentFiber (𝓡∂ 4) h.symm
  have hB : representDerivative T D df=representDerivative T C (E.toContinuousLinearMap.comp df) := by
    apply ContinuousLinearMap.ext
    intro z
    change D (df (T z))=C (E (df (T z)))
    exact (congrArg (fun A=>A (df (T z))) (equalTangentFiber_chart (𝓡∂ 4) h.symm)).symm
  have hC : IsCompl (representDerivative S C de).range (representDerivative T D df).range := by
    rw [hB,representDerivative_range,representDerivative_range]
    exact Submodule.isCompl_map C.toLinearEquiv ht
  have hA := representDerivative_injective S C de (Ce.injective_derivative u)
  have hB' := representDerivative_injective T D df (Cf.injective_derivative v)
  have hde := represented_derivative_eq_written 𝓘(ℝ,E2) (𝓡∂ 4) e u
    (he.mdifferentiableAt (by simp))
  have hdf := represented_derivative_eq_written 𝓘(ℝ,E2) (𝓡∂ 4) f v
    (hf.mdifferentiableAt (by simp))
  change representDerivative S C de=_ at hde
  change representDerivative T D df=_ at hdf
  rw [hde] at hA hC
  rw [hdf] at hB' hC
  exact ⟨hA,hB',hC⟩
end Spheres

end Poincare4D.TransverseSphereIntersections
