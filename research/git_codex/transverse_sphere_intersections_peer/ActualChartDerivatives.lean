import CompactParameterMeetings

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.TransverseSphereIntersections

section ActualCharts
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Genuine derivative of the actual extended chart at its own base point,
followed only by the canonical tangent identification in a normed space. -/
def chartTangentEquiv (x : M) : TangentSpace I x≃L[ℝ] E :=
  (Classical.choose (isInvertible_mfderiv_extChartAt (I:=I) (mem_extChartAt_source x))).trans
    (NormedSpace.fromTangentSpace (𝕜:=ℝ) (extChartAt I x x))

theorem chartTangentEquiv_apply (x : M) (v : TangentSpace I x) :
    chartTangentEquiv I x v=
      NormedSpace.fromTangentSpace (𝕜:=ℝ) (extChartAt I x x)
        (mfderiv I 𝓘(ℝ,E) (extChartAt I x) x v) := by
  exact congrArg (fun L=>NormedSpace.fromTangentSpace (𝕜:=ℝ) (extChartAt I x x) (L v))
    (Classical.choose_spec (isInvertible_mfderiv_extChartAt (I:=I) (mem_extChartAt_source x)))

/-- Foundational compatibility with Mathlib's chosen-chart tangent model.
This concerns the SAME point and the actual chart derivative, not an
arbitrary identification of fibers at different points. -/
theorem chartTangentEquiv_eq_model (x : M) :
    chartTangentEquiv I x=tangentSpaceCastModel I x := by
  ext v
  rw [chartTangentEquiv_apply,mfderiv_extChartAt_self]
  rfl

/-- Equality-certified transport of the ACTUAL tangent fiber. -/
def equalTangentFiber {x y : M} (h : x=y) : TangentSpace I x≃L[ℝ] TangentSpace I y := by
  subst y
  exact ContinuousLinearEquiv.refl ℝ _

/-- The model identification commutes with transport ONLY because the
base points are proved equal; no different-point fiber identification. -/
theorem equalTangentFiber_chart {x y : M} (h : x=y) :
    (equalTangentFiber I h).trans (chartTangentEquiv I y)=chartTangentEquiv I x := by
  subst y
  rfl
end ActualCharts

section Coordinates
variable {A U V B : Type*}
  [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
  [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup B] [Module ℝ B] [TopologicalSpace B]

/-- Represent a genuine derivative using actual source and target chart
Jacobians. This is intermediate coordinate data, never an extra assumption. -/
def representDerivative (S : A≃L[ℝ] U) (C : V≃L[ℝ] B) (D : U→L[ℝ] V) : A→L[ℝ] B :=
  C.toContinuousLinearMap.comp (D.comp S.toContinuousLinearMap)

theorem representDerivative_injective (S : A≃L[ℝ] U) (C : V≃L[ℝ] B)
    (D : U→L[ℝ] V) (hD : Injective D) : Injective (representDerivative S C D) :=
  C.injective.comp (hD.comp S.injective)

/-- A true coordinate change preserves exactly the original derivative
range, with no finite-rank assertion standing in for the image identity. -/
theorem representDerivative_range (S : A≃L[ℝ] U) (C : V≃L[ℝ] B) (D : U→L[ℝ] V) :
    (representDerivative S C D).range=D.range.map C.toLinearEquiv.toLinearMap := by
  ext v
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨D (S a),⟨S a,rfl⟩,rfl⟩
  · rintro ⟨w,⟨u,rfl⟩,hv⟩
    refine ⟨S.symm u,?_⟩
    change C (D (S (S.symm u)))=v
    rw [S.apply_symm_apply]
    exact hv
end Coordinates

end Poincare4D.TransverseSphereIntersections
