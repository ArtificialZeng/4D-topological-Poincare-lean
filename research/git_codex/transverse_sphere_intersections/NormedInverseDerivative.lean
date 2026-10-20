import CoordinateSphereDerivatives

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.TransverseSphereIntersections

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A genuine ordinary derivative equivalence yields invertibility of the
ACTUAL manifold derivative on normed spaces. Only canonical normed-space
tangent identifications are used; no cross-point fiber casts. -/
theorem normed_mfderiv_invertible {f : E→F} {x : E} (A : E≃L[ℝ] F)
    (hf : HasFDerivAt f (A : E→L[ℝ] F) x) :
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x).IsInvertible := by
  let S := NormedSpace.fromTangentSpace (𝕜:=ℝ) x
  let T := NormedSpace.fromTangentSpace (𝕜:=ℝ) (f x)
  refine ⟨(S.trans A).trans T.symm,?_⟩
  have hm : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) f x := hf.differentiableAt.mdifferentiableAt
  rw [hm.mfderiv,writtenInExtChartAt_model_space,ModelWithCorners.range_eq_univ,fderivWithin_univ]
  simp only [mfld_simps]
  rw [hf.fderiv]
  ext v
  rfl

end Poincare4D.TransverseSphereIntersections
