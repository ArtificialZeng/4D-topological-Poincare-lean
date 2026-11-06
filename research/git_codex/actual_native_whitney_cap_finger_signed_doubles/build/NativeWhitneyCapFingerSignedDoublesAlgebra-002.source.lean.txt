import NativeWhitneyCapFingerSignedDoublesTarget
import NativeChartMixedCoefficientCore
import DifferentialGeometry.Topology.VectorField.PartialDiffeomorphLinearization
import ZeroCornerSignConstancy

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyCapFingerSignedDoubles
open ManifoldRelativeImmersion (IPlane)
open ActualIntersectionSign (jointMatrix)
open ActualNativeChartMixedCoefficient (complexSheetMatrix complexPairCoordinates)

/-- The existing ordered complex columns give the determinant of the actual
joint derivative in the same real product basis as the finger model. -/
theorem det_complex_joint_coprod (A B : ℂ →L[ℝ] (ℂ × ℂ)) :
    (jointMatrix (complexSheetMatrix A) (complexSheetMatrix B)).det =
      (A.coprod B).toLinearMap.det := by
  let e : Module.Basis (Fin 4) ℝ (ℂ × ℂ) :=
    (Complex.basisOneI.prod Complex.basisOneI).reindex finSumFinEquiv
  have h0 : (finSumFinEquiv (m := 2) (n := 2)).symm (0:Fin 4) = Sum.inl (0:Fin 2) := rfl
  have h1 : (finSumFinEquiv (m := 2) (n := 2)).symm (1:Fin 4) = Sum.inl (1:Fin 2) := rfl
  have h2 : (finSumFinEquiv (m := 2) (n := 2)).symm (2:Fin 4) = Sum.inr (0:Fin 2) := rfl
  have h3 : (finSumFinEquiv (m := 2) (n := 2)).symm (3:Fin 4) = Sum.inr (1:Fin 2) := rfl
  rw [← LinearMap.det_toMatrix e]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jointMatrix, complexSheetMatrix, complexPairCoordinates, e, LinearMap.toMatrix_apply,
      Module.Basis.reindex_apply, h0,h1,h2,h3,
      Module.Basis.prod_apply, Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr,
      Complex.coe_basisOneI_repr, Complex.coe_basisOneI]

theorem coprod_comp_sources (A B : ℂ →L[ℝ] (ℂ × ℂ)) (P Q : ℂ →L[ℝ] ℂ) :
    (A.comp P).coprod (B.comp Q) = (A.coprod B).comp (P.prodMap Q) := by
  apply ContinuousLinearMap.ext
  intro z
  rfl

theorem plane_chart_fderiv_invertible (a : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
    {x : ℂ} (hx : x ∈ a.source) : (fderiv ℝ a x).IsInvertible := by
  have h := DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph a (by simp) hx
  rwa [mfderiv_eq_fderiv] at h

private theorem plane_chart_fderiv_det_ne_zero (a : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
    {x : ℂ} (hx : x ∈ a.source) : (fderiv ℝ a x).toLinearMap.det ≠ 0 := by
  obtain ⟨E,hE⟩ := plane_chart_fderiv_invertible a hx
  rw [← hE]
  exact E.toLinearEquiv.isUnit_det'.ne_zero

/-- Both actual source derivatives are read along their own inverse paths.
Their determinant product stays in one real sign component. -/
theorem source_det_product_uniform_sign
    (a b : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞) (r Rsrc : ℝ) (hr : 0 < r)
    (hRadius : 4*r < Rsrc) (hBall : closedBall (0 : ℂ) Rsrc ⊆ a.target ∩ b.target) :
    let d := fun s : ℝ => (fderiv ℝ a (a.symm (s : ℂ))).toLinearMap.det *
      (fderiv ℝ b (b.symm ((s : ℂ) * Complex.I))).toLinearMap.det
    (0 < d r ∧ 0 < d (-r)) ∨ (d r < 0 ∧ d (-r) < 0) := by
  dsimp only
  let I := Icc (-r) r
  let α : ℝ → ℂ := fun s => (s : ℂ)
  let ζ : ℝ → ℂ := fun s => (s : ℂ) * Complex.I
  have hBound (s : ℝ) (hs : s ∈ I) : ‖(s : ℂ)‖ ≤ r := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr hs
  have hα : MapsTo α I a.target := by
    intro s hs
    apply (hBall ?_).1
    rw [mem_closedBall,dist_zero_right]
    exact (hBound s hs).trans (by linarith)
  have hζ : MapsTo ζ I b.target := by
    intro s hs
    apply (hBall ?_).2
    change (s : ℂ) * Complex.I ∈ closedBall (0 : ℂ) Rsrc
    rw [mem_closedBall,dist_zero_right,norm_mul,Complex.norm_I,mul_one]
    exact (hBound s hs).trans (by linarith)
  have hαc : Continuous α := Complex.ofRealCLM.continuous
  have hζc : Continuous ζ := hαc.mul continuous_const
  have hau : MapsTo (a.symm ∘ α) I a.source := fun s hs => a.map_target (hα hs)
  have hbv : MapsTo (b.symm ∘ ζ) I b.source := fun s hs => b.map_target (hζ hs)
  have hac := (a.contMDiffOn.contDiffOn.continuousOn_fderiv_of_isOpen a.open_source (by simp)).comp
    (a.symm.contMDiffOn.continuousOn.comp hαc.continuousOn hα) hau
  have hbc := (b.contMDiffOn.contDiffOn.continuousOn_fderiv_of_isOpen b.open_source (by simp)).comp
    (b.symm.contMDiffOn.continuousOn.comp hζc.continuousOn hζ) hbv
  let d := fun s : ℝ => (fderiv ℝ a (a.symm (s : ℂ))).toLinearMap.det *
    (fderiv ℝ b (b.symm ((s : ℂ) * Complex.I))).toLinearMap.det
  have hd : ContinuousOn d I :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn hac).mul
      (ContinuousLinearMap.continuous_det.comp_continuousOn hbc)
  have hNonzero (s : ℝ) (hs : s ∈ I) : d s ≠ 0 :=
    mul_ne_zero (plane_chart_fderiv_det_ne_zero a (hau hs))
      (plane_chart_fderiv_det_ne_zero b (hbv hs))
  have hp : r ∈ I := ⟨by linarith,le_rfl⟩
  have hm : -r ∈ I := ⟨le_rfl,by linarith⟩
  rcases ActualZeroCornerSignConstancy.preconnected_nonzero_uniform_sign
      isPreconnected_Icc d hd hNonzero r hp with h | h
  · exact Or.inl ⟨h r hp,h (-r) hm⟩
  · exact Or.inr ⟨h r hp,h (-r) hm⟩

end Poincare4D.ActualNativeWhitneyCapFingerSignedDoubles

#print axioms Poincare4D.ActualNativeWhitneyCapFingerSignedDoubles.det_complex_joint_coprod
#print axioms Poincare4D.ActualNativeWhitneyCapFingerSignedDoubles.source_det_product_uniform_sign
