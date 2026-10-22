import RawIntervalLocalPatch
import ActualCornerPieces

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.RawIntervalCorner
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts Poincare4D.NormalTubeParallelTransversality
open Poincare4D.ActualTransverseSphereCornerChart Poincare4D.PrescribedLocalCornerPatch
open Poincare4D.PrescribedCornerImmersion Poincare4D.PrescribedCornerNormalFrame
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Only the coordinate velocities on the actual open source interval are used. -/
theorem prescribed_patch_mfderiv_injective_local {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    {ε : ℝ} (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    (hAv : ∀t∈Ioo (-2*ε) (2*ε),firstCoordinateVelocity O T Q S a b C A t≠0)
    (hBv : ∀t∈Ioo (-2*ε) (2*ε),secondCoordinateVelocity O T Q S a b C B t≠0) :
    ∀z∈openSquare ε,Injective (mfderiv 𝓘(ℝ,ℝ×ℝ) (𝓡∂ 4) H z) := by
  intro z hz
  apply patch_mfderiv_injective_of_mixed O T Q S a b C A B H hH hz
  have ha := chart_curve_differentiableAt O T Q S a b C A hA z.1
    (hH.curves_source z.1 hz.1).1
  have hb := chart_curve_differentiableAt O T Q S a b C B hB z.2
    (hH.curves_source z.2 hz.2).2
  exact Poincare4D.MixedCoordinateDerivative.mixed_fderiv_injective
    (fun t : ℝ=>(C.chart (A t)).2) (fun t : ℝ=>(C.chart (B t)).1) z
    ha.snd hb.fst (hAv z.1 hz.1) (hBv z.2 hz.2)

theorem exists_actual_normal_quotient_basis_local {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    {ε : ℝ}
    (hAvel : ∀t∈Ioo (-2*ε) (2*ε),firstCoordinateVelocity O T Q S a b C A t≠0)
    (hBvel : ∀t∈Ioo (-2*ε) (2*ε),secondCoordinateVelocity O T Q S a b C B t≠0) (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    (z : {z : ℝ×ℝ // z∈openSquare ε}) :
    ∃bq : Module.Basis (Fin 2) ℝ
        (TangentSpace (𝓡∂ 4) (H z.val) ⧸
          (mfderiv 𝓘(ℝ,ℝ×ℝ) (𝓡∂ 4) H z.val).range),
      ∀i : Fin 2,bq i=Submodule.Quotient.mk
        (actualNormalVector O T Q S a b C A B H hH z i) := by
  let av := firstCoordinateVelocity O T Q S a b C A z.val.1
  let bv := secondCoordinateVelocity O T Q S a b C B z.val.2
  have hav : av≠0 := hAvel z.val.1 z.property.1
  have hbv : bv≠0 := hBvel z.val.2 z.property.2
  let L := Poincare4D.MixedCornerFrame.mixedFrameEquiv av bv hav hbv
  let D := mfderiv 𝓘(ℝ,ℝ×ℝ) (𝓡∂ 4) H z.val
  let EC := chartNormedDerivative O T Q S a b C (H z.val)
    (hH.image_source z.val z.property)
  let EZ := ((NormedSpace.fromTangentSpace z.val).prodCongr
    (ContinuousLinearEquiv.refl ℝ (ℝ×ℝ))).trans (L.trans EC.symm)
  have hEZ : ∀v : TangentSpace 𝓘(ℝ,ℝ×ℝ) z.val,EZ (v,0)=D v := by
    intro v
    apply EC.injective
    change EC (EC.symm (L (NormedSpace.fromTangentSpace z.val v,0)))=EC (D v)
    rw [EC.apply_symm_apply]
    rw [chartNormedDerivative_mfderiv_patch O T Q S a b C A B hA hB H hH z.property]
    change ((NormedSpace.fromTangentSpace z.val v).2 • bv + 0 •
        Poincare4D.MixedCornerFrame.quarterTurn bv,
      (NormedSpace.fromTangentSpace z.val v).1 • av + 0 •
        Poincare4D.MixedCornerFrame.quarterTurn av) = _
    simp only [zero_smul,add_zero]
    rfl
  obtain ⟨bq,hbq⟩ := exists_normal_quotient_basis D.toLinearMap EZ.toLinearEquiv hEZ realPairBasis
  refine ⟨bq,?_⟩
  intro i
  rw [hbq i]
  apply congrArg Submodule.Quotient.mk
  change EC.symm (L (0,realPairBasis i)) =
    EC.symm (coordinateNormalVector O T Q S a b C A B z.val i)
  apply congrArg EC.symm
  fin_cases i
  · change L (0,realPairBasis (0:Fin 2)) =
      coordinateNormalVector O T Q S a b C A B z.val (0:Fin 2)
    rw [realPairBasis_zero]
    change ((0:ℝ) • bv + 1 • Poincare4D.MixedCornerFrame.quarterTurn bv,
      (0:ℝ) • av + 0 • Poincare4D.MixedCornerFrame.quarterTurn av) =
      (Poincare4D.MixedCornerFrame.quarterTurn bv,0)
    simp
  · change L (0,realPairBasis (1:Fin 2)) =
      coordinateNormalVector O T Q S a b C A B z.val (1:Fin 2)
    rw [realPairBasis_one]
    change ((0:ℝ) • bv + 0 • Poincare4D.MixedCornerFrame.quarterTurn bv,
      (0:ℝ) • av + 1 • Poincare4D.MixedCornerFrame.quarterTurn av) =
      (0,Poincare4D.MixedCornerFrame.quarterTurn av)
    simp


/-- The SAME complete old coordinate patch gets its actual quotient frame from LOCAL velocities. -/
def actualPrescribedCornerNormalFrame_local {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    {ε : ℝ} (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    (hAv : ∀t∈Ioo (-2*ε) (2*ε),firstCoordinateVelocity O T Q S a b C A t≠0)
    (hBv : ∀t∈Ioo (-2*ε) (2*ε),secondCoordinateVelocity O T Q S a b C B t≠0) :
    ContinuousNormalFrameOn H (openSquare ε) where
  injective_derivative := prescribed_patch_mfderiv_injective_local O T Q S a b C A B hA hB H hH hAv hBv
  vector := actualNormalVector O T Q S a b C A B H hH
  continuous_vector := actualNormalVector_continuous O T Q S a b C A B hA hB H hH
  basis := fun z=>Classical.choose
    (exists_actual_normal_quotient_basis_local O T Q S a b C A B hA hB hAv hBv H hH z)
  basis_eq := fun z=>Classical.choose_spec
    (exists_actual_normal_quotient_basis_local O T Q S a b C A B hA hB hAv hBv H hH z)

end Poincare4D.RawIntervalCorner
