import FootLoopAgreementCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalPlumbingNormalLoop
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionSelfPairs ActualImmersionNormalFrame ActualImmersedNormalThickening ActualNormalTransition
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualIntegerFramingObstruction
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S R : Set ℂ} {U : Set X}
  {F : FullDiskNormalFamily d S} {T : SubcoreTube F R U}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}
  (A : AnnularOverlap F T e N center r coordRadius right)
  (D : AnnularNormalTransition center A) (hNative : NativeNormalComparison A D)
  (E : FullFootNormalData F e N center r coordRadius right)

include hNative in
/-- This is the native inverse chart, output swap and SAME original zero
transport; no abstract representative or successful quotient reading is assumed. -/
theorem native_inverse_loop_coefficient (u : Circle) :
    ∃ (L : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (d (annularCirclePoint A u).val))
      (hTan : ∀ a : ℂ,L (a,0)=mfderiv IPlane JFour d (annularCirclePoint A u).val a),
      mfderiv (IPlane.prod IPlane) JFour F.H ((annularCirclePoint A u).val,0)=L.toContinuousLinearMap ∧
      (∀ w : ℂ,L (0,w)=frameColumn (fun i => F.frame i (annularCirclePoint A u).val) w) ∧
      trueNormalQuotientEquiv
        (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour d (annularCirclePoint A u).val)
        (show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from L) hTan
        (Submodule.Quotient.mk (nativeChartNormalVector A u))=(selectedInverseLoop A D u).val := by
  let z := annularCirclePoint A u
  obtain ⟨L,hTan,hL,hNorm,hCoe⟩ := hNative z
  refine ⟨L,hTan,hL,hNorm,?_⟩
  have h := hCoe (nativeChartNormalVector A u)
  let h0 := T.zero z.val (A.annulus_base z.property)
  let C := actualChartDifferential e (F.H (z.val,0))
    (A.image_chart ⟨z.property,mem_ball_self A.normalRadius_pos⟩)
  have hInv (a b : X) (heq : a=b) (v : TangentSpace JFour a) :
      tangentTransport heq.symm (tangentTransport heq v)=v := by
    subst b; rfl
  have hBack : tangentTransport h0.symm (nativeChartNormalVector A u)=
      C.symm ((outputNormalization right).symm (0,1)) := by
    change tangentTransport h0.symm
      (tangentTransport h0 (C.symm ((outputNormalization right).symm (0,1))))=_
    exact hInv _ _ h0 _
  have hRay : outputNormalization right
      (mfderiv JFour ICoord e (F.H (z.val,0))
        (tangentTransport h0.symm (nativeChartNormalVector A u)))=(0,1) := by
    rw [hBack]
    change outputNormalization right (C (C.symm ((outputNormalization right).symm (0,1))))=(0,1)
    simp only [ContinuousLinearEquiv.apply_symm_apply]
  rw [hRay] at h
  apply (D.normal z).injective
  change D.normal z _=D.normal z ((D.normal z).symm 1)
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact h

/-- The exact integer is zero BECAUSE of the actual full-foot nonzero extension,
not an assumed vanishing obstruction; the original loop/argument are retained. -/
theorem footLoopCertificateTarget_holds : footLoopCertificateTarget := by
  intro X _ _ _ _ d S R U F T e N center r coordRadius right A D hNative E
  obtain ⟨W⟩ := integerLoopTarget_holds (selectedInverseLoop A D)
  have hNull := selectedInverseLoop_nullhomotopic A D E
  exact ⟨{
    agreement := full_foot_normal_agreement A D E
    loop := selectedInverseLoop A D
    loop_value := fun _ => rfl
    extension := fullFootInverseExtension E
    extension_value := fun _ => rfl
    boundary_value := fullFootInverseExtension_boundary A D E
    native_quotient := native_inverse_loop_coefficient A D hNative
    nullhomotopic := hNull
    winding := W
    winding_zero := W.null_iff.mp hNull }⟩

end Poincare4D.ActualOriginalPlumbingNormalLoop
#print axioms Poincare4D.ActualOriginalPlumbingNormalLoop.footLoopCertificateTarget_holds
