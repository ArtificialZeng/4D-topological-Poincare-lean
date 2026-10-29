import AnnularNormalBlockCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalAnnularNormalTransition
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionSelfPairs ActualImmersionNormalFrame ActualImmersedNormalThickening ActualNormalTransition
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S R : Set ℂ} {U : Set X}
  {F : FullDiskNormalFamily d S} {T : SubcoreTube F R U}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}
  (A : AnnularOverlap F T e N center r coordRadius right)

/-- The product/native-model tags are changed by their proved equalities,
not by changing a module provider or identifying varying ambient fibres. -/
lemma product_coordinate_mfderiv (f : ℂ × ℂ → ℂ × ℂ) (p : ℂ × ℂ) :
    (show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from mfderiv (IPlane.prod IPlane) ICoord f p)=fderiv ℝ f p := by
  have h : (show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from mfderiv ICoord ICoord f p)=fderiv ℝ f p := by
    rw [mfderiv_eq_fderiv]; rfl
  unfold ICoord at h
  nth_rw 1 [modelWithCornersSelf_prod] at h
  nth_rw 1 [←chartedSpaceSelf_prod] at h
  exact h

omit [T2Space X] in
lemma original_annular_native_chain (z : sourceAnnulus center r A.width) (p : ℂ × ℂ) :
    actualDerivative A z p=outputNormalization right
      (mfderiv JFour ICoord e (F.H (z.val,0))
        (mfderiv (IPlane.prod IPlane) JFour F.H (z.val,0) p)) := by
  have hIn : (z.val,(0:ℂ))∈sourceAnnulus center r A.width ×ˢ ball (0:ℂ) A.normalRadius :=
    ⟨z.property,mem_ball_self A.normalRadius_pos⟩
  have hTube := T.local_diffeomorph ⟨(z.val,0),A.product_in_tube hIn⟩
  have hChart := e.mdifferentiableAt (by simp) (A.image_chart hIn)
  have hChain := mfderiv_comp (z.val,0) hChart (hTube.mdifferentiableAt (by simp))
  have hU : DifferentiableAt ℝ (e ∘ F.H) (z.val,0) := by
    have h := ((outputNormalization right).symm.contDiff.comp_contDiffOn
      (actual_coordinate_smooth A)).contDiffAt
      ((isOpen_thickening.prod isOpen_ball).mem_nhds hIn)
    have heq : ((outputNormalization right).symm ∘ actualAnnularCoordinate right e F.H)=e ∘ F.H := by
      funext x; exact (outputNormalization right).symm_apply_apply _
    rw [heq] at h
    exact h.differentiableAt (by simp)
  have hσ := (outputNormalization right).toContinuousLinearMap.hasFDerivAt.comp (z.val,0) hU.hasFDerivAt
  have hEq : fderiv ℝ (actualAnnularCoordinate right e F.H) (z.val,0) =
      (outputNormalization right).toContinuousLinearMap.comp (fderiv ℝ (e ∘ F.H) (z.val,0)) := hσ.fderiv
  have hBase : (show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from
      mfderiv (IPlane.prod IPlane) ICoord (e ∘ F.H) (z.val,0))=
      (show EuclideanSpace ℝ (Fin 4) →L[ℝ] (ℂ × ℂ) from mfderiv JFour ICoord e (F.H (z.val,0))).comp
      (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv (IPlane.prod IPlane) JFour F.H (z.val,0)) := hChain
  rw [product_coordinate_mfderiv] at hBase
  change (actualDerivative A z).toContinuousLinearMap p=_
  rw [actualDerivative_eq,hEq,hBase]
  rfl

omit [T2Space X] in
lemma actual_normal_of_second (z : sourceAnnulus center r A.width) (p : ℂ × ℂ) :
    actualNormalBlock A z p.2=(actualDerivative A z p).2 := by
  have hp : p=(p.1,0)+(0,p.2) := by ext <;> simp
  have hsplit : actualDerivative A z p=(p.1,0)+actualDerivative A z (0,p.2) := by
    calc
      _=actualDerivative A z ((p.1,0)+(0,p.2)) := congrArg (actualDerivative A z) hp
      _=_ := by rw [map_add,actualDerivative_horizontal]
  calc
    actualNormalBlock A z p.2=(actualDerivative A z (0,p.2)).2 := actualNormalBlock_apply A z p.2
    _=((p.1,0)+actualDerivative A z (0,p.2)).2 := by simp
    _=(actualDerivative A z p).2 := congrArg Prod.snd hsplit.symm

/-- SAME complete native zero jet, actual native chain rule and original
quotient coordinates. No continuity of bare ambient tangent carriers is used. -/
theorem actual_native_normal_comparison :
    NativeNormalComparison A (actualAnnularNormalTransition A) := by
  intro z
  obtain ⟨b,hb,L,hL,hTan,hNorm⟩ := T.jet z.val (A.annulus_base z.property)
  refine ⟨L,hTan,hL,hNorm,?_⟩
  intro v
  have h := original_annular_native_chain A z (L.symm v)
  have hJet : mfderiv (IPlane.prod IPlane) JFour F.H (z.val,0) (L.symm v)=v := by
    rw [hL]; exact L.apply_symm_apply v
  rw [hJet] at h
  have hTransport : tangentTransport (T.zero z.val (A.annulus_base z.property)).symm v=v :=
    ActualDoublePointNormalForm.transport_apply _ v
  rw [hTransport]
  change actualNormalBlock A z (L.symm v).2=_
  rw [actual_normal_of_second A z (L.symm v),h]

theorem annularNativeNormalComparisonTarget_holds : annularNativeNormalComparisonTarget := by
  intro X _ _ _ _ d S R U F T e N center r coordRadius right A
  exact ⟨actualAnnularNormalTransition A,actual_native_normal_comparison A⟩

end Poincare4D.ActualOriginalAnnularNormalTransition
#print axioms Poincare4D.ActualOriginalAnnularNormalTransition.annularNativeNormalComparisonTarget_holds
