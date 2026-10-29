import FootProductJetCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalFootProduct
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionSelfPairs ActualImmersionNormalFrame ActualImmersedNormalThickening ActualNormalTransition
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S : Set ℂ} {F : FullDiskNormalFamily d S}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}
  (E : FullFootNormalData F e N center r coordRadius right)
  (I : FootCoordinateInverse E) (R : ProductTargetRoom E I)

theorem productChange_native_quotient (z : ℂ) (hz : z∈R.base) :
    ∃ (L : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (d z))
      (hTan : ∀ a : ℂ,L (a,0)=mfderiv IPlane JFour d z a),
      mfderiv (IPlane.prod IPlane) JFour F.H (z,0)=L.toContinuousLinearMap ∧
      (∀ w : ℂ,L (0,w)=frameColumn (fun i => F.frame i z) w) ∧
      ∀ w : ℂ,trueNormalQuotientEquiv
        (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour d z)
        (show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from L) hTan
        (Submodule.Quotient.mk (tangentTransport (productChange_ambient_zero E I R z hz)
          (mfderiv (IPlane.prod IPlane) JFour (F.H ∘ productChange E I) (z,0) (0,w))))=
        (E.normal ⟨z,R.base_subset hz⟩).symm (centerNormal E w) := by
  obtain ⟨b,hb,L,hL,hTan,hNorm⟩ := E.room.footTube.jet z (E.room.base_tube (R.base_subset hz))
  refine ⟨L,hTan,hL,hNorm,?_⟩
  intro w
  have hIn : (z,(0:ℂ))∈R.base ×ˢ ball (0:ℂ) R.radius := ⟨hz,mem_ball_self R.radius_pos⟩
  have hK := (product_native_smooth (productChange_smooth E I R)).contMDiffAt
    ((R.base_open.prod isOpen_ball).mem_nhds hIn)
  have hH := E.room.footTube.local_diffeomorph
    ⟨productChange E I (z,0),E.room.product_in_tube (productChange_maps E I R hIn)⟩
  have hc := mfderiv_comp (z,0) (hH.mdifferentiableAt (by simp)) (hK.mdifferentiableAt (by simp))
  have hc' : (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour (F.H ∘ productChange E I) (z,0))=
      (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv (IPlane.prod IPlane) JFour F.H (productChange E I (z,0))).comp
      (show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from
        mfderiv (IPlane.prod IPlane) (IPlane.prod IPlane) (productChange E I) (z,0)) := hc
  rw [productChange_zero E I R z hz,hL] at hc'
  have ht : (show EuclideanSpace ℝ (Fin 4) from
      tangentTransport (productChange_ambient_zero E I R z hz)
        (mfderiv (IPlane.prod IPlane) JFour (F.H ∘ productChange E I) (z,0) (0,w)))=
      (show EuclideanSpace ℝ (Fin 4) from
        mfderiv (IPlane.prod IPlane) JFour (F.H ∘ productChange E I) (z,0) (0,w)) :=
    ActualDoublePointNormalForm.transport_apply _ _
  change ((show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from L).symm
    (show EuclideanSpace ℝ (Fin 4) from tangentTransport (productChange_ambient_zero E I R z hz)
      (mfderiv (IPlane.prod IPlane) JFour (F.H ∘ productChange E I) (z,0) (0,w)))).2=_
  rw [ht]
  have hApply := congrArg (fun M : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) => M (0,w)) hc'
  change (show EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour (F.H ∘ productChange E I) (z,0) (0,w))=
      (show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from L)
      (mfderiv (IPlane.prod IPlane) (IPlane.prod IPlane) (productChange E I) (z,0) (0,w)) at hApply
  rw [hApply]
  exact (congrArg Prod.snd ((show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from L).symm_apply_apply
    (mfderiv (IPlane.prod IPlane) (IPlane.prod IPlane) (productChange E I) (z,0) (0,w)))).trans
    (productChange_native_normal E I R z hz w)

end Poincare4D.ActualOriginalFootProduct
