import ParallelSliceDifferentials

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NormalTubeParallelTransversality
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ActualMorseSphereNormalFraming TransverseSphereIntersections

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (f : CellBoundary 3→X) (hf : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ f)

/-- The original map in the actual complete normal-product coordinates. -/
def normalCoordinates (v : normalDomain O f hf) : NormalSphereProduct r :=
  T.symm (normalLift O f hf v)

theorem normalCoordinates_smooth :
    ContMDiff 𝓘(ℝ,E2) NormalProductModel ∞ (normalCoordinates O T f hf) :=
  T.symm.contMDiff.comp (normalLift_smooth O f hf)

theorem wholeTube_normalCoordinates (v : normalDomain O f hf) :
    wholeTube O T (normalCoordinates O T f hf v)=f v.val :=
  congrArg Subtype.val (T.apply_symm_apply (normalLift O f hf v))

/-- Genuine normal-coordinate inclusion derivative at the SAME point.
Its source is the actual ball tangent, represented by its chosen E2 model. -/
def normalBallValueDerivative (a : NormalBall r) : E2≃L[ℝ] E2 := by
  let a' : normalBallOpen r := a
  letI : TopologicalSpace (TangentSpace 𝓘(ℝ,E2) a') := inferInstance
  let D : TangentSpace 𝓘(ℝ,E2) a' ≃L[ℝ] TangentSpace 𝓘(ℝ,E2) a'.val :=
    openInclusionDerivative (I:=𝓘(ℝ,E2)) (M:=E2) (normalBallOpen r) a'
  let N : TangentSpace 𝓘(ℝ,E2) a'.val ≃L[ℝ] E2 :=
    NormedSpace.fromTangentSpace (𝕜:=ℝ) a'.val
  let C : TangentSpace 𝓘(ℝ,E2) a' ≃L[ℝ] E2 := chartTangentEquiv 𝓘(ℝ,E2) a'
  exact C.symm.trans (D.trans N)

set_option backward.isDefEq.respectTransparency false in
/-- Exact chain rule for the actual normal reading, retaining the genuine
ball-inclusion derivative instead of assuming an arbitrary model identity. -/
theorem normalReading_derivative (v : normalDomain O f hf) :
    (NormedSpace.fromTangentSpace (𝕜:=ℝ) (normalReading O T f hf v)).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) (normalReading O T f hf) v)=
      (normalBallValueDerivative (normalCoordinates O T f hf v).1).toContinuousLinearMap.comp
        ((ContinuousLinearMap.fst ℝ E2 E2).comp
          ((chartTangentEquiv NormalProductModel (normalCoordinates O T f hf v)).toContinuousLinearMap.comp
          (mfderiv 𝓘(ℝ,E2) NormalProductModel (normalCoordinates O T f hf) v))) := by
  have hcoords := normalCoordinates_smooth O T f hf
  have hfst := mfderiv_comp v
    (mdifferentiableAt_fst (I:=𝓘(ℝ,E2)) (I':=𝓘(ℝ,E2)))
    (hcoords.mdifferentiableAt (by simp))
  rw [mfderiv_fst] at hfst
  have hc := mfderiv_comp v
    ((normalBall_val_smooth r).mdifferentiableAt (by simp))
    ((contMDiff_fst.comp hcoords).mdifferentiableAt (by simp))
  rw [hfst] at hc
  have hN : (Subtype.val ∘ Prod.fst ∘ normalCoordinates O T f hf)=normalReading O T f hf := rfl
  rw [hN] at hc
  have hprod : (ContinuousLinearMap.fst ℝ E2 E2).comp
      (chartTangentEquiv NormalProductModel (normalCoordinates O T f hf v)).toContinuousLinearMap=
      (chartTangentEquiv 𝓘(ℝ,E2) (normalCoordinates O T f hf v).1).toContinuousLinearMap.comp
        (mfderiv NormalProductModel 𝓘(ℝ,E2) Prod.fst (normalCoordinates O T f hf v)) := by
    rw [mfderiv_fst,chartTangentEquiv_eq_model,chartTangentEquiv_eq_model]
    apply ContinuousLinearMap.ext
    intro z
    rfl
  apply ContinuousLinearMap.ext
  intro z
  have hpoint := congrArg (NormedSpace.fromTangentSpace (𝕜:=ℝ) (normalReading O T f hf v))
    (DFunLike.congr_fun hc z)
  change _=(normalBallValueDerivative (normalCoordinates O T f hf v).1)
    (((ContinuousLinearMap.fst ℝ E2 E2).comp
      (chartTangentEquiv NormalProductModel (normalCoordinates O T f hf v)).toContinuousLinearMap)
        (mfderiv 𝓘(ℝ,E2) NormalProductModel (normalCoordinates O T f hf) v z))
  rw [hprod]
  dsimp only [normalBallValueDerivative,ContinuousLinearEquiv.trans_apply]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe]
  rw [ContinuousLinearEquiv.symm_apply_apply]
  convert hpoint using 1
  rw [openInclusionDerivative_apply,mfderiv_fst]
  rfl

/-- Actual Sard regularity supplies surjectivity of the ACTUAL first normal
projection of df in its true tube coordinates. No target rank is assumed. -/
theorem normalReading_surjective_fst (v : normalDomain O f hf)
    (hreg : Surjective (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) (normalReading O T f hf) v)) :
    Surjective ((ContinuousLinearMap.fst ℝ E2 E2).comp
      ((chartTangentEquiv NormalProductModel (normalCoordinates O T f hf v)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ,E2) NormalProductModel (normalCoordinates O T f hf) v))) := by
  let A := normalBallValueDerivative (normalCoordinates O T f hf v).1
  have hs : Surjective (A.toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ E2 E2).comp
        ((chartTangentEquiv NormalProductModel (normalCoordinates O T f hf v)).toContinuousLinearMap.comp
          (mfderiv 𝓘(ℝ,E2) NormalProductModel (normalCoordinates O T f hf) v)))) := by
    rw [←normalReading_derivative O T f hf v]
    exact (NormedSpace.fromTangentSpace (𝕜:=ℝ) (normalReading O T f hf v)).surjective.comp hreg
  intro y
  obtain ⟨z,hz⟩ := hs (A y)
  exact ⟨z,A.injective hz⟩

end Poincare4D.NormalTubeParallelTransversality
