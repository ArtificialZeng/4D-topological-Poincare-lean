import NormalCoordinateChainRule

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NormalTubeParallelTransversality
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ActualMorseSphereNormalFraming TransverseSphereIntersections

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (f : CellBoundary 3→X) (hf : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ f)

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- Equality-certified transport has the expected effect on its model
representative ONLY after the actual base-point equality has been supplied. -/
theorem equalTangentFiber_apply_model {x y : X} (h : x=y)
    (z : TangentSpace (𝓡∂ 4) x) :
    (show EuclideanSpace ℝ (Fin 4) from equalTangentFiber (𝓡∂ 4) h z)=
      (show EuclideanSpace ℝ (Fin 4) from z) := by
  cases h
  rfl

/-- Equality-certified source-product tangent transport, never an unrelated
identification of two different physical product points. -/
theorem product_equalTangentFiber_apply_model {w z : NormalSphereProduct r} (h : w=z)
    (t : TangentSpace NormalProductModel w) :
    (show E2×E2 from equalTangentFiber NormalProductModel h t)=(show E2×E2 from t) := by
  cases h
  rfl

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- Exact actual df chain rule at a REAL meeting, including the actual source
open-inclusion derivative and equality-certified target tangent transport. -/
theorem tube_meeting_chain_rule (a : NormalBall r) (u : CellBoundary 3)
    (v : normalDomain O f hf) (h : normalSlice O T a u=f v.val)
    (hw : normalCoordinates O T f hf v=(a,u)) :
    (wholeTubeDerivativeAt O T (a,u)).toContinuousLinearMap.comp
      ((equalTangentFiber NormalProductModel hw).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ,E2) NormalProductModel (normalCoordinates O T f hf) v))=
      ((equalTangentFiber (𝓡∂ 4) h.symm).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) f v.val)).comp
          (openInclusionDerivative (I:=𝓘(ℝ,E2)) (normalDomain O f hf) v).toContinuousLinearMap := by
  have heq : wholeTube O T∘normalCoordinates O T f hf=
      f∘(Subtype.val : normalDomain O f hf→CellBoundary 3) :=
    funext (wholeTube_normalCoordinates O T f hf)
  have hc := mfderiv_comp v
    ((wholeTube_smooth O T).mdifferentiableAt (by simp))
    ((normalCoordinates_smooth O T f hf).mdifferentiableAt (by simp))
  rw [heq] at hc
  have hfval := mfderiv_comp v (hf.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I:=𝓘(ℝ,E2)) (U:=normalDomain O f hf) (n:=∞)).mdifferentiableAt (by simp))
  rw [hfval,hw,←wholeTubeDerivativeAt_eq O T (a,u)] at hc
  apply ContinuousLinearMap.ext
  intro z
  have hz := (DFunLike.congr_fun hc z).symm
  change (wholeTubeDerivativeAt O T (a,u))
    (equalTangentFiber NormalProductModel hw
      (mfderiv 𝓘(ℝ,E2) NormalProductModel (normalCoordinates O T f hf) v z))=
    equalTangentFiber (𝓡∂ 4) h.symm
      (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) f v.val
        (openInclusionDerivative (I:=𝓘(ℝ,E2)) (normalDomain O f hf) v z))
  have hsource := congrArg (wholeTubeDerivativeAt O T (a,u))
    (product_equalTangentFiber_apply_model hw
      (mfderiv 𝓘(ℝ,E2) NormalProductModel (normalCoordinates O T f hf) v z))
  exact hsource.trans (hz.trans (equalTangentFiber_apply_model h.symm _).symm)

/-- The true charted derivative of f, restricted from the same original S2.
The source factor is a real composition of three actual derivative equivalences. -/
def restrictedSourceEquiv (v : normalDomain O f hf) :
    E2≃L[ℝ] TangentSpace 𝓘(ℝ,E2) v.val :=
  (chartTangentEquiv 𝓘(ℝ,E2) v).symm.trans
    (openInclusionDerivative (I:=𝓘(ℝ,E2)) (normalDomain O f hf) v)

/-- Tube coordinate chain rule in the actual common preferred target chart. -/
theorem represented_meeting_chain_rule (a : NormalBall r) (u : CellBoundary 3)
    (v : normalDomain O f hf) (h : normalSlice O T a u=f v.val)
    (hw : normalCoordinates O T f hf v=(a,u)) :
    (coordinateTubeDerivativeAt O T (a,u)).toContinuousLinearMap.comp
      (representedNormalDerivative O T f hf v)=
      representDerivative (restrictedSourceEquiv O f hf v)
        (chartTangentEquiv (𝓡∂ 4) (normalSlice O T a u))
        ((equalTangentFiber (𝓡∂ 4) h.symm).toContinuousLinearMap.comp
          (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) f v.val)) := by
  apply ContinuousLinearMap.ext
  intro z
  have hchain := DFunLike.congr_fun (tube_meeting_chain_rule O T f hf a u v h hw)
    ((chartTangentEquiv 𝓘(ℝ,E2) v).symm z)
  have hcancel (z' : TangentSpace NormalProductModel (normalCoordinates O T f hf v)) :
      (chartTangentEquiv NormalProductModel (a,u)).symm
        ((chartTangentEquiv NormalProductModel (normalCoordinates O T f hf v)) z')=
      equalTangentFiber NormalProductModel hw z' := by
    apply (chartTangentEquiv NormalProductModel (a,u)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (congrArg (fun C=>C z') (equalTangentFiber_chart NormalProductModel hw)).symm
  unfold representedNormalDerivative
  change (chartTangentEquiv (𝓡∂ 4) (normalSlice O T a u))
    ((wholeTubeDerivativeAt O T (a,u))
      ((chartTangentEquiv NormalProductModel (a,u)).symm
        ((chartTangentEquiv NormalProductModel (normalCoordinates O T f hf v))
          (mfderiv 𝓘(ℝ,E2) NormalProductModel (normalCoordinates O T f hf) v
            ((chartTangentEquiv 𝓘(ℝ,E2) v).symm z)))))=_
  rw [hcancel]
  exact congrArg (chartTangentEquiv (𝓡∂ 4) (normalSlice O T a u)) hchain

end Poincare4D.NormalTubeParallelTransversality
