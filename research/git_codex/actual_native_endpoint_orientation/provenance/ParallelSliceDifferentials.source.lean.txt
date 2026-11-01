import SmallNormalRegularValues

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NormalTubeParallelTransversality
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ActualMorseSphereNormalFraming

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)

/-- Actual derivative of the same whole tube at ANY true normal point.
This is not a chosen trivialization of unrelated physical tangent fibers. -/
def wholeTubeDerivativeAt (w : NormalSphereProduct r) :
    (E2×E2)≃L[ℝ] TangentSpace (𝓡∂ 4) (wholeTube O T w) :=
  (diffeomorphDerivative T w).trans (openInclusionDerivative (I:=𝓡∂ 4) O (T w))

omit [IsManifold (𝓡∂ 4) ∞ X] in
theorem wholeTube_smooth : ContMDiff NormalProductModel (𝓡∂ 4) ∞ (wholeTube O T) :=
  (contMDiff_subtype_val (I:=𝓡∂ 4) (U:=O)).comp T.contMDiff

omit [IsManifold (𝓡∂ 4) ∞ X] in
theorem wholeTubeDerivativeAt_eq (w : NormalSphereProduct r) :
    (wholeTubeDerivativeAt O T w).toContinuousLinearMap=
      mfderiv NormalProductModel (𝓡∂ 4) (wholeTube O T) w := by
  exact (mfderiv_comp w
    ((contMDiff_subtype_val (I:=𝓡∂ 4) (U:=O) (n:=∞)).mdifferentiableAt (by simp))
    (T.contMDiff.mdifferentiableAt (by simp))).symm

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- Actual derivative of the SAME parallel slice is dT(0,v), with the normal
coordinate a retained exactly. -/
theorem normalSlice_derivative (a : NormalBall r) (u : CellBoundary 3) :
    mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) u=
      tangentPart (wholeTubeDerivativeAt O T (a,u)) := by
  have hc := mfderiv_comp u
    ((wholeTube_smooth O T).mdifferentiableAt (by simp))
    ((contMDiff_const.prodMk contMDiff_id :
      ContMDiff 𝓘(ℝ,E2) NormalProductModel ∞ (fun v : CellBoundary 3=>(a,v))).mdifferentiableAt (by simp))
  change mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) u=_ at hc
  have hz : mfderiv 𝓘(ℝ,E2) NormalProductModel (fun v : CellBoundary 3=>(a,v)) u=
      ContinuousLinearMap.inr ℝ E2 E2 := mfderiv_prod_right
  change (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) u : E2→L[ℝ] EuclideanSpace ℝ (Fin 4))=
    (mfderiv NormalProductModel (𝓡∂ 4) (wholeTube O T) (a,u) : (E2×E2)→L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
      (mfderiv 𝓘(ℝ,E2) NormalProductModel (fun v : CellBoundary 3=>(a,v)) u : E2→L[ℝ] E2×E2) at hc
  rw [hz] at hc
  apply ContinuousLinearMap.ext
  intro v
  exact (congrArg (fun L : E2→L[ℝ] EuclideanSpace ℝ (Fin 4)=>L v) hc).trans
    (congrArg (fun L : (E2×E2)→L[ℝ] EuclideanSpace ℝ (Fin 4)=>L (0,v))
      (wholeTubeDerivativeAt_eq O T (a,u))).symm

omit [IsManifold (𝓡∂ 4) ∞ X] in
theorem normalSlice_derivative_injective (a : NormalBall r) (u : CellBoundary 3) :
    Injective (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) u) := by
  rw [normalSlice_derivative]
  exact tangentPart_injective (wholeTubeDerivativeAt O T (a,u))

end Poincare4D.NormalTubeParallelTransversality
