import NormalReadingDifferentials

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

/-- True coordinate representation of the ORIGINAL map's tube derivative,
using only actual source/target chart Jacobians at the SAME points. -/
def representedNormalDerivative (v : normalDomain O f hf) : E2→L[ℝ] E2×E2 :=
  representDerivative (chartTangentEquiv 𝓘(ℝ,E2) v).symm
    (chartTangentEquiv NormalProductModel (normalCoordinates O T f hf v))
    (mfderiv 𝓘(ℝ,E2) NormalProductModel (normalCoordinates O T f hf) v)

omit [IsManifold (𝓡∂ 4) ∞ X] in
theorem representedNormalDerivative_surjective_fst (v : normalDomain O f hf)
    (hreg : Surjective (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) (normalReading O T f hf) v)) :
    Surjective ((ContinuousLinearMap.fst ℝ E2 E2).comp (representedNormalDerivative O T f hf v)) := by
  have h := (normalReading_surjective_fst O T f hf v hreg).comp
    (chartTangentEquiv 𝓘(ℝ,E2) v).symm.surjective
  exact h

/-- Product chart Jacobians genuinely respect the actual original sphere
factor at the same (a,u), rather than an unrelated chosen 2-plane. -/
theorem product_chart_sphere_factor (a : NormalBall r) (u : CellBoundary 3) :
    (chartTangentEquiv NormalProductModel (a,u)).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ,E2) NormalProductModel (fun v : CellBoundary 3=>(a,v)) u)=
      (ContinuousLinearMap.inr ℝ E2 E2).comp (chartTangentEquiv 𝓘(ℝ,E2) u).toContinuousLinearMap := by
  rw [mfderiv_prod_right,chartTangentEquiv_eq_model,chartTangentEquiv_eq_model]
  apply ContinuousLinearMap.ext
  intro z
  rfl

/-- True tube Jacobian in actual preferred source and target coordinates. -/
def coordinateTubeDerivativeAt (w : NormalSphereProduct r) :
    (E2×E2)≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (chartTangentEquiv NormalProductModel w).symm.trans
    ((diffeomorphDerivative T w).trans
      ((openInclusionDerivative (I:=𝓡∂ 4) O (T w)).trans
        (chartTangentEquiv (𝓡∂ 4) (wholeTube O T w))))

theorem representedSliceDerivative (a : NormalBall r) (u : CellBoundary 3) :
    representDerivative (chartTangentEquiv 𝓘(ℝ,E2) u).symm
      (chartTangentEquiv (𝓡∂ 4) (normalSlice O T a u))
      (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) u)=
      (coordinateTubeDerivativeAt O T (a,u)).toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ E2 E2) := by
  apply ContinuousLinearMap.ext
  intro z
  have hc : (chartTangentEquiv NormalProductModel (a,u))
      (0,(chartTangentEquiv 𝓘(ℝ,E2) u).symm z)=(0,z) := by
    rw [chartTangentEquiv_eq_model,chartTangentEquiv_eq_model]
    rfl
  have hs : (chartTangentEquiv NormalProductModel (a,u)).symm (0,z)=
      (0,(chartTangentEquiv 𝓘(ℝ,E2) u).symm z) := by
    apply (chartTangentEquiv NormalProductModel (a,u)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hc.symm
  rw [normalSlice_derivative]
  change _=(chartTangentEquiv (𝓡∂ 4) (normalSlice O T a u))
    ((wholeTubeDerivativeAt O T (a,u)) ((chartTangentEquiv NormalProductModel (a,u)).symm (0,z)))
  rw [hs]
  rfl

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- A genuine meeting identifies the SAME actual product point, not merely
its normal coordinate. -/
theorem normalCoordinates_at_meeting (a : NormalBall r) (u : CellBoundary 3)
    (v : CellBoundary 3) (h : normalSlice O T a u=f v) :
    ∃hv : f v∈O,normalCoordinates O T f hf (⟨v,hv⟩ : normalDomain O f hf)=(a,u) := by
  have hv : f v∈O := h ▸ (T (a,u)).property
  refine ⟨hv,?_⟩
  have hl : normalLift O f hf (⟨v,hv⟩ : normalDomain O f hf)=T (a,u) := Subtype.ext h.symm
  change T.symm (normalLift O f hf ⟨v,hv⟩)=(a,u)
  rw [hl,T.symm_apply_apply]

end Poincare4D.NormalTubeParallelTransversality
