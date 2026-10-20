import WholeImageCornerStraightening

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts
open Poincare4D.NormalTubeParallelTransversality
open Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualTransverseSphereCornerChart
open Poincare4D.PrescribedLocalCornerPatch
open Poincare4D.PrescribedCornerImmersion
open Poincare4D.PrescribedCornerNormalFrame
open Poincare4D.CornerThickeningChart
open Poincare4D.WholeOpenCornerEmbedding

namespace Poincare4D.CornerChartFrameCoherence

def normalAxis (i : Fin 2) : D4 := (0,realPairBasis i)

@[simp] theorem normalAxis_zero : normalAxis 0=((0,0),(1,0)) := by
  simp [normalAxis]
  rfl

@[simp] theorem normalAxis_one : normalAxis 1=((0,0),(0,1)) := by
  simp [normalAxis]
  rfl

/-- The actual normed tangent vector at the actual center, retaining the
canonical normed-to-tangent-space identification. -/
def verticalTangent (z : ℝ×ℝ) (i : Fin 2) : TangentSpace 𝓘(ℝ,D4) (z,(0:ℝ×ℝ)) :=
  (NormedSpace.fromTangentSpace (𝕜:=ℝ) (z,(0:ℝ×ℝ))).symm (normalAxis i)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Transport a tangent vector only along an actual equality of base points. -/
def transportTangent {x y : X} (h : x=y) (v : TangentSpace (𝓡∂ 4) x) :
    TangentSpace (𝓡∂ 4) y := h ▸ v

@[simp] theorem transportTangent_eq {x y : X} (h : x=y)
    (v : TangentSpace (𝓡∂ 4) x) : transportTangent h v=v := by
  subst y
  rfl

variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- The exact fixed-center forward thickening formula produces the two
explicit inverse-chart normal derivatives. No arbitrary germ chart is used. -/
theorem fixed_center_inverse_normal_derivatives {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    {ε : ℝ} (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    (z : {z : ℝ×ℝ // z∈openSquare ε})
    (J : OpenPartialHomeomorph D4 (E2×E2))
    (hJF : (J : D4→E2×E2)=thickening
      (fun t : ℝ=>(C.chart (A t)).2) (fun t : ℝ=>(C.chart (B t)).1) z.val) :
    ∃hbase : (patchGermChart O T Q S a b C J).symm (z.val,0)=H z.val,
      ∀i : Fin 2,
        transportTangent hbase
          (mfderiv 𝓘(ℝ,D4) (𝓡∂ 4) (patchGermChart O T Q S a b C J).symm
            (z.val,0) (verticalTangent z.val i)) =
          actualNormalVector O T Q S a b C A B H hH z i := by
  let α := fun t : ℝ=>(C.chart (A t)).2
  let β := fun t : ℝ=>(C.chart (B t)).1
  have ha : DifferentiableAt ℝ α z.val.1 :=
    (chart_curve_differentiableAt O T Q S a b C A hA z.val.1
      (hH.curves_source z.val.1 z.property.1).1).snd
  have hb : DifferentiableAt ℝ β z.val.2 :=
    (chart_curve_differentiableAt O T Q S a b C B hB z.val.2
      (hH.curves_source z.val.2 z.property.2).2).fst
  have hdJ : HasFDerivAt (J : D4→E2×E2)
      (Poincare4D.MixedCornerFrame.mixedFrameMap
        (fderiv ℝ α z.val.1 1) (fderiv ℝ β z.val.2 1)).toContinuousLinearMap
      (z.val,0) := by
    rw [hJF]
    exact thickening_hasFDerivAt α β z.val ha hb
  have hcoord : J (z.val,0)=C.chart (H z.val) := by
    rw [hJF,thickening_zero]
    rw [hH.formula z.val]
    exact (C.chart.right_inv (hH.coordinates_target z.val z.property)).symm
  have hbase : (patchGermChart O T Q S a b C J).symm (z.val,0)=H z.val := by
    change C.chart.symm (J (z.val,0))=H z.val
    rw [hcoord,C.chart.left_inv (hH.image_source z.val z.property)]
  refine ⟨hbase,?_⟩
  intro i
  simp only [transportTangent_eq]
  have hv : fderiv ℝ (J : D4→E2×E2) (z.val,0) (normalAxis i)=
      coordinateNormalVector O T Q S a b C A B z.val i := by
    rw [hdJ.fderiv]
    fin_cases i
    · change Poincare4D.MixedCornerFrame.mixedFrameMap
        (fderiv ℝ α z.val.1 1) (fderiv ℝ β z.val.2 1)
          (0,realPairBasis (0:Fin 2)) = _
      rw [realPairBasis_zero]
      simp [Poincare4D.MixedCornerFrame.mixedFrameMap,coordinateNormalVector,
        secondCoordinateVelocity,α,β]
    · change Poincare4D.MixedCornerFrame.mixedFrameMap
        (fderiv ℝ α z.val.1 1) (fderiv ℝ β z.val.2 1)
          (0,realPairBasis (1:Fin 2)) = _
      rw [realPairBasis_one]
      simp [Poincare4D.MixedCornerFrame.mixedFrameMap,coordinateNormalVector,
        firstCoordinateVelocity,α,β]
  have htgt : J (z.val,0)∈C.chart.target := by
    rw [hcoord]
    exact C.chart.map_source (hH.image_source z.val z.property)
  have hc := ((C.inverse_smooth (J (z.val,0)) htgt).contMDiffAt
    (C.chart.open_target.mem_nhds htgt)).mdifferentiableAt (by simp)
  have hj : MDifferentiableAt 𝓘(ℝ,D4) 𝓘(ℝ,E2×E2) (J : D4→E2×E2) (z.val,0) :=
    hdJ.differentiableAt.mdifferentiableAt
  have hchain := mfderiv_comp (z.val,0) hc hj
  change mfderiv 𝓘(ℝ,D4) (𝓡∂ 4) (C.chart.symm∘(J : D4→E2×E2))
    (z.val,0) (verticalTangent z.val i) = _
  rw [hchain]
  change (mfderiv 𝓘(ℝ,E2×E2) (𝓡∂ 4) C.chart.symm (J (z.val,0)))
    (mfderiv 𝓘(ℝ,D4) 𝓘(ℝ,E2×E2) (J : D4→E2×E2) (z.val,0)
      (verticalTangent z.val i)) = _
  rw [mfderiv_eq_fderiv]
  change (mfderiv 𝓘(ℝ,E2×E2) (𝓡∂ 4) C.chart.symm (J (z.val,0)))
    ((NormedSpace.fromTangentSpace (J (z.val,0))).symm
      (fderiv ℝ (J : D4→E2×E2) (z.val,0) (normalAxis i))) = _
  rw [hv,hcoord]
  rfl

end Poincare4D.CornerChartFrameCoherence
