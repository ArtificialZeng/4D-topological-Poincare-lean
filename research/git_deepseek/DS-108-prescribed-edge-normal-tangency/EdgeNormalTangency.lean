import ActualTwoTubeCornerNormalFrame
import CornerSphereTangency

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
open Poincare4D.CornerSphereTangency

namespace Poincare4D.PrescribedEdgeNormalTangency

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X)
  (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Transporting an actual inverse-chart normal back along an actual basepoint
equality is the inverse-chart normal computed at the source basepoint.  The
genuine equality is eliminated; differing tangent fibers are never identified. -/
theorem eqRec_chartNormedDerivative_symm {p : X}
    (C : ActualCornerChart O T Q S a b p)
    {x y : X} (h : x = y)
    (hx : x ∈ C.chart.source) (hy : y ∈ C.chart.source) (w : E2×E2) :
    h.symm ▸ (chartNormedDerivative O T Q S a b C y hy).symm w =
      (chartNormedDerivative O T Q S a b C x hx).symm w := by
  cases h
  rw [Subsingleton.elim hy hx]

/-- Dependent equality elimination: an equality after transporting the right
hand side back gives the transported equality. -/
theorem eqRec_of_eq_symm_rec {α : Type*} {P : α → Type*} {x y : α}
    (h : x = y) {u : P x} {v : P y} (e : u = h.symm ▸ v) : h ▸ u = v := by
  cases h
  exact e

/-- FOR THE ORIGINAL FIRST SPHERE.  At every actual point of the first edge of
the whole original open square, the frame's index-`1` normal vector is the
actual chart derivative of the ORIGINAL first normal slice at an original
boundary point, through that original boundary point's genuine basepoint
equality. -/
theorem actualNormalVector_first_edge_tangent {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    {ε : ℝ} (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    (z : {z : ℝ×ℝ // z∈openSquare ε}) (hz : z.val.2 = 0) :
    ∃u : CellBoundary 3, ∃hu : normalSlice O T a u = H z.val,
      ∃w : TangentSpace 𝓘(ℝ,E2) u,
        (hu ▸ (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) u w)) =
          actualNormalVector O T Q S a b C A B H hH z (1 : Fin 2) := by
  have hmem : H z.val ∈ range (normalSlice O T a) :=
    (hH.first_sphere_iff z.val z.property).2 hz
  obtain ⟨u, hu⟩ := hmem
  have hy : H z.val ∈ C.chart.source := hH.image_source z.val z.property
  have hx : normalSlice O T a u ∈ C.chart.source := hu ▸ hy
  let ξ : E2 := Poincare4D.MixedCornerFrame.quarterTurn
    (firstCoordinateVelocity O T Q S a b C A z.val.1)
  have hmemD := chart_first_inverse_vector_mem_slice_range O T Q S a b C u hx ξ
  dsimp only at hmemD
  obtain ⟨w, hw⟩ := hmemD
  change (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) u) w =
    ((actual_chart_mdifferentiable O T Q S a b C).mfderiv hx).symm
      ((0 : E2), ξ) at hw
  refine ⟨u, hu, w, ?_⟩
  apply eqRec_of_eq_symm_rec hu
  rw [hw]
  rw [show actualNormalVector O T Q S a b C A B H hH z (1 : Fin 2) =
      (chartNormedDerivative O T Q S a b C (H z.val) hy).symm
        ((0 : E2), ξ) by
    have hi : (1 : Fin 2) ≠ 0 := by decide
    simp [actualNormalVector, inverseChartVector, coordinateNormalVector, hi, ξ]]
  rw [eqRec_chartNormedDerivative_symm O T Q S a b C hu hx hy ((0 : E2), ξ)]
  rfl

/-- FOR THE ORIGINAL SECOND SPHERE.  At every actual point of the second edge
of the whole original open square, the frame's index-`0` normal vector is the
actual chart derivative of the ORIGINAL second normal slice at an original
boundary point, through that original boundary point's genuine basepoint
equality. -/
theorem actualNormalVector_second_edge_tangent {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    {ε : ℝ} (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    (z : {z : ℝ×ℝ // z∈openSquare ε}) (hz : z.val.1 = 0) :
    ∃u : CellBoundary 3, ∃hu : normalSlice Q S b u = H z.val,
      ∃w : TangentSpace 𝓘(ℝ,E2) u,
        (hu ▸ (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice Q S b) u w)) =
          actualNormalVector O T Q S a b C A B H hH z (0 : Fin 2) := by
  have hmem : H z.val ∈ range (normalSlice Q S b) :=
    (hH.second_sphere_iff z.val z.property).2 hz
  obtain ⟨u, hu⟩ := hmem
  have hy : H z.val ∈ C.chart.source := hH.image_source z.val z.property
  have hx : normalSlice Q S b u ∈ C.chart.source := hu ▸ hy
  let ξ : E2 := Poincare4D.MixedCornerFrame.quarterTurn
    (secondCoordinateVelocity O T Q S a b C B z.val.2)
  have hmemD := chart_second_inverse_vector_mem_slice_range O T Q S a b C u hx ξ
  dsimp only at hmemD
  obtain ⟨w, hw⟩ := hmemD
  change (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice Q S b) u) w =
    ((actual_chart_mdifferentiable O T Q S a b C).mfderiv hx).symm
      (ξ, (0 : E2)) at hw
  refine ⟨u, hu, w, ?_⟩
  apply eqRec_of_eq_symm_rec hu
  rw [hw]
  rw [show actualNormalVector O T Q S a b C A B H hH z (0 : Fin 2) =
      (chartNormedDerivative O T Q S a b C (H z.val) hy).symm
        (ξ, (0 : E2)) by
    simp [actualNormalVector, inverseChartVector, coordinateNormalVector, ξ]]
  rw [eqRec_chartNormedDerivative_symm O T Q S a b C hu hx hy (ξ, (0 : E2))]
  rfl

end Poincare4D.PrescribedEdgeNormalTangency
