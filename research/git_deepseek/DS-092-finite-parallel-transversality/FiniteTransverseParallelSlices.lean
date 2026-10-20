import FiniteNormalReadingRegularValues
import TransverseParallelSlices

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NormalTubeParallelTransversality
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ActualMorseSphereNormalFraming TransverseSphereIntersections OriginalSmoothSphereTubes

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  {iota : Type} [Fintype iota]
  (f : iota → CellBoundary 3 → X)
  (hf : ∀ i, ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (f i))

variable [T2Space X]

include hf in
/-- One actual parallel belt sphere in the ORIGINAL old tube, transverse to
EVERY original map of a finite family at every actual meeting, with finiteness
of both the literal parameter meeting set and the literal common point
intersection for each map. The same a is produced by finite-union Sard
regularity; the per-map finite consumers use the slice's genuinely constructed
frame and the original map's actual existing frame. No ambient isotopy,
framing extension, family-wide regular level, or transversality certificate is
claimed. -/
theorem exists_small_common_finite_transverse_parallel_slice (hr : 0<r)
    (Cf : ∀ i, ContinuousNormalFrame (f i)) {ε : ℝ} (hε : 0<ε) :
    ∃a : NormalBall r, ‖a.val‖<ε ∧
      (∀ i u v (h : normalSlice O T a u=f i v),
        MeetTransverseAt (normalSlice O T a) (f i) u v h) ∧
      (∀ i, {q : CellBoundary 3×CellBoundary 3 |
        normalSlice O T a q.1=f i q.2}.Finite) ∧
      (∀ i, (range (normalSlice O T a)∩range (f i)).Finite) := by
  obtain ⟨a,ha,hreg⟩ :=
    exists_small_common_regular_normal_value hr O T f hf hε
  have htrans : ∀ i u v (h : normalSlice O T a u=f i v),
      MeetTransverseAt (normalSlice O T a) (f i) u v h :=
    fun i u v h =>
      parallel_slice_transverse_of_regular_value O T (f i) (hf i) a (hreg i) u v h
  refine ⟨a,ha,htrans,?_,?_⟩
  · intro i
    exact finite_transverse_parameter_meetings _ _
      (normalSlice_smooth O T a) (hf i) (normalSlice_closedEmbedding O T a)
      (parallelSliceFrame O T a) (Cf i) (htrans i)
  · intro i
    exact finite_transverse_sphere_intersection _ _
      (normalSlice_smooth O T a) (hf i) (normalSlice_closedEmbedding O T a)
      (parallelSliceFrame O T a) (Cf i) (htrans i)

end Poincare4D.NormalTubeParallelTransversality
