import ActualTubeAmbientDynamics
import FiniteTransverseParallelSlices

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualTubeParallelAmbientIsotopy
open ActualSmoothMorseNormalProducts NormalTubeParallelTransversality
  DifferentialGeometry.Topology ActualMorseSphereNormalFraming TransverseSphereIntersections
  OriginalSmoothSphereTubes

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [T2Space X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (hr : 0<r)

/-- The actual ambient endpoint realizes the ENTIRE new parallel sphere. -/
theorem actualTubeAmbientDiffeomorph_one_zero (a : NormalBall r) (ha : ‖a.val‖<r/4)
    (u : CellBoundary 3) :
    actualTubeAmbientDiffeomorph O T hr a.val 1 (tubeZeroSphere hr O T u)=
      normalSlice O T a u := by
  simpa only [one_smul,tubeZeroSphere,ActualMorseSphereNormalFraming.wholeTube,
    zeroNormal,normalSlice,NormalTubeParallelTransversality.wholeTube] using actualTubeAmbientDiffeomorph_zero_section
    O T hr a.val ha 1 ⟨by norm_num,by norm_num⟩ u

variable [IsManifold (𝓡∂ 4) ∞ X]
  {ι : Type} [Fintype ι] (f : ι→CellBoundary 3→X)
  (hf : ∀i,ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (f i))

include hf in
/-- One actual compactly supported ambient isotopy realizes one arbitrary-small
parallel sphere transverse to every original member of the finite family.
The external finite-family Sard producer is consumed, not duplicated. -/
theorem exists_actual_ambient_finite_transverse_parallel_slice
    (Cf : ∀i,ContinuousNormalFrame (f i)) {ε : ℝ} (hε : 0<ε) :
    ∃a : NormalBall r, ‖a.val‖<ε ∧ ‖a.val‖<r/4 ∧
      (∀u,actualTubeAmbientDiffeomorph O T hr a.val 1 (tubeZeroSphere hr O T u)=normalSlice O T a u) ∧
      (∀i u v (h : normalSlice O T a u=f i v),
        MeetTransverseAt (normalSlice O T a) (f i) u v h) ∧
      (∀i,{q : CellBoundary 3×CellBoundary 3 | normalSlice O T a q.1=f i q.2}.Finite) ∧
      (∀i,(range (normalSlice O T a)∩range (f i)).Finite) := by
  obtain ⟨a,ha,htrans,hparam,hpoints⟩ :=
    exists_small_common_finite_transverse_parallel_slice O T f hf hr Cf
      (lt_min hε (by linarith : 0<r/4))
  have haε := ha.trans_le (min_le_left ε (r/4))
  have har := ha.trans_le (min_le_right ε (r/4))
  exact ⟨a,haε,har,actualTubeAmbientDiffeomorph_one_zero O T hr a har,htrans,hparam,hpoints⟩

end Poincare4D.ActualTubeParallelAmbientIsotopy
