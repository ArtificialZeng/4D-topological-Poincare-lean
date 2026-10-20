import SeparatedTubeSupports
import FiniteTransverseParallelSlices

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.SimultaneousFiniteAmbientTransversality
open ActualTubeParallelAmbientIsotopy ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
  NormalTubeParallelTransversality ActualMorseSphereNormalFraming TransverseSphereIntersections
  OriginalSmoothSphereTubes

variable {ι κ X : Type} [Fintype ι] [Fintype κ] [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] [T2Space X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable (r : ι→ℝ) (hr : ∀i,0<r i) (O : ι→Opens X)
  (T : ∀i,NormalSphereProduct (r i) ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O i)
  (C : Set X) (f : κ→CellBoundary 3→X) (ε : ι→ℝ)

/-- Actual finite choices and support geometry, selected internally by the
original-data terminal. No ambient maps or desired supports are stored. -/
structure FiniteParallelData where
  supports : SeparatedTubeSupports r O T C
  normal : ∀i,NormalBall (r i)
  small_user : ∀i,‖(normal i).val‖<ε i
  small_support : ∀i,‖(normal i).val‖<supports.radius i/4
  transverse : ∀i j u v (h : normalSlice (O i) (T i) (normal i) u=f j v),
    MeetTransverseAt (normalSlice (O i) (T i) (normal i)) (f j) u v h
  finite_parameter : ∀i j,{q : CellBoundary 3×CellBoundary 3 |
    normalSlice (O i) (T i) (normal i) q.1=f j q.2}.Finite
  finite_points : ∀i j,(range (normalSlice (O i) (T i) (normal i))∩range (f j)).Finite

/-- True original zero-section separation supplies actual small supports;
DS092 supplies one simultaneous normal value for every original f_j per tube. -/
theorem exists_finiteParallelData
    (hpair : Pairwise (fun i j=>Disjoint (range (tubeZeroSphere (hr i) (O i) (T i)))
      (range (tubeZeroSphere (hr j) (O j) (T j)))))
    (hC : IsClosed C) (hzero : ∀i u,tubeZeroSphere (hr i) (O i) (T i) u∉C)
    (hε : ∀i,0<ε i) (hf : ∀j,ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (f j))
    (Cf : ∀j,ContinuousNormalFrame (f j)) : Nonempty (FiniteParallelData r O T C f ε) := by
  obtain ⟨S⟩ := exists_separatedTubeSupports r hr O T C hpair hC hzero
  have hh (i : ι) := exists_small_common_finite_transverse_parallel_slice
    (O i) (T i) f hf (hr i) Cf
      (lt_min (hε i) (by linarith [S.positive i] : 0<S.radius i/4))
  choose a ha htrans hparam hpoints using hh
  exact ⟨⟨S,a,fun i=>(ha i).trans_le (min_le_left _ _),
    fun i=>(ha i).trans_le (min_le_right _ _),htrans,hparam,hpoints⟩⟩

end Poincare4D.SimultaneousFiniteAmbientTransversality
