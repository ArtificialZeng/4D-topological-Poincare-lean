import ClearedSourceChartTangentCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualClearedSourceChartTangent
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality
open ManifoldRelativeImmersion ActualNativeStartData ActualNativeRoundPositionProducer
open ActualOpenEdgeWhitney
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- A genuine open region around any given collection of actual source
germs. The region is the INTERIOR of the equality set inside c.target;
its common smoothness comes from equality with the original smooth map,
not from an inference that pointwise C-infinity regularity is open. -/
theorem exists_open_smooth_source_germ_region
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {r : ℝ} (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O) (a : NormalBall r)
    (c : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞)
    (cleared : C(CellBoundary 3,X)) (K : Set ℂ)
    (hK : K ⊆ c.target)
    (hgerm : ∀ z ∈ K, cleared =ᶠ[𝓝 (c.symm z)] originalSphereMap O T a) :
    ∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧ U ⊆ c.target ∧
      EqOn (cleared ∘ c.symm) (originalSphereMap O T a ∘ c.symm) U ∧
      ContMDiffOn IPlane JFour ∞ (cleared ∘ c.symm) U := by
  let U := interior (c.target ∩
    {z : ℂ | cleared (c.symm z) = originalSphereMap O T a (c.symm z)})
  have hsub : U ⊆ c.target := fun z hz => (interior_subset hz).1
  have heq : EqOn (cleared ∘ c.symm) (originalSphereMap O T a ∘ c.symm) U :=
    fun z hz => (interior_subset hz).2
  refine ⟨U, isOpen_interior, ?_, hsub, heq, ?_⟩
  · intro z hz
    have hc : ContMDiffAt IPlane sphereComplexModel ∞ c.symm z :=
      c.symm.contMDiffOn_toFun.contMDiffAt (c.open_target.mem_nhds (hK hz))
    have hh : (cleared ∘ c.symm) =ᶠ[𝓝 z] (originalSphereMap O T a ∘ c.symm) :=
      (hgerm z hz).comp_tendsto hc.continuousAt
    exact mem_interior_iff_mem_nhds.mpr (inter_mem (c.open_target.mem_nhds (hK hz)) hh)
  · have hs : ContMDiffOn IPlane JFour ∞ (originalSphereMap O T a ∘ c.symm) c.target :=
      (originalSphereMap_smooth O T a).comp_contMDiffOn c.symm.contMDiffOn_toFun
    exact (hs.mono hsub).congr heq

end Poincare4D.ActualClearedSourceChartTangent
