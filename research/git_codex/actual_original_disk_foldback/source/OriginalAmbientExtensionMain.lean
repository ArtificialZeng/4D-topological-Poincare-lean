import OriginalAmbientExtensionTarget
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalDiskFoldback
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane JFour)

theorem originalAmbientExtensionTarget_holds : originalAmbientExtensionTarget := by
  intro T w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,hF,hglue,hrange,hconst⟩ := originalDiskExtensionTarget_holds T w
  refine ⟨F,hF,hglue,hrange,hconst,?_,?_⟩
  · intro z
    exact lIsInteriorPoint (ieFamily T (T.children 1 w).1) (F z)
  · intro z hz
    have hn : 2*((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)) < ‖z‖ :=
      lt_of_not_ge (fun h => hz (mem_closedBall_zero_iff.mpr h))
    have he : F =ᶠ[𝓝 z] (fun _ => F 0) := by
      filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hn] with y hy
      exact hconst y hy.le
    exact contMDiffAt_const.congr_of_eventuallyEq he

theorem originalAmbientExtension_raw :
  ∀ (T : LevelTree) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    ∃ F : ℂ → ieSet T (T.children 1 w).1, Continuous F ∧
      (∀ z, F (originalDiskGluing T w z) = truncC3Map T w z) ∧
      range F = range (truncC3Map T w) ∧
      (∀ z : ℂ, 2*R ≤ ‖z‖ → F z = F 0) ∧
      (∀ z : ℂ, JFour.IsInteriorPoint (F z)) ∧
      ∀ z : ℂ, z ∉ closedBall 0 (2*R) → ContMDiffAt IPlane JFour ∞ F z :=
  originalAmbientExtensionTarget_holds
end Poincare4D.ActualOriginalDiskFoldback
#print axioms Poincare4D.ActualOriginalDiskFoldback.originalAmbientExtensionTarget_holds
#print axioms Poincare4D.ActualOriginalDiskFoldback.originalAmbientExtension_raw
