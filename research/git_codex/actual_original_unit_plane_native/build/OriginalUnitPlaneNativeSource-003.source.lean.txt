import OriginalUnitPlaneNativeTarget
import OriginalSourceCollarCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalUnitPlaneNative
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ManifoldRelativeImmersion (IPlane)
open ActualSmoothMorseNormalProducts (E2)
open ActualOriginalC3TransverseAssembly ActualThirdCoreTrack ActualPhaseLiftCompression

/-- Actual retained collar germ supplies genuine source differentiability. -/
theorem original_unit_source_mdiff
    (T : LevelTree) (w : Vertex T 2)
    (ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w))
    (hψsrc : (1/8,7/36)∈ψ.source)
    (hψform : ∀ x∈ψ.source,0<x.1 ∧ x.1<1/4 ∧ 1/8<x.2 ∧ x.2<1/4 ∧
      (ψ x:ℂ)=originalSourceCollar (T.kinkCount 2 w)
        (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) x) :
    MDifferentiableAt 𝓘(ℝ,E2) IPlane
      (fun x : E2=>(ψ (e2Prod x):ℂ)) nativeCrossing := by
  have he : (fun x : ℝ × ℝ=>(ψ x:ℂ)) =ᶠ[𝓝 (1/8,7/36)]
      originalSourceCollar (T.kinkCount 2 w)
        (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) := by
    filter_upwards [ψ.open_source.mem_nhds hψsrc] with x hx
    exact (hψform x hx).2.2.2.2
  have hd : DifferentiableAt ℝ (fun x : ℝ × ℝ=>(ψ x:ℂ)) (1/8,7/36) :=
    (originalSourceCollar_differentiable (T.kinkCount 2 w)
      (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) (1/8,7/36)).congr_of_eventuallyEq he
  have hcross : e2Prod nativeCrossing=(1/8,7/36) :=
    e2Prod.apply_symm_apply _
  have hd' : DifferentiableAt ℝ (fun x : ℝ × ℝ=>(ψ x:ℂ))
      (e2Prod nativeCrossing) := by
    simpa only [hcross] using hd
  exact (hd'.comp nativeCrossing e2Prod.differentiableAt).mdifferentiableAt

/-- The source transport retains the literal original expanded-disk point. -/
theorem original_unit_source_value
    (T : LevelTree) (w : Vertex T 2)
    (ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w))
    (hψcross : ψ (1/8,7/36)=originalDiskGluing T w (originalHit T w)) :
    (ψ (e2Prod nativeCrossing):ℂ)=
      (originalDiskGluing T w (originalHit T w):ℂ) := by
  rw [show e2Prod nativeCrossing=(1/8,7/36) from e2Prod.apply_symm_apply _]
  exact congrArg Subtype.val hψcross

end Poincare4D.ActualOriginalUnitPlaneNative
#print axioms Poincare4D.ActualOriginalUnitPlaneNative.original_unit_source_mdiff
#print axioms Poincare4D.ActualOriginalUnitPlaneNative.original_unit_source_value
