import HandleBoundaryTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalHandleBoundary
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment DifferentialGeometry.Topology.Handle
open ProperMorseHandleCharts ProperMorseHandleAttachment
open ActualSphereHomologyOutwardComparison ActualWhitneyMeetingEndpointSignComparison

variable {H X : Type} [TopologicalSpace H] [TopologicalSpace X] [T2Space X]
  [ChartedSpace H X] {I : ModelWithCorners ℝ (MorseModel 5) H} {g : X → ℝ} {c : ℝ}

def corePairBoundary (D : MorseChart 5 3 (by decide) c I g) : C(coreBoundary,coreLower D) :=
  (⟨lowerSubspaceHomeomorph D,(lowerSubspaceHomeomorph D).continuous⟩ : C(lowerInUpper D,coreLower D)).comp
    (singularPairRestriction (actualCore D) (actualCore_boundary_maps D))

/-- Literal original attaching/core boundary equality, through the actual same-vector
sphere/disk-boundary homeomorphism and actual equal-set sphere source. -/
theorem corePairBoundary_sphere (D : MorseChart 5 3 (by decide) c I g) :
    (corePairBoundary D).comp
      (⟨coreBoundarySphere,coreBoundarySphere.continuous⟩ : C(CoreSphere,coreBoundary))=actualAttaching D := by
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  change handleCore D (coreBoundarySphere p).val=
    handleAttaching D (cellSphereDiffeomorph.symm p,⟨0,by simp⟩)
  rw [handleAttaching_core_boundary]
  apply congrArg (handleCore D)
  apply Subtype.ext
  have h := congrArg Subtype.val (cellSphereDiffeomorph.apply_symm_apply p)
  exact ((sourceSphere_val (cellSphereDiffeomorph.symm p)).symm.trans h).symm

/-- Actual pair connecting naturality for ALL actual source relative classes,
not a successful boundary identity supplied by the caller. -/
theorem actualCore_boundary_naturality (D : MorseChart 5 3 (by decide) c I g) (A : Set X)
    (a : integralRelativeHomology 3 coreBoundary) :
    actualTripleBoundary D A (actualCoreClass D a)=
      integralAbsoluteToRelative 2 (Subtype.val ⁻¹' A : Set (coreLower D))
        (integralSingularHomologyMap 2 (corePairBoundary D) (integralRelativeConnecting 2 coreBoundary a)) := by
  have h := LinearMap.congr_fun
    (integralRelativeConnecting_natural 2 (actualCore D) (actualCore_boundary_maps D)) a
  simp only [LinearMap.comp_apply] at h
  unfold actualTripleBoundary actualCoreClass
  simp only [LinearMap.comp_apply]
  rw [←h]
  unfold corePairBoundary
  rw [integralSingularHomologyMap_comp]
  rfl

end Poincare4D.ActualOriginalHandleBoundary
