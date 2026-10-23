import HalfDiskSmoothExtensionCore

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff
namespace Poincare4D.ActualHalfDiskSmoothDomainExtension
open ActualHalfDiskLensCoordinates ActualLensEdgeExchange WholeWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge

theorem globalLensCoordinates_eventuallyEq {z : ℂ} (hz : z ∈ preservedStrip) :
    globalLensCoordinates =ᶠ[𝓝 z] toLens :=
  Filter.eventuallyEq_of_mem (preservedStrip_isOpen.mem_nhds hz) globalLensCoordinates_eqOn

theorem globalOriginalCoordinates_eventuallyEq {z : ℂ} (hz : z ∈ preservedStrip) :
    globalOriginalCoordinates =ᶠ[𝓝 z] originalCoordinates :=
  Filter.eventuallyEq_of_mem (preservedStrip_isOpen.mem_nhds hz) globalOriginalCoordinates_eqOn

theorem globalOriginalCoordinates_fderiv {z : ℂ} (hz : z ∈ preservedStrip) :
    fderiv ℝ globalOriginalCoordinates z = fderiv ℝ originalCoordinates z :=
  (globalOriginalCoordinates_eventuallyEq hz).fderiv_eq

/-- The same original global beta, precomposed with the globally smooth source map. -/
def globalHalfDiskMap {X : Type} (β : ℂ → X) : ℂ → X :=
  β ∘ planeCoordinates.symm ∘ globalOriginalCoordinates

theorem globalHalfDiskMap_eqOn {X : Type} (β : ℂ → X) :
    EqOn (globalHalfDiskMap β) (originalHalfDiskMap β) preservedStrip := by
  intro z hz
  exact congrArg (fun p => β (planeCoordinates.symm p)) (globalOriginalCoordinates_eqOn hz)

theorem globalHalfDiskMap_eventuallyEq {X : Type} (β : ℂ → X)
    {z : ℂ} (hz : z ∈ preservedStrip) :
    globalHalfDiskMap β =ᶠ[𝓝 z] originalHalfDiskMap β :=
  Filter.eventuallyEq_of_mem (preservedStrip_isOpen.mem_nhds hz) (globalHalfDiskMap_eqOn β)

theorem globalHalfDiskMap_image {X : Type} (β : ℂ → X) :
    globalHalfDiskMap β '' upperHalfDisk = β '' (planeCoordinates ⁻¹' lens) := by
  rw [← originalHalfDiskMap_image β]
  apply Set.image_congr
  intro z hz
  exact globalHalfDiskMap_eqOn β (upperHalfDisk_subset_strip hz)

theorem globalHalfDiskMap_smooth
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {β : ℂ → X} (hβ : ContMDiff IPlane JFour ∞ β) :
    ContMDiff IPlane JFour ∞ (globalHalfDiskMap β) := by
  exact hβ.comp (planeCoordinates.symm.contDiff.comp globalOriginalCoordinates_smooth).contMDiff

theorem globalHalfDiskMap_mfderiv
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (β : ℂ → X) {z : ℂ} (hz : z ∈ preservedStrip) :
    mfderiv IPlane JFour (globalHalfDiskMap β) z =
      mfderiv IPlane JFour (originalHalfDiskMap β) z :=
  (globalHalfDiskMap_eventuallyEq β hz).mfderiv_eq

end Poincare4D.ActualHalfDiskSmoothDomainExtension
