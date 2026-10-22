import ActualCollarBridgeTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualCollarImmersionBridge
open WholeWhitneyCollar ManifoldRelativeImmersion

/-- The actual real continuous-linear source identification. -/
def planeCoordinates : ℂ ≃L[ℝ] Plane := Complex.equivRealProdCLM

theorem compact_coordinate_preimage {K : Set Plane} (hK : IsCompact K) :
    IsCompact (planeCoordinates ⁻¹' K) :=
  planeCoordinates.toHomeomorph.isCompact_preimage.mpr hK

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

theorem smooth_to_complex (f : Plane→X) (z : ℂ)
    (hf : ContMDiffAt planeModel JFour ∞ f (planeCoordinates z)) :
    ContMDiffAt IPlane JFour ∞ (f ∘ planeCoordinates) z :=
  hf.comp z planeCoordinates.contDiff.contMDiff.contMDiffAt

theorem rank_to_complex (f : Plane→X) (z : ℂ)
    (hf : ContMDiffAt planeModel JFour ∞ f (planeCoordinates z))
    (hr : Injective (mfderiv planeModel JFour f (planeCoordinates z))) :
    Injective (mfderiv IPlane JFour (f ∘ planeCoordinates) z) := by
  rw [mfderiv_comp z (hf.mdifferentiableAt (by simp)) planeCoordinates.mdifferentiableAt,
    ContinuousLinearEquiv.mfderiv_eq]
  exact hr.comp planeCoordinates.injective

theorem smooth_to_plane (f : ℂ→X) (hf : ContMDiff IPlane JFour ∞ f) :
    ContMDiff planeModel JFour ∞ (f ∘ planeCoordinates.symm) :=
  hf.comp planeCoordinates.symm.contDiff.contMDiff

theorem rank_to_plane (f : ℂ→X) (hf : ContMDiff IPlane JFour ∞ f) (z : Plane)
    (hr : Injective (mfderiv IPlane JFour f (planeCoordinates.symm z))) :
    Injective (mfderiv planeModel JFour (f ∘ planeCoordinates.symm) z) := by
  rw [mfderiv_comp z (hf.mdifferentiableAt (by simp)) planeCoordinates.symm.mdifferentiableAt,
    ContinuousLinearEquiv.mfderiv_eq]
  exact hr.comp planeCoordinates.symm.injective

end Poincare4D.ActualCollarImmersionBridge
