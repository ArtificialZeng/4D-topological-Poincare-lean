import TwoCapSphereGerms

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualTwoCapCompressionSphere
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualPhaseLiftCompression

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X]
  (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
  (dl du : ℂ → X) {ε b : ℝ} (hε : 0<ε) (hb : 0<b) (β : Circle) (θ ell : ℝ → ℝ)
  (hm : ∀ p : CellBoundary 3,|CompressionSphere.sh p|≤b →
    |‖ell (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε/4)

include hε hb hm in
/-- Each genuine branch uses its OWN smooth cap, glued on the actual common
plateau germ. No global equality between cap functions is used. -/
theorem two_cap_sphere_smooth (hθ : ContDiff ℝ ∞ θ) (hell : ContDiff ℝ ∞ ell)
    (hJl : ContMDiff ((𝓘(ℝ,ℝ)).prod IPlane) JFour ∞ (jointCap c dl ε β))
    (hJu : ContMDiff ((𝓘(ℝ,ℝ)).prod IPlane) JFour ∞ (jointCap c du ε β)) :
    ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) JFour ∞
      (twoCapCompressionMap c dl du ε β θ ell) := by
  intro p
  by_cases hp : CompressionSphere.sh p<b
  · exact (roundedCompressionMap_smooth c dl ε β hθ hell hJl).contMDiffAt.congr_of_eventuallyEq
      (two_cap_lower_germ c dl du hε β θ ell hm p hp)
  · have hp' : -b<CompressionSphere.sh p := by linarith [le_of_not_gt hp]
    exact (roundedCompressionMap_smooth c du ε β (hθ.sub contDiff_const) hell hJu).contMDiffAt.congr_of_eventuallyEq
      (two_cap_upper_germ c dl du hε β θ ell hm p hp')

include hε hb hm in
/-- Actual native rank transfer through the correct lower or upper germ. -/
theorem two_cap_sphere_rank
    (hl : ∀ p : CellBoundary 3,Injective (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) JFour
      (roundedCompressionMap c dl ε β θ ell) p))
    (hu : ∀ p : CellBoundary 3,Injective (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) JFour
      (roundedCompressionMap c du ε β (fun h=>θ h-2*Real.pi) ell) p))
    (p : CellBoundary 3) :
    Injective (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) JFour
      (twoCapCompressionMap c dl du ε β θ ell) p) := by
  by_cases hp : CompressionSphere.sh p<b
  · rw [(two_cap_lower_germ c dl du hε β θ ell hm p hp).mfderiv_eq]
    exact hl p
  · have hp' : -b<CompressionSphere.sh p := by linarith [le_of_not_gt hp]
    rw [(two_cap_upper_germ c dl du hε β θ ell hm p hp').mfderiv_eq]
    exact hu p

end Poincare4D.ActualTwoCapCompressionSphere
#print axioms Poincare4D.ActualTwoCapCompressionSphere.two_cap_sphere_smooth
#print axioms Poincare4D.ActualTwoCapCompressionSphere.two_cap_sphere_rank
