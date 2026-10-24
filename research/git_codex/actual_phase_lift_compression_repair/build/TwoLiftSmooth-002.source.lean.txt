import TwoLiftGerms

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X]
  (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
  (d : ℂ→X) {ε b : ℝ} (hε : 0<ε) (hb : 0<b) (β : Circle) (θ ell : ℝ→ℝ)
  (hm : ∀ p : CellBoundary 3, |CompressionSphere.sh p|≤b →
    |‖ell (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε/4)

include hε hb hm in
theorem twoLiftCompressionMap_smooth (hθ : ContDiff ℝ ∞ θ) (hell : ContDiff ℝ ∞ ell)
    (hJ : ContMDiff ((𝓘(ℝ,ℝ)).prod IPlane) JFour ∞ (jointCap c d ε β)) :
    ContMDiff 𝓘(ℝ,E2) JFour ∞ (twoLiftCompressionMap c d ε β θ ell) := by
  intro p
  by_cases hp : CompressionSphere.sh p<b
  · exact (roundedCompressionMap_smooth c d ε β hθ hell hJ).contMDiffAt.congr_of_eventuallyEq
      (two_lift_lower_germ c d hε β θ ell hm p hp)
  · have hp' : -b<CompressionSphere.sh p := by linarith [le_of_not_gt hp]
    exact (roundedCompressionMap_smooth c d ε β (hθ.sub contDiff_const) hell hJ).contMDiffAt.congr_of_eventuallyEq
      (two_lift_upper_germ c d hε β θ ell hm p hp')

/- Native rank is transferred through actual local equality to the two
different smooth branch maps. Neither branch is silently identified globally. -/
include hε hb hm in
theorem twoLiftCompressionMap_rank
    (hlo : ∀ p,Injective (mfderiv 𝓘(ℝ,E2) JFour (roundedCompressionMap c d ε β θ ell) p))
    (hup : ∀ p,Injective (mfderiv 𝓘(ℝ,E2) JFour
      (roundedCompressionMap c d ε β (fun h=>θ h-2*Real.pi) ell) p))
    (p : CellBoundary 3) :
    Injective (mfderiv 𝓘(ℝ,E2) JFour (twoLiftCompressionMap c d ε β θ ell) p) := by
  by_cases hp : CompressionSphere.sh p<b
  · rw [(two_lift_lower_germ c d hε β θ ell hm p hp).mfderiv_eq]
    exact hlo p
  · have hp' : -b<CompressionSphere.sh p := by linarith [le_of_not_gt hp]
    rw [(two_lift_upper_germ c d hε β θ ell hm p hp').mfderiv_eq]
    exact hup p

include hε hm in
theorem two_lift_middle_eq (p : CellBoundary 3) (hp : |CompressionSphere.sh p|≤b) :
    twoLiftCompressionMap c d ε β θ ell p=roundedCompressionMap c d ε β θ ell p := by
  by_cases h0 : CompressionSphere.sh p≤0
  · simp only [twoLiftCompressionMap,h0,↓reduceIte]
  · simp only [twoLiftCompressionMap,h0,↓reduceIte,roundedCompressionMap]
    exact jointCap_lift_overlap c d hε β _ _ (hm p hp).le

end Poincare4D.ActualPhaseLiftCompression
