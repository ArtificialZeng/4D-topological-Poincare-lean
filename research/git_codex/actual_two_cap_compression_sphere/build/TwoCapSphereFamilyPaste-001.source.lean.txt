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

/-- Joint sphere pasting uses height neighborhoods uniform in the entire
parameter space; separate continuity of individual spheres is insufficient. -/
theorem two_cap_family_paste
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    {ε b : ℝ} (hε : 0<ε) (hb : 0<b) (β : Circle) (θ ell : ℝ → ℝ)
    (hm : ∀ p : CellBoundary 3,|CompressionSphere.sh p|≤b →
      |‖ell (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε/4)
    (A : Type) [TopologicalSpace A] (dl du : A → ℂ → X)
    (hl : Continuous (fun q : A × CellBoundary 3 =>
      roundedCompressionMap c (dl q.1) ε β θ ell q.2))
    (hu : Continuous (fun q : A × CellBoundary 3 =>
      roundedCompressionMap c (du q.1) ε β (fun h=>θ h-2*Real.pi) ell q.2)) :
    Continuous (fun q : A × CellBoundary 3 =>
      twoCapCompressionMap c (dl q.1) (du q.1) ε β θ ell q.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : CompressionSphere.sh p.2 < b
  · apply hl.continuousAt.congr_of_eventuallyEq
    have hO : IsOpen {q : A × CellBoundary 3 | CompressionSphere.sh q.2 < b} :=
      isOpen_lt (compression_sh_smooth.continuous.comp continuous_snd) continuous_const
    filter_upwards [hO.mem_nhds hp] with q hq
    by_cases hq0 : CompressionSphere.sh q.2 ≤ 0
    · simp only [twoCapCompressionMap,hq0,↓reduceIte]
    · simp only [twoCapCompressionMap,hq0,↓reduceIte,roundedCompressionMap]
      apply distinct_cap_lift_overlap c (dl q.1) (du q.1) hε β
      exact (hm q.2 (by rw [abs_of_pos (lt_of_not_ge hq0)];exact hq.le)).le
  · have hp' : -b < CompressionSphere.sh p.2 := by linarith [le_of_not_gt hp]
    apply hu.continuousAt.congr_of_eventuallyEq
    have hO : IsOpen {q : A × CellBoundary 3 | -b < CompressionSphere.sh q.2} :=
      isOpen_lt continuous_const (compression_sh_smooth.continuous.comp continuous_snd)
    filter_upwards [hO.mem_nhds hp'] with q hq
    by_cases hq0 : CompressionSphere.sh q.2 ≤ 0
    · simp only [twoCapCompressionMap,hq0,↓reduceIte,roundedCompressionMap]
      symm
      apply distinct_cap_lift_overlap c (dl q.1) (du q.1) hε β
      exact (hm q.2 (by rw [abs_of_nonpos hq0];linarith)).le
    · simp only [twoCapCompressionMap,hq0,↓reduceIte]

end Poincare4D.ActualTwoCapCompressionSphere
#print axioms Poincare4D.ActualTwoCapCompressionSphere.two_cap_family_paste
