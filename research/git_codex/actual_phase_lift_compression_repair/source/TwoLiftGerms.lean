import TwoLiftTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar

theorem phase_sub_two_pi (t : ℝ) : phase (t-2*Real.pi)=phase t := by
  simpa only [Circle.coe_exp,phase] using
    congrArg (fun z:Circle=>(z:ℂ)) (Circle.exp_sub_two_pi t)

/-- The real lifts agree ONLY in the actual radial plateau. This does not
assert that the two cap maps agree in their twisting transition annuli. -/
theorem jointCap_lift_overlap {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (d : ℂ→X) {ε : ℝ} (hε : 0<ε) (β : Circle) (t : ℝ) (z : ℂ)
    (hz : |‖z‖-1|≤ε/4) :
    jointCap c d ε β (t-2*Real.pi,z)=jointCap c d ε β (t,z) := by
  rw [jointCap_plateau c hε β d _ hz,jointCap_plateau c hε β d _ hz,phase_sub_two_pi]

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X]
  (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
  (d : ℂ→X) {ε b : ℝ} (hε : 0<ε) (β : Circle) (θ ell : ℝ→ℝ)
  (hm : ∀ p : CellBoundary 3, |CompressionSphere.sh p|≤b →
    |‖ell (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε/4)

include hε hm in
theorem two_lift_lower_germ (p : CellBoundary 3) (hp : CompressionSphere.sh p<b) :
    twoLiftCompressionMap c d ε β θ ell =ᶠ[𝓝 p] roundedCompressionMap c d ε β θ ell := by
  have hO : IsOpen {q : CellBoundary 3 | CompressionSphere.sh q<b} :=
    isOpen_lt compression_sh_smooth.continuous continuous_const
  filter_upwards [hO.mem_nhds hp] with q hq
  by_cases hq0 : CompressionSphere.sh q≤0
  · simp only [twoLiftCompressionMap,hq0,↓reduceIte]
  · simp only [twoLiftCompressionMap,hq0,↓reduceIte,roundedCompressionMap]
    apply jointCap_lift_overlap c d hε β
    exact (hm q (by rw [abs_of_pos (lt_of_not_ge hq0)];exact hq.le)).le

include hε hm in
theorem two_lift_upper_germ (p : CellBoundary 3) (hp : -b<CompressionSphere.sh p) :
    twoLiftCompressionMap c d ε β θ ell =ᶠ[𝓝 p]
      roundedCompressionMap c d ε β (fun h=>θ h-2*Real.pi) ell := by
  have hO : IsOpen {q : CellBoundary 3 | -b<CompressionSphere.sh q} :=
    isOpen_lt continuous_const compression_sh_smooth.continuous
  filter_upwards [hO.mem_nhds hp] with q hq
  by_cases hq0 : CompressionSphere.sh q≤0
  · simp only [twoLiftCompressionMap,hq0,↓reduceIte,roundedCompressionMap]
    symm
    apply jointCap_lift_overlap c d hε β
    exact (hm q (by rw [abs_of_nonpos hq0];linarith)).le
  · simp only [twoLiftCompressionMap,hq0,↓reduceIte]

end Poincare4D.ActualPhaseLiftCompression
