import TwoCapSphereTarget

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

/-- The real plateau is independent of BOTH cap functions, so different caps
can be pasted without pretending their interiors or physical hits agree. -/
theorem distinct_cap_lift_overlap
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (dl du : ℂ → X) {ε : ℝ} (hε : 0<ε) (β : Circle) (t : ℝ) (z : ℂ)
    (hz : |‖z‖-1|≤ε/4) :
    jointCap c du ε β (t-2*Real.pi,z)=jointCap c dl ε β (t,z) := by
  rw [jointCap_plateau c hε β du _ hz,jointCap_plateau c hε β dl _ hz,phase_sub_two_pi]

variable (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
  (dl du : ℂ → X) {ε b : ℝ} (hε : 0<ε) (β : Circle) (θ ell : ℝ → ℝ)
  (hm : ∀ p : CellBoundary 3,|CompressionSphere.sh p|≤b →
    |‖ell (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε/4)

include hε hm in
/-- Actual lower germ with its own cap, on the real overlapping open source. -/
theorem two_cap_lower_germ (p : CellBoundary 3) (hp : CompressionSphere.sh p<b) :
    twoCapCompressionMap c dl du ε β θ ell =ᶠ[𝓝 p]
      roundedCompressionMap c dl ε β θ ell := by
  have hO : IsOpen {q : CellBoundary 3 | CompressionSphere.sh q<b} :=
    isOpen_lt compression_sh_smooth.continuous continuous_const
  filter_upwards [hO.mem_nhds hp] with q hq
  by_cases hq0 : CompressionSphere.sh q≤0
  · simp only [twoCapCompressionMap,hq0,↓reduceIte]
  · simp only [twoCapCompressionMap,hq0,↓reduceIte,roundedCompressionMap]
    apply distinct_cap_lift_overlap c dl du hε β
    exact (hm q (by rw [abs_of_pos (lt_of_not_ge hq0)];exact hq.le)).le

include hε hm in
/-- Actual upper germ with the OTHER cap and its original negative lift. -/
theorem two_cap_upper_germ (p : CellBoundary 3) (hp : -b<CompressionSphere.sh p) :
    twoCapCompressionMap c dl du ε β θ ell =ᶠ[𝓝 p]
      roundedCompressionMap c du ε β (fun h=>θ h-2*Real.pi) ell := by
  have hO : IsOpen {q : CellBoundary 3 | -b<CompressionSphere.sh q} :=
    isOpen_lt continuous_const compression_sh_smooth.continuous
  filter_upwards [hO.mem_nhds hp] with q hq
  by_cases hq0 : CompressionSphere.sh q≤0
  · simp only [twoCapCompressionMap,hq0,↓reduceIte,roundedCompressionMap]
    symm
    apply distinct_cap_lift_overlap c dl du hε β
    exact (hm q (by rw [abs_of_nonpos hq0];linarith)).le
  · simp only [twoCapCompressionMap,hq0,↓reduceIte]

include hε hm in
theorem two_cap_middle_eq (p : CellBoundary 3) (hp : |CompressionSphere.sh p|≤b) :
    twoCapCompressionMap c dl du ε β θ ell p=roundedCompressionMap c dl ε β θ ell p := by
  by_cases h0 : CompressionSphere.sh p≤0
  · simp only [twoCapCompressionMap,h0,↓reduceIte]
  · simp only [twoCapCompressionMap,h0,↓reduceIte,roundedCompressionMap]
    exact distinct_cap_lift_overlap c dl du hε β _ _ (hm p hp).le

omit [IsManifold JFour ∞ X] in
/-- When both actual caps coincide, the map is literally the old two-lift
map at the SAME source/profile/angle data, not a reselected earlier witness. -/
theorem same_cap_original_map (d : ℂ → X) :
    twoCapCompressionMap c d d ε β θ ell=twoLiftCompressionMap c d ε β θ ell := rfl

end Poincare4D.ActualTwoCapCompressionSphere
#print axioms Poincare4D.ActualTwoCapCompressionSphere.distinct_cap_lift_overlap
#print axioms Poincare4D.ActualTwoCapCompressionSphere.two_cap_lower_germ
#print axioms Poincare4D.ActualTwoCapCompressionSphere.two_cap_upper_germ
#print axioms Poincare4D.ActualTwoCapCompressionSphere.same_cap_original_map
