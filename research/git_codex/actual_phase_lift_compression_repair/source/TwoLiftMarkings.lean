import TwoLiftSmooth

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualRoundedCompressionProfiles

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X]
  (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
  (d : ℂ→X) (ε δ : ℝ) (β : Circle) {a b : ℝ}

omit [IsManifold JFour ∞ X] in
theorem two_lift_lower_mark (hab : a<b) (hb : 0<b)
    (p : CellBoundary 3) (hp : CompressionSphere.sh p≤-b) :
    twoLiftCompressionMap c d ε β (phaseClock δ b) (radialProfile a b) p=
      jointCap c d ε β (δ,CompressionSphere.capCoord p) := by
  rw [twoLiftCompressionMap,ite_eq_left (show CompressionSphere.sh p≤0 by linarith)]
  exact roundedCompression_lower_mark c d ε δ β hab hb p hp

omit [IsManifold JFour ∞ X] in
theorem two_lift_upper_mark (hab : a<b) (hb : 0<b)
    (p : CellBoundary 3) (hp : b≤CompressionSphere.sh p) :
    twoLiftCompressionMap c d ε β (phaseClock δ b) (radialProfile a b) p=
      jointCap c d ε β (-δ,CompressionSphere.capCoord p) := by
  rw [twoLiftCompressionMap,ite_eq_right (not_le.mpr (hb.trans_le hp)),roundedCompressionMap,
    phaseClock_high δ hb hp,radialProfile_outer hab (hp.trans (le_abs_self _))]
  have he : 2*Real.pi-δ-2*Real.pi = -δ := by ring
  rw [he]
  rfl

theorem two_lift_cylinder_mark (hε : 0<ε) (hab : a<b) (hbh : b<1/2)
    (hm : ∀ p : CellBoundary 3, |CompressionSphere.sh p|≤b →
      |‖radialProfile a b (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε/4)
    (p : CellBoundary 3) (hp : |CompressionSphere.sh p|≤a) :
    twoLiftCompressionMap c d ε β (phaseClock δ b) (radialProfile a b) p=
      c.toPartialEquiv ((CompressionSphere.cylDir p:ℂ),(β:ℂ)*phase (phaseClock δ b (CompressionSphere.sh p))) := by
  rw [two_lift_middle_eq c d hε β _ _ hm p (hp.trans hab.le)]
  exact roundedCompression_middle_mark c d hε β hab hbh p hp

end Poincare4D.ActualPhaseLiftCompression
