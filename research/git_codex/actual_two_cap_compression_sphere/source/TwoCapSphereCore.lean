import TwoCapSphereSmooth
import TwoCapSphereRank
import TwoCapSphereContracts
import CompressionMarkings

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualTwoCapCompressionSphere
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualRoundedCompressionProfiles ActualIncomingImmersedCap
open ActualPhaseLiftCompression ActualCompressionWholeImage

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X]

/-- The actual numerical profile choice is made ONCE before all cap pairs.
Both true clock shoulders are retained for the reserved-unit consumer. -/
theorem twoCapCompressionShoulderedTarget_holds : twoCapCompressionShoulderedTarget (X := X) := by
  intro c R ε hR hε hεR hsmall hsrc β δ hδ hδπ
  obtain ⟨a,b,ha,hab,hbh,hθ,hell,hpos,hlow,hhigh,hclock,hleft,hright,houter,hinner,hm⟩ :=
    compressionProfilesTarget_holds ε δ hε hsmall hδ hδπ
  have hb : 0<b := ha.trans hab
  have hmargin : ∀ p : CellBoundary 3,|CompressionSphere.sh p|≤b →
      |‖radialProfile a b (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε/4 :=
    fun p hp=>profile_sphere_margin hab hbh hm p hp
  have hP : fixedProfileFacts ε δ a b :=
    ⟨ha,hab,hbh,hθ,hell,hpos,hlow,hhigh,hclock,houter,hinner,hmargin⟩
  refine ⟨a,b,hP,hleft,hright,?_⟩
  intro dl du hdl hdu hrl hru hcl hcu
  obtain ⟨hJl,hlo,_⟩ := actual_fixed_profile_cap_rank c R ε hR hε hεR hsmall hsrc
    β δ a b hδ hδπ hP dl hdl hrl hcl
  obtain ⟨hJu,_,hup⟩ := actual_fixed_profile_cap_rank c R ε hR hε hεR hsmall hsrc
    β δ a b hδ hδπ hP du hdu hru hcu
  refine ⟨two_cap_sphere_smooth c dl du hε hb β _ _ hmargin hθ hell hJl hJu,
    two_cap_sphere_rank c dl du hε hb β _ _ hmargin hlo hup,?_,?_,?_⟩
  · intro p hp
    rw [twoCapCompressionMap,ite_eq_left (show CompressionSphere.sh p≤0 by linarith)]
    exact roundedCompression_lower_mark c dl ε δ β hab hb p hp
  · intro p hp
    rw [twoCapCompressionMap,ite_eq_right (not_le.mpr (hb.trans_le hp)),roundedCompressionMap,
      phaseClock_high δ hb hp,radialProfile_outer hab (hp.trans (le_abs_self _))]
    have he : 2*Real.pi-δ-2*Real.pi = -δ := by ring
    rw [he]
    rfl
  · intro p hp
    rw [two_cap_middle_eq c dl du hε β _ _ hmargin p (hp.trans hab.le)]
    exact roundedCompression_middle_mark c dl hε β hab hbh p hp

omit [IsManifold JFour ∞ X] in
/-- Only the two additional numerical bounds are forgotten; all profile
choices and every cap-pair output stay the same. -/
theorem shouldered_sphere_forget : twoCapCompressionShoulderedTarget (X := X) →
    twoCapCompressionSphereTarget (X := X) := by
  intro h c R ε hR hε hεR hsmall hsrc β δ hδ hδπ
  obtain ⟨a,b,hP,_hl,_hr,hbody⟩ := h c R ε hR hε hεR hsmall hsrc β δ hδ hδπ
  exact ⟨a,b,hP,hbody⟩

theorem twoCapCompressionSphereTarget_holds : twoCapCompressionSphereTarget (X := X) :=
  shouldered_sphere_forget twoCapCompressionShoulderedTarget_holds

end Poincare4D.ActualTwoCapCompressionSphere
#print axioms Poincare4D.ActualTwoCapCompressionSphere.twoCapCompressionShoulderedTarget_holds
#print axioms Poincare4D.ActualTwoCapCompressionSphere.twoCapCompressionSphereTarget_holds
