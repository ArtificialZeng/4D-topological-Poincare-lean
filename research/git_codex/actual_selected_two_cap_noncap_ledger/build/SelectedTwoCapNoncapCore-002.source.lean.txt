import SelectedTwoCapNoncapTarget
import CompressionMarkings

noncomputable section
set_option autoImplicit false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSelectedTwoCapNoncapLedger
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualRoundedCompressionProfiles
open ActualPhaseLiftCompression ActualCompressionCapPairing ActualCompressionWholeImage
open ActualTwoCapCompressionSphere

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [IsManifold JFour ∞ X] in
/-- Outside the actual closed deep caps, the chart overwrites BOTH cap
functions. Equality here uses a true annulus formula, not equal cap interiors. -/
theorem independent_caps_off_core
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (dl du : ℂ → X) {ε δ a b : ℝ} (hε : 0<ε)
    (hP : fixedProfileFacts ε δ a b) (β : Circle)
    (q : CellBoundary 3) (hq : q∉lowerCore ε∪upperCore ε) :
    twoCapCompressionMap c dl du ε β (phaseClock δ b) (radialProfile a b) q=
      twoLiftCompressionMap c dl ε β (phaseClock δ b) (radialProfile a b) q := by
  rcases hP with ⟨ha,hab,hbh,_hθ,_hell,_hpos,_hlow,_hhigh,_hclock,houter,_hinner,hm⟩
  have hw := noncore_profile_in_annulus hε (ha.trans hab) hbh houter hm q hq
  by_cases hq0 : CompressionSphere.sh q≤0
  · simp only [twoCapCompressionMap,twoLiftCompressionMap,hq0,↓reduceIte]
  · simp only [twoCapCompressionMap,twoLiftCompressionMap,hq0,↓reduceIte,
      roundedCompressionMap,jointCap,hw]

/-- The SAME caller-selected sphere retains the actual reserved unit.
Compactness chooses only the transition collar, before every cap/profile input. -/
theorem selectedTwoCapNoncapLedgerTarget_holds : selectedTwoCapNoncapLedgerTarget := by
  intro X _ _ _ _ c R hR hsrc u β Y _ _ f y0 hf hi
  have hunit : ∀ z : ℂ × ℂ,‖z.1‖=1 → ‖z.2‖=1 → z∈c.source := by
    intro z h1 h2
    apply hsrc
    constructor <;> simpa only [h1,h2,sub_self,abs_zero] using hR
  obtain ⟨r,hr,havoid⟩ := exists_transition_annulus_avoiding_opposing c u β f y0 hf hunit hi
  refine ⟨r,hr,?_⟩
  intro ε δ a b hε _hεR hεr hδ hδπ hP hleft hright dl du
  dsimp only
  have hoff := independent_caps_off_core c dl du hε hP β
  rcases hP with ⟨ha,hab,hbh,hθ,_hell,_hpos,hlow,hhigh,hclock,houter,_hinner,hm⟩
  have hmid : ∀ q : CellBoundary 3,|CompressionSphere.sh q|≤a →
      twoLiftCompressionMap c dl ε β (phaseClock δ b) (radialProfile a b) q=
        c.toPartialEquiv ((CompressionSphere.cylDir q:ℂ),
          (β:ℂ)*phase (phaseClock δ b (CompressionSphere.sh q))) := by
    intro q hq
    rw [two_lift_middle_eq c dl hε β _ _ hm q (hq.trans hab.le)]
    exact roundedCompression_middle_mark c dl hε β hab hbh q hq
  obtain ⟨_hmono,hbounds⟩ := clock_monotone_of_actual_data
    (by linarith [Real.pi_pos]) (ha.trans hab) hθ.continuous hlow hhigh hclock
  obtain ⟨p,hp,hu⟩ := unique_central_opposite_hit c dl hR hsrc hδ hδπ
    ha hab hbh β _ _ hθ hclock hleft hright hbounds hmid u
  have hpn : p∉lowerCore ε∪upperCore ε := by
    intro hc
    have hh := abs_lt.mp hp.1
    rcases hc with hc|hc <;> have hheight := hc.1 <;> linarith
  have hpy : twoCapCompressionMap c dl du ε β (phaseClock δ b) (radialProfile a b) p=f y0 :=
    (hoff p hpn).trans (hp.2.trans hi.1.symm)
  refine ⟨p,hp.1,hpn,hpy,?_⟩
  intro q y
  constructor
  · rintro ⟨hmap,hqn⟩
    have holdmap := (hoff q hqn).symm.trans hmap
    have hqmid : |CompressionSphere.sh q|<a := by
      by_contra hn
      obtain ⟨z,hz,he,hpos⟩ := actual_noncentral_positive_coordinates c dl hε hεr hδ hδπ
        ha hab hbh β _ _ hθ.continuous hlow hhigh hclock hleft hright houter hm
        q hqn (le_of_not_gt hn)
      exact havoid z hz hpos y (he.symm.trans holdmap)
    have hcyl := hmid q hqmid.le
    have hnorm : ‖(β:ℂ)*phase (phaseClock δ b (CompressionSphere.sh q))‖=1 := by
      simp only [norm_mul,Circle.norm_coe,phase_norm,mul_one]
    obtain ⟨hz,hy⟩ := hi.2
      ((CompressionSphere.cylDir q:ℂ),(β:ℂ)*phase (phaseClock δ b (CompressionSphere.sh q)))
      (Circle.norm_coe _) hnorm y (hcyl.symm.trans holdmap)
    have hqhit : twoLiftCompressionMap c dl ε β (phaseClock δ b) (radialProfile a b) q=
        c.toPartialEquiv ((u:ℂ),-(β:ℂ)) := by
      rw [←hz]
      exact hcyl
    exact ⟨hu q ⟨hqmid,hqhit⟩,hy⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨hpy,hpn⟩

end Poincare4D.ActualSelectedTwoCapNoncapLedger
#print axioms Poincare4D.ActualSelectedTwoCapNoncapLedger.independent_caps_off_core
#print axioms Poincare4D.ActualSelectedTwoCapNoncapLedger.selectedTwoCapNoncapLedgerTarget_holds
