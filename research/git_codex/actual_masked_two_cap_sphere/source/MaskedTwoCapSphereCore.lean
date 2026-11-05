import MaskedTwoCapSphereGeometry

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualMaskedTwoCapSphere
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualSameGMixedHitContinuation ActualOriginalMixedHitApplication
open ActualTwoCapCompressionSphere ActualIncomingJointCollar ActualRoundedCompressionProfiles
open ActualPhaseLiftCompression

/-- The actual original mask and SAME normal family feed every successful
cap/sphere fact internally. One genuine a/b precedes all v and all times. -/
theorem maskedTwoCapSphereTarget_holds : maskedTwoCapSphereTarget := by
  intro X _ _ _ _ cap hc _hrank P G χ hχ hrange ao hao hao1 hsupport
    c R ε hR hε hεR hsmall hεao hsrc β hcol δ hδ hδπ
  have hsupportΩ : tsupport χ⊆G.Omega := fun _ hz=>(hsupport hz).1
  obtain ⟨hzero,hjoint,hslices,_hprotected⟩ :=
    actual_masked_parallel_family cap hc P G χ hχ hrange hsupportΩ
  obtain ⟨a,b,hFacts,hShoulderLow,hShoulderHigh,hSphere⟩ :=
    actual_two_cap_compression_shouldered X c R ε hR hε hεR hsmall hsrc β δ hδ hδπ
  have hcolAll (v z : ℂ) (hz : |‖z‖-1|<ε) :
      maskedParallel G χ v z=c (z,(β:ℂ)) :=
    maskedParallel_literal_collar G χ ao hao hao1 hsupport c hεao β hcol v z hz
  have hNumerics := hFacts
  rcases hNumerics with ⟨ha,hab,_hbh,hθ,hell,_hpos,_hlow,_hhigh,_hclock,_houter,_hinner,hm⟩
  have hb : 0<b := ha.trans hab
  have hJointSphere : Continuous (fun q : ball (0:ℂ) G.rho × CellBoundary 3=>
      maskedTwoCapSphere c G χ ε β δ a b q.1.val q.2) := by
    exact actual_two_cap_compression_joint_family X c R ε b hR hε hεR hsmall hb hsrc
      β (phaseClock δ b) (radialProfile a b) hθ hell hm
      (ball (0:ℂ) G.rho)
      (fun v=>maskedParallel G χ v.val) (fun v=>maskedParallel G χ (-v.val))
      (masked_joint_positive G χ hjoint) (masked_joint_negative G χ hjoint)
      (fun v z hz=>hcolAll v.val z hz) (fun v z hz=>hcolAll (-v.val) z hz)
  have hZeroSphere : maskedTwoCapSphere c G χ ε β δ a b 0=
      twoLiftCompressionMap c cap ε β (phaseClock δ b) (radialProfile a b) := by
    funext p
    change twoCapCompressionMap c (maskedParallel G χ 0) (maskedParallel G χ (-0))
      ε β (phaseClock δ b) (radialProfile a b) p=_
    rw [neg_zero,hzero]
    rfl
  have hEach (v : ℂ) (hv : v∈ball (0:ℂ) G.rho) :=
    hSphere (maskedParallel G χ v) (maskedParallel G χ (-v))
      (hslices v hv).1 (hslices (-v) (masked_neg_mem G v hv)).1
      (hslices v hv).2 (hslices (-v) (masked_neg_mem G v hv)).2
      (hcolAll v) (hcolAll (-v))
  refine ⟨a,b,hFacts,hShoulderLow,hShoulderHigh,hJointSphere,hZeroSphere,?_⟩
  intro v hv
  obtain ⟨hSm,hRank,hLower,hUpper,hMiddle⟩ := hEach v hv
  refine ⟨hSm,hRank,hLower,hUpper,hMiddle,?_⟩
  let tv : unitInterval → ball (0:ℂ) G.rho :=
    fun t=>⟨(t:ℝ) • v,time_parameter_mem G v hv t⟩
  have htv : Continuous tv :=
    (continuous_subtype_val.smul continuous_const).subtype_mk _
  let H : C(unitInterval × CellBoundary 3,X) :=
    ⟨fun q=>maskedTwoCapSphere c G χ ε β δ a b ((q.1:ℝ) • v) q.2,
      hJointSphere.comp ((htv.comp continuous_fst).prodMk continuous_snd)⟩
  refine ⟨H,?_,?_,?_⟩
  · intro p
    constructor
    · simpa [H] using congrFun hZeroSphere p
    · simp [H]
  · intro t p
    rfl
  · intro t p hp
    obtain ⟨_,_,_,_,hMid⟩ := hEach ((t:ℝ) • v) (time_parameter_mem G v hv t)
    exact hMid p hp

end Poincare4D.ActualMaskedTwoCapSphere
#print axioms Poincare4D.ActualMaskedTwoCapSphere.maskedTwoCapSphereTarget_holds
