import OriginalGlobalPushOffTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalGlobalPushOff
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualOriginalCanonicalBoundaryJet
open ActualOriginalFiniteSourceFootNormalization ActualUnitCapWholeOuterMark
open ActualSameGAnnularJetRoom ActualOriginalMarkedBoundaryNonlinearOverlap
open ActualOriginalProtectedMarkedWholeCut ActualSameGProtectedAmbientCollar
open ActualProtectedMarkedWholeCut ActualProtectedRoundMarkedWholeCut ActualSameGMarkedRadialGauge
open ActualRealizedPlumbingCut ActualPlumbingCutPresentation

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

open ActualOriginalProtectedRoundMarkedWholeCut ActualRoundMarkerPullback

open ActualOriginalRoundMarkerPullback ActualSameGGlobalPushOff ActualPlumbingCollisionClassification

/-- Shrink the actual SAME-G global packet, retaining its very same cells and
all global classification, finite-set and counting proofs by ball inclusion. -/
def restrictGlobalPushOffData {cap : ℂ → X} {S : Set ℂ}
    {P : IsolatedDoublePointPacket cap S} {G : CompatiblePlumbingData cap S P}
    (D : SameGGlobalPushOffData G) (e : ℝ) (he : 0 < e) (hle : e < D.epsilon) :
    SameGGlobalPushOffData G where
  cells := D.cells
  epsilon := e
  epsilon_pos := he
  epsilon_lt_cells := hle.trans D.epsilon_lt_cells
  epsilon_lt_rho := hle.trans D.epsilon_lt_rho
  global_collision := fun delta hd hn =>
    D.global_collision delta (ball_subset_ball hle.le hd) hn
  source_pairs := fun delta hd hn => D.source_pairs delta (ball_subset_ball hle.le hd) hn
  source_pairs_injective := fun delta hd hn =>
    D.source_pairs_injective delta (ball_subset_ball hle.le hd) hn
  physical_exact := fun delta hd hn => D.physical_exact delta (ball_subset_ball hle.le hd) hn
  source_finite := fun delta hd hn => D.source_finite delta (ball_subset_ball hle.le hd) hn
  physical_finite := fun delta hd hn => D.physical_finite delta (ball_subset_ball hle.le hd) hn
  source_count := fun delta hd hn => D.source_count delta (ball_subset_ball hle.le hd) hn
  physical_count := fun delta hd hn => D.physical_count delta (ball_subset_ball hle.le hd) hn

/-- The old cut's actual realization supplies whole-disk confinement, including
zero normal displacement; there is no external successful image premise. -/
theorem whole_disk_image_in_realization {cap : ℂ → X}
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} {a r : ℝ} {ha : CutRadius G a}
    (Rc : RealizedCut G a r ha) (hImage : range Rc.realization ⊆ U)
    {e : ℝ} (her : e < r/2) :
    ∀ delta ∈ ball (0 : ℂ) e, ∀ u ∈ disk, G.H (u,delta) ∈ U := by
  intro delta hd u hu
  have hdc : delta ∈ closedBall (0 : ℂ) (r/2) := by
    exact mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hd).trans her).le
  let p : CompactParameters disk r := ⟨(u,delta),hu,hdc⟩
  have hp : Rc.realization (Quotient.mk _ p) ∈ U :=
    hImage ⟨Quotient.mk _ p,rfl⟩
  rw [Rc.realization_mk p] at hp
  exact hp

/-- Preserve the ENTIRE old normalized package and SAME G'. The old actual
whole-cut callback and actual global theorem internally supply all inputs. -/
theorem normalizedRealizedWithGlobalPushOff_of_global
    (hGeneric : sameGGlobalPushOffTarget)
    (cap g : ℂ → X) {C : Set ℂ}
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (hNorm : NormalizedRealizedWithRoundMarkerPullback cap g C P G U c β a) :
    NormalizedRealizedWithGlobalPushOff cap g C P G U c β a := by
  rcases hNorm with ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,htransport,hwhole⟩
  obtain ⟨D⟩ := hGeneric X cap disk (isCompact_closedBall (0 : ℂ) 1) P G'
  obtain ⟨aCut,rCut,haCut,hrCut,_hBound,_hAC,Rc,hImage,_hUnit⟩ :=
    hwhole 1 zero_lt_one
  let e := min D.epsilon (rCut/4)/2
  have he : 0 < e := half_pos (lt_min D.epsilon_pos (by positivity))
  have heD : e < D.epsilon :=
    (half_lt_self (lt_min D.epsilon_pos (by positivity))).trans_le (min_le_left _ _)
  have her4 : e < rCut/4 :=
    (half_lt_self (lt_min D.epsilon_pos (by positivity))).trans_le (min_le_right _ _)
  have her : e < rCut/2 := by linarith
  let E := restrictGlobalPushOffData D e he heD
  refine ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,htransport,hwhole,E,?_⟩
  exact whole_disk_image_in_realization Rc hImage her

/-- Strong forget retains every old normalized witness and callback unchanged. -/
theorem normalizedRealizedWithGlobalPushOff_forget
    (cap g : ℂ → X) {C : Set ℂ}
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ} :
    NormalizedRealizedWithGlobalPushOff cap g C P G U c β a →
      NormalizedRealizedWithRoundMarkerPullback cap g C P G U c β a := by
  rintro ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,htransport,hwhole,_hGlobal⟩
  exact ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,htransport,hwhole⟩

end Poincare4D.ActualOriginalGlobalPushOff
#print axioms Poincare4D.ActualOriginalGlobalPushOff.restrictGlobalPushOffData
#print axioms Poincare4D.ActualOriginalGlobalPushOff.whole_disk_image_in_realization
#print axioms Poincare4D.ActualOriginalGlobalPushOff.normalizedRealizedWithGlobalPushOff_of_global
#print axioms Poincare4D.ActualOriginalGlobalPushOff.normalizedRealizedWithGlobalPushOff_forget
