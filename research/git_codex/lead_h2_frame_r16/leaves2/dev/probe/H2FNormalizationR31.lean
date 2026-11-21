import H2FFrameR31
import H2FSidedPresentationR3

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open H2R5 B2S Section10Skeleton NativeComparisonTransport ProperCobordism

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U}
  {A : RoundedInput Z} {S : MorseState A.boundaryData}

/-- Neither a different choice of cuts nor a different choice of labels
lets the rescaled R3 core back into the normalized frame. -/
theorem rescaled_core_excluded_R31 (M N : ChosenB3PresentationR31 S) (h : B2Target A S) :
    (rescaledMorsePresentationR3 (M.toR3 h)).core ≠ N.core := by
  intro e
  apply rescaled_opening_fails_R3 (M.toR3 h) (chosen_b3b_to_R3 M h).1
  refine ⟨M.opening_smooth,?_⟩
  let hc : CoreData Z → Prop := fun d =>
    ∀ x, S.f (d.opening.push (1,x)) = d.canonical.triad.regular.height x
  exact Eq.mp (congrArg hc e.symm) (show hc N.core from N.normalized)

namespace SidedCarrier

private theorem seed_no_crit_R31 (p : Crit sidedSeed) : False :=
  (Set.eq_empty_iff_forall_notMem.mp sidedSeed_critical_empty) p.val p.property

/-- The actual rounded product inhabits the normalization interface.
Its cut obligations are vacuous, while its opening equation is exercised. -/
def sidedChosenR31 : ChosenB3PresentationR31 sidedSeed where
  core := sidedCoreData
  opening_smooth := sidedOpening.1
  normalized := sidedOpening.2
  cut p _ := (seed_no_crit_R31 p).elim
  after p _ := (seed_no_crit_R31 p).elim
  twoLabel p _ := (seed_no_crit_R31 p).elim
  threeLabel p _ := (seed_no_crit_R31 p).elim
  two_range p _ := (seed_no_crit_R31 p).elim
  three_range p _ := (seed_no_crit_R31 p).elim
  two_centre p _ := (seed_no_crit_R31 p).elim
  three_centre p _ := (seed_no_crit_R31 p).elim

theorem sided_seed_b2_R31 : B2Target sidedRounded sidedSeed :=
  ⟨fun p hp => (seed_no_crit_R31 ⟨p,hp⟩).elim,fun p hp => (seed_no_crit_R31 ⟨p,hp⟩).elim⟩

theorem sided_rescaled_cannot_choose_R31 :
    ¬ ∃ M : ChosenB3PresentationR31 sidedSeed,
      M.core = (rescaledMorsePresentationR3 sidedPresentation).core := by
  rintro ⟨M,e⟩
  exact rescaled_core_excluded_R31 sidedChosenR31 M sided_seed_b2_R31 e.symm

end SidedCarrier
end Poincare4D.H2F
