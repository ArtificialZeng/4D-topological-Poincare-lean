import H67IncidenceR3
import H67CoverR3
import H67IncomingSideR3
import H67MarkUniquenessR3

/-! The six consumers on one H56 certificate and one literal exchanged family. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContDiff Manifold
namespace Poincare4D.H67.R3

open OriginalCountableMorseDecomposition Section10Skeleton Section10H6 H7S H345
open H1.Handle.H1F H2F H2R5

variable {P : Type} [TopologicalSpace P] [T2Space P] {U : Opens P}

abbrev RootedSeamReads (raw : ChunkSystem U) (inc : H7S.R3.ExchangedSeamIncidence raw.Z)
    (stop : Stops (H7S.R3.flowSystem raw)) (bottomRead : BottomReadLeaf (H7S.R3.flowSystem raw))
    (roots : OddRootSourcesLeaf (H7S.R3.flowSystem raw))
    (agreement : EvenSideEndpointAgreement (H7S.R3.flowSystem raw) stop) :=
  H7S.R3.chosenSeamReads raw inc
    (rootedPasting _ stop bottomRead roots (incomingAgreement_of_evenSides raw inc stop agreement))

/-- The residual data on the chosen products. The mark in the final two
fields is the actual physical-root read on those same products. -/
structure RootedTrajectoryGeometry (raw : ChunkSystem U)
    (inc : H7S.R3.ExchangedSeamIncidence raw.Z) where
  stop : Stops (H7S.R3.flowSystem raw)
  bottomRead : BottomReadLeaf (H7S.R3.flowSystem raw)
  roots : OddRootSourcesLeaf (H7S.R3.flowSystem raw)
  agreement : EvenSideEndpointAgreement (H7S.R3.flowSystem raw) stop
  evenRoot : EvenLowerPhysicalLeaf (H7S.R3.flowSystem raw)
  positive : EvenStopPositiveLeaf (H7S.R3.flowSystem raw) stop
  incomingBeforeOne : IncomingStopBeforeOneLeaf (H7S.R3.flowSystem raw) stop
  exits : EvenEarlyExitLeaf (H7S.R3.flowSystem raw) stop
  sides : NormalizedSideAgreement (H7S.R3.flowSystem raw)
    (RootedSeamReads raw inc stop bottomRead roots agreement).mark (finalStops _ stop)
  unique : RemainingMarkCollisions (H7S.R3.flowSystem raw)
    (RootedSeamReads raw inc stop bottomRead roots agreement).mark (finalStops _ stop)

theorem seamPastingLeaf_of_rootedGeometry {raw : ChunkSystem U}
    {inc : H7S.R3.ExchangedSeamIncidence raw.Z}
    (G : RootedTrajectoryGeometry raw inc) : H7S.R3.SeamPastingLeaf raw inc := by
  refine ⟨rootedPasting _ G.stop G.bottomRead G.roots
    (incomingAgreement_of_evenSides raw inc G.stop G.agreement), ?_⟩
  let reads := RootedSeamReads raw inc G.stop G.bottomRead G.roots G.agreement
  exact rootedRemainder reads G.evenRoot G.positive G.incomingBeforeOne G.exits G.sides
    (markInjectivity_of_remaining reads G.evenRoot G.positive G.unique)

def ChosenProductGeometryLeaf {Q : H67Source U} (C : ExchangeFamily Q)
    (inc : H7S.R3.ExchangeIncidenceLeaf C) (cover : AmbientCoverLeaf C)
    (finite : LocalFinitenessLeaf C) : Prop :=
  ∃ p : ProductFamily C, Nonempty (RootedTrajectoryGeometry (exchangeSystem C p cover finite) inc)

theorem trajectory_of_chosenProducts {Q : H67Source U} {C : ExchangeFamily Q}
    {inc : H7S.R3.ExchangeIncidenceLeaf C} {cover : AmbientCoverLeaf C}
    {finite : LocalFinitenessLeaf C} (G : ChosenProductGeometryLeaf C inc cover finite) :
    H7S.R3.ProductTrajectoryLeaf C inc cover finite := by
  obtain ⟨p, ⟨geometry⟩⟩ := G
  exact fun _ => ⟨p, seamPastingLeaf_of_rootedGeometry geometry⟩

variable [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ, Euclidean4) ∞ P]
  {seed : OriginalRealization U} {O : AnchoredOutput seed}
  {labels : Diagram106Labels} {C : H2Read O labels}

variable (I : H345CertificateR3 C)
  (top : ∀ i, ExchangeTopLeaf (C.blueprint.core.raw.z i))
  (charts : ∀ i, ExchangeChartLeaf I.live i (C.blueprint.core.raw.z i))
  (adj : H6ConsecutiveWindows C.frame.windows)
  (cut : SharedCutUpperLeaf C.frame.layout)
  (moving : MovingPieceIncidenceLeaf C.frame.carving C.frame.push)
  (collarCover : PushedCollarCoverLeaf C.frame.carving)
  (escape : MovingPiecesEscapeLeaf C.frame.carving C.frame.push)

/-- All inputs are on the original checked layout and the same live action.
The chosen product geometry instantiates the already proved cancellation consumer. -/
theorem h67At_of_exchange_leaves
    (trajectory : ChosenProductGeometryLeaf (exchangeFamily_of_h56 I top charts)
      (exchangeIncidence_of_h56 I top charts adj cut moving)
      ((exchangeCover_iff_collar I top charts adj).mpr collarCover)
      ((exchangeLocallyFinite_iff_moving I top charts).mpr escape)) : H67AtR3 I :=
  ⟨exchangeFamily_of_h56 I top charts, exchangeIncidence_of_h56 I top charts adj cut moving,
    (exchangeCover_iff_collar I top charts adj).mpr collarCover,
    (exchangeLocallyFinite_iff_moving I top charts).mpr escape,
    trajectory_of_chosenProducts trajectory⟩

end Poincare4D.H67.R3
