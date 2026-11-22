import H7SAllSeamsR3
import H7SFrame

/-! The new seam contract uses the existing products and trajectory bridge. -/
noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.H7S.R3

open OriginalCountableMorseDecomposition Section10Skeleton Section10H6 H2R5Port

variable {P : Type} [TopologicalSpace P] [T2Space P] {U : Opens P}

def ExchangeIncidenceLeaf {Q : H67Source U} (C : ExchangeFamily Q) : Prop :=
  ExchangedSeamIncidence (exchangedTriads C)

def chosenSeamReads (S : ChunkSystem U) (h : ExchangedSeamIncidence S.Z)
    (D : SeamPastingInput (flowSystem S)) : AllSeamReads (flowSystem S) D :=
  (allSeamsAdapter_holds S h D).some

def SeamPastingLeaf (S : ChunkSystem U) (h : ExchangedSeamIncidence S.Z) : Prop :=
  ∃ D : SeamPastingInput (flowSystem S),
    ItineraryRemainder (flowSystem S) (chosenSeamReads S h D).mark D.stop

def ProductTrajectoryLeaf {Q : H67Source U} (C : ExchangeFamily Q) (inc : ExchangeIncidenceLeaf C)
    (cover : AmbientCoverLeaf C) (finite : LocalFinitenessLeaf C) : Prop :=
  LocalProductsLeaf C →
    ∃ p : ProductFamily C, SeamPastingLeaf (exchangeSystem C p cover finite) inc

def H67Leaves (Q : H67Source U) : Prop :=
  ∃ (C : ExchangeFamily Q) (inc : ExchangeIncidenceLeaf C)
    (cover : AmbientCoverLeaf C) (finite : LocalFinitenessLeaf C),
    ProductTrajectoryLeaf C inc cover finite

theorem itinerary_of_leaves {Q : H67Source U} (h : H67Leaves Q) :
    ∃ (C : ExchangeFamily Q) (p : ProductFamily C)
      (cover : AmbientCoverLeaf C) (finite : LocalFinitenessLeaf C),
      ExchangeIncidenceLeaf C ∧ Nonempty (Itinerary (flowSystem (exchangeSystem C p cover finite))) := by
  obtain ⟨C, inc, cover, finite, traj⟩ := h
  obtain ⟨p, D, rem⟩ := traj (localProducts_of_source C)
  let S := exchangeSystem C p cover finite
  exact ⟨C,p,cover,finite,inc,⟨itineraryOfSeams (chosenSeamReads S inc D) rem⟩⟩

variable [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ, Euclidean4) ∞ P]
  {R : OriginalRealization U}

theorem h7Target_of_sourceLeaves {Q : H67Source U} (h : H67Leaves Q) : H7TargetR3 R := by
  have : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Euclidean4 P
  obtain ⟨C,p,cov,fin,_,⟨L⟩⟩ := itinerary_of_leaves h
  obtain ⟨D,_⟩ := chunkTrajectoryBridgeTarget_holds (flowSystem (exchangeSystem C p cov fin)) L
  exact ⟨D⟩

end Poincare4D.H7S.R3
