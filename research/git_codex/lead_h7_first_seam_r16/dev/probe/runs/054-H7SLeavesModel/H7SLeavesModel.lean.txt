import H7SFrame
import H7SModelItinerary

noncomputable section
open Set Topology TopologicalSpace
namespace Poincare4D.H7S.Model

open Section10Skeleton Section10H6

/-- The model uses actual transported and certified triads with the original
closed exchange equations. The witness is indexed by the model exchange. -/
structure ModelExchangeChunk (i : ℕ) where
  triad : RelTriad modelU
  exchange : triad.carrier =
    exchangedCarrier (modelPre i) (modelRemoved i) (modelRemoved (i + 1))
  certificate : TopCertificate triad
  product : TriadProduct triad

def threeChunkSource : H67Source modelU where
  Chunk := ModelExchangeChunk
  triad := fun _ c => c.triad
  certificate := fun _ c => c.certificate
  products := fun _ c => ⟨c.product⟩

def threeChunkFamily : ExchangeFamily threeChunkSource :=
  fun i => ⟨rawTriad i, modelExchange i, rawCert i, rawProd i⟩

theorem h67Leaves_three_chunks : H67Leaves threeChunkSource := by
  refine ⟨threeChunkFamily, modelIncidence, rawSystem.cover, rawSystem.locallyFinite, ?_⟩
  intro _
  refine ⟨rawProd, modelPasting, ?_⟩
  let A := chosenSeamReads rawSystem modelIncidence modelPasting
  change ItineraryRemainder system A.mark modelStops
  rw [modelAdapter_marks A]
  exact modelRemainder

theorem h67Leaves_populated_seams :
    H67Leaves threeChunkSource ∧
      (∀ i < 3, ((exchangedTriads threeChunkFamily i).carrier).Nonempty) ∧
      ((system.Z 0).upper ∩ (system.Z 1).lower).Nonempty ∧
      ((system.Z 2).upper ∩ (system.Z 1).lower).Nonempty ∧
      (interior (modelRemoved 1)).Nonempty :=
  ⟨h67Leaves_three_chunks, exchangedChain_nonvacuous.2.1, both_flow_seams.1,
    both_flow_seams.2, exchangedChain_nonvacuous.2.2.2.2.1⟩

/-- Exercise the frame and the unchanged H7 consumer on the populated chain. -/
theorem threeChunk_blockCharts_of_leaves :
    Nonempty (CompactBlockStage.CompactBlockCharts Ambient (Base × unitInterval)) := by
  have : LocallyCompactSpace Base := ChartedSpace.locallyCompactSpace Euclidean4 Base
  obtain ⟨C, p, cover, finite, _, ⟨L⟩⟩ := itinerary_of_leaves h67Leaves_three_chunks
  obtain ⟨D, _⟩ := chunkTrajectoryBridgeTarget_holds (flowSystem (exchangeSystem C p cover finite)) L
  exact ⟨D⟩

end Poincare4D.H7S.Model
