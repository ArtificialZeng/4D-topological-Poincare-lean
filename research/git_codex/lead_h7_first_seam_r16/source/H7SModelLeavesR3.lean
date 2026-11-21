import H7SModelItineraryR3
import H7SFrameR3
import H7SLeavesModel

/-! Keep the three literal exchanged carrier equations from the accepted
model and read them under the new raw parity. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Poincare4D.H7S.R3.Model

open Section10Skeleton Section10H6
open Poincare4D.H7S.Model (Base modelU Ambient modelExchange modelRemoved)

def threeChunkFamily : ExchangeFamily H7S.Model.threeChunkSource :=
  fun i => ⟨rawTriad i, (same_carrier i).trans (modelExchange i), rawCert i, rawProd i⟩

theorem h67Leaves_three_chunks : H67Leaves H7S.Model.threeChunkSource := by
  refine ⟨threeChunkFamily, modelIncidence, rawSystem.cover, rawSystem.locallyFinite, ?_⟩
  intro _
  refine ⟨rawProd, modelPasting, ?_⟩
  let A := chosenSeamReads rawSystem modelIncidence modelPasting
  change ItineraryRemainder system A.mark modelStops
  rw [modelAdapter_marks A]
  exact modelRemainder

theorem h67Leaves_populated_seams :
    H67Leaves H7S.Model.threeChunkSource ∧
      (∀ i < 3, ((exchangedTriads threeChunkFamily i).carrier).Nonempty) ∧
      ((system.Z 0).upper ∩ (system.Z 1).lower).Nonempty ∧
      ((system.Z 2).upper ∩ (system.Z 1).lower).Nonempty ∧
      (interior (modelRemoved 1)).Nonempty := by
  have hp (i : ℕ) (hi : i < 3) : ((exchangedTriads threeChunkFamily i).carrier).Nonempty := by
    change (rawTriad i).carrier.Nonempty
    rw [same_carrier]
    exact H7S.Model.h67Leaves_populated_seams.2.1 i hi
  exact ⟨h67Leaves_three_chunks, hp, both_model_seams.1, both_model_seams.2,
    H7S.Model.h67Leaves_populated_seams.2.2.2.2⟩

theorem threeChunk_blockCharts_of_leaves :
    Nonempty (CompactBlockStage.CompactBlockCharts Ambient (Base × unitInterval)) := by
  have : LocallyCompactSpace Base := ChartedSpace.locallyCompactSpace Euclidean4 Base
  obtain ⟨C,p,cov,fin,_,⟨L⟩⟩ := itinerary_of_leaves h67Leaves_three_chunks
  obtain ⟨D,_⟩ := chunkTrajectoryBridgeTarget_holds (flowSystem (exchangeSystem C p cov fin)) L
  exact ⟨D⟩

end Poincare4D.H7S.R3.Model
