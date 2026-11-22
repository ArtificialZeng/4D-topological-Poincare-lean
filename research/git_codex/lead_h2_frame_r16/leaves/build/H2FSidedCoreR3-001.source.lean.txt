import H2FSidedCarrierR3
import DifferentialGeometry.Topology.Handle.Manifold

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F.SidedCarrier

open H2R5 Section10Skeleton ProperCobordism NativeComparisonTransport
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Handle
open CompactTriadInterface (Corner5 triadModel)
open TriadContractR5.Cylinder (P X)
open TriadContractR51.Cylinder (noHandles51)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private def topSlice (p : P) : W fullCap := sidedFinal (p,1)

private theorem topSlice_smooth : ContMDiff (𝓡∂ 4) nativeModel ∞ topSlice :=
  sidedFinal_smooth.comp (TriadContractR5.ProductTopology.top_smooth (P := P))

private theorem topSlice_closedEmbedding : IsClosedEmbedding topSlice :=
  topSlice_smooth.continuous.isClosedEmbedding
    (fun a b h => congrArg Prod.fst (sidedFinal_injective h))

private theorem middle_eq_topSlice : sidedCore.trivialEquivalence.middleLevel = range topSlice := by
  ext x
  change (x ∈ sidedFinal '' ((fun z : X => z) '' {z : X | z.2 = 1})) ↔ _
  rw [Set.image_id']
  constructor
  · rintro ⟨⟨p,t⟩,ht,rfl⟩
    change t = 1 at ht
    exact ⟨p,by rw [ht]; rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨(p,1),rfl,rfl⟩

private def smoothTopSlice : SmoothFourPiece fullCap (range topSlice) := by
  let e := topSlice_closedEmbedding.isEmbedding.toHomeomorph.symm
  letI : ChartedSpace (EuclideanHalfSpace 4) (range topSlice) :=
    chartedSpaceOfHomeomorph e
  refine ⟨inferInstance,isManifoldOfHomeomorph (𝓡∂ 4) e,?_⟩
  have h := topSlice_smooth.comp
    (contMDiff_homeomorph_of_chartedSpaceOfHomeomorph e (𝓡∂ 4) ∞)
  convert h using 1
  funext x
  exact (congrArg Subtype.val
    (topSlice_closedEmbedding.isEmbedding.toHomeomorph.apply_symm_apply x)).symm

/-- NON-VACUOUS actual sided core and opening in a smooth capped ambient.
This uses the accepted zero-handle R5.1 body. -/
def sidedCoreData : CoreData sidedCore.imageTriad where
  canonical := sidedCore
  opening := sidedCore.trivialEquivalence
  middle := middle_eq_topSlice.symm ▸ smoothTopSlice

theorem sidedCoreData_nonempty : Nonempty (CoreData sidedCore.imageTriad) :=
  ⟨sidedCoreData⟩

end Poincare4D.H2F.SidedCarrier
