import H67EndpointClocksR3
import H67BottomReadR3
import H67LiveAssemblyR3

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContDiff Manifold
namespace Poincare4D.H67.R3

open OriginalCountableMorseDecomposition Section10Skeleton Section10H6 ProperCobordism
open H1.Handle.H1F H2F H7S

variable {P : Type} [TopologicalSpace P] {U : Opens P}

theorem mem_physicalTop_iff (x : W U) :
    x ∈ range (top (U : Set P)) ↔ x.val.2 = 1 := by
  constructor
  · rintro ⟨p,rfl⟩
    rfl
  · intro e
    have h := x.property
    change x.val.2 < 1 ∨ x.val.1 ∈ U at h
    have hU := h.resolve_left (by rw [e]; exact lt_irrefl 1)
    exact ⟨⟨x.val.1,hU⟩, Subtype.ext (Prod.ext rfl e.symm)⟩

variable [T2Space P]

/-- The physical-clock specialization asks for no stop functions or clock
inequality witnesses. Its residuals are actual endpoint and mark conditions. -/
structure PhysicalTrajectoryGeometry (raw : ChunkSystem U)
    (inc : H7S.R3.ExchangedSeamIncidence raw.Z) where
  bottomRead : BottomReadLeaf (H7S.R3.flowSystem raw)
  topRead : TopClockReadLeaf (H7S.R3.flowSystem raw)
  roots : OddRootSourcesLeaf (H7S.R3.flowSystem raw)
  bases : EvenEndpointBaseAgreement (H7S.R3.flowSystem raw)
  evenRoot : EvenLowerPhysicalLeaf (H7S.R3.flowSystem raw)
  continuation : EvenNonTopHasExit (H7S.R3.flowSystem raw)
  sides : NormalizedSideAgreement (H7S.R3.flowSystem raw)
    (RootedSeamReads raw inc (physicalStops _) bottomRead roots
      (physicalStops_evenAgreement _ bases)).mark (finalStops _ (physicalStops _))
  unique : RemainingMarkCollisions (H7S.R3.flowSystem raw)
    (RootedSeamReads raw inc (physicalStops _) bottomRead roots
      (physicalStops_evenAgreement _ bases)).mark (finalStops _ (physicalStops _))

def rootedGeometry_of_physical {raw : ChunkSystem U} {inc : H7S.R3.ExchangedSeamIncidence raw.Z}
    (G : PhysicalTrajectoryGeometry raw inc) : RootedTrajectoryGeometry raw inc where
  stop := physicalStops _
  bottomRead := G.bottomRead
  roots := G.roots
  agreement := physicalStops_evenAgreement _ G.bases
  evenRoot := G.evenRoot
  positive := physicalStops_positive _ G.bottomRead
  incomingBeforeOne := physicalStops_incoming_before_one _ G.topRead
  exits := physicalStops_exits _ G.continuation
  sides := G.sides
  unique := G.unique

theorem seamPasting_of_physical {raw : ChunkSystem U} {inc : H7S.R3.ExchangedSeamIncidence raw.Z}
    (G : PhysicalTrajectoryGeometry raw inc) : H7S.R3.SeamPastingLeaf raw inc :=
  seamPastingLeaf_of_rootedGeometry (rootedGeometry_of_physical G)

variable [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ, Euclidean4) ∞ P]
  {seed : OriginalRealization U} {O : AnchoredOutput seed} {w : Windows O}

theorem topRead_of_H2_marks (S : ChunkSystem U) (selection : E1SelectionR2 w)
    (marks : ∀ i, ZFaceSideOrientationR3 w i (S.Z i)) :
    TopClockReadLeaf (H7S.R3.flowSystem S) := by
  intro i x hc ht
  have htop := (mem_physicalTop_iff x).mpr ht
  have hr : x ∈ (S.Z i).carrier :=
    oriented_carrier H7S.R3.flipEven i (S.Z i) ▸ hc
  have hp := first_parity_of_e1R2 selection i
  change x ∈ (orientedTriad H7S.R3.flipEven i (S.Z i)).upper
  by_cases he : i % 2 = 0
  · have hu : x ∈ (S.Z i).upper ∩ cylinderBoundary U := by
      rw [(marks i).upper_physical]
      exact ⟨hr, by simpa [Windows.upperEnd, hp, he, topFace] using htop⟩
    simpa only [orientedTriad, ite_eq_right (H7S.R3.even_unflipped i he)] using hu.1
  · have ho : i % 2 = 1 := by omega
    have hl : x ∈ (S.Z i).lower ∩ cylinderBoundary U := by
      rw [(marks i).lower_physical]
      exact ⟨hr, by simpa [Windows.lowerEnd, hp, ho, topFace] using htop⟩
    simpa only [orientedTriad, ite_eq_left (H7S.R3.odd_flipped i he), flipTriad] using hl.1

end Poincare4D.H67.R3
