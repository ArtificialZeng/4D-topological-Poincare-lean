import H7SItineraryR2
import H6CModelFinish
import H1FAnchoredRealization

/-! Frozen H6–H7 leaves. The exchange type keeps each actual H456 witness
indexed by its own action and index. The same interface also admits the
certified three-chunk model. -/
noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.H7S

open Section10Skeleton Section10H6
open OriginalCountableMorseDecomposition H1.Handle.H1F

variable {P : Type} [TopologicalSpace P] {U : Opens P}

/-- A source of exchanged witnesses and their intrinsic local H6 products. -/
structure H67Source (U : Opens P) where
  Chunk : ℕ → Type
  triad : ∀ i, Chunk i → RelTriad U
  certificate : ∀ i (x : Chunk i), TopCertificate (triad i x)
  products : ∀ i (x : Chunk i), Nonempty (TriadProduct (triad i x))

abbrev ExchangeFamily (Q : H67Source U) := ∀ i, Q.Chunk i

def exchangedTriads {Q : H67Source U} (C : ExchangeFamily Q) : ℕ → RelTriad U :=
  fun i => Q.triad i (C i)

/-- H1–H5 supply the action. H6 collared exchange geometry still owes
this relation on the original H456 witnesses. -/
def ExchangeIncidenceLeaf {Q : H67Source U} (C : ExchangeFamily Q) : Prop :=
  ExchangedSeamIncidence (exchangedTriads C)

/-- The exchanged carriers cover the same ambient W. -/
def AmbientCoverLeaf {Q : H67Source U} (C : ExchangeFamily Q) : Prop :=
  ∀ x : W U, ∃ i, x ∈ (exchangedTriads C i).carrier

def LocalFinitenessLeaf {Q : H67Source U} (C : ExchangeFamily Q) : Prop :=
  LocallyFinite (fun i => (exchangedTriads C i).carrier)

abbrev ProductFamily {Q : H67Source U} (C : ExchangeFamily Q) :=
  ∀ i, TriadProduct (exchangedTriads C i)

def LocalProductsLeaf {Q : H67Source U} (C : ExchangeFamily Q) : Prop :=
  Nonempty (ProductFamily C)

def exchangeSystem {Q : H67Source U} (C : ExchangeFamily Q) (p : ProductFamily C)
    (cover : AmbientCoverLeaf C) (finite : LocalFinitenessLeaf C) : ChunkSystem U where
  Z := exchangedTriads C
  certificate := fun i => Q.certificate i (C i)
  product := p
  cover := cover
  locallyFinite := finite

section Pasting
variable [T2Space P]

/-- The existing all-seam theorem determines the lower marks to which the
remainder applies. Each branch uses the same products and the same pasting input. -/
def chosenSeamReads (S : ChunkSystem U) (h : ExchangedSeamIncidence S.Z)
    (D : SeamPastingInput (flowSystem S)) : AllSeamReads (flowSystem S) D :=
  (allSeamsAdapter_holds S h D).some

def ItineraryRemainderLeaf (S : ChunkSystem U) (h : ExchangedSeamIncidence S.Z)
    (D : SeamPastingInput (flowSystem S)) : Prop :=
  ItineraryRemainder (flowSystem S) (chosenSeamReads S h D).mark D.stop

/-- A single closed-pasting input for all seams, with the physical-end,
reachability, side-clock and injectivity remainder for its output. -/
def SeamPastingLeaf (S : ChunkSystem U) (h : ExchangedSeamIncidence S.Z) : Prop :=
  ∃ D : SeamPastingInput (flowSystem S), ItineraryRemainderLeaf S h D

/-- H6 supplies local product existence. The trajectory producer selects a
compatible family of those products along with the pasting and remainder.
This records no fixed global choice of product charts. -/
def ProductTrajectoryLeaf {Q : H67Source U} (C : ExchangeFamily Q) (inc : ExchangeIncidenceLeaf C)
    (cover : AmbientCoverLeaf C) (finite : LocalFinitenessLeaf C) : Prop :=
  LocalProductsLeaf C →
    ∃ p : ProductFamily C, SeamPastingLeaf (exchangeSystem C p cover finite) inc

/-- One exchange family simultaneously witnesses every H6–H7 leaf. -/
def H67Leaves (Q : H67Source U) : Prop :=
  ∃ (C : ExchangeFamily Q) (inc : ExchangeIncidenceLeaf C)
    (cover : AmbientCoverLeaf C) (finite : LocalFinitenessLeaf C),
    ProductTrajectoryLeaf C inc cover finite

end Pasting

section Anchored

open H2R5 (BlueprintCore)
open H2R5Port H2R5PortBridge H456.PortH6

variable [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ, Euclidean4) ∞ P]

/-- The live H456 port on the one realization selected at the H1 entry.
All fields are existing typed H2–H5 objects. -/
structure AnchoredH56 (seed : OriginalRealization U) where
  ends : Section10SkeletonR2.ImprovedEndsR2 (anchoredOriginalRealization seed)
  blueprint : BlueprintCore ends
  middle : RawMiddle blueprint
  normalized : PassNormalization middle
  configuration : PostPassConfiguration normalized
  towers : PostPassTowers normalized configuration
  requests : RequestFamily normalized configuration towers
  returned : ReturnedFamilyR3 requests.toLegacy
  motion : PrescribedMotionR3 returned
  action : WhitneyActionR3 (normalized.toLegacy towers) returned motion
  live : ActionR4 action

def AnchoredH56.source {seed : OriginalRealization U} (A : AnchoredH56 seed) : H67Source U where
  Chunk := ExchangedChunkR4 A.live
  triad := fun _ x => x.triad
  certificate := fun _ x => x.certificate
  products := fun _ x => cancellationProductTarget_holds x.triad x.certificate x.presentation

/-- The family-level H6 incidence output after local products and carrier
conditions are supplied. The witness uses the original R4 record. -/
def LiveCertifiedIncidenceLeaf {seed : OriginalRealization U} (A : AnchoredH56 seed) : Prop :=
  ∃ Cc : CertifiedChunksR4 A.live, ExchangedSeamIncidence (fun i => (Cc.chunk i).triad)

/-- Actual producer for one anchored seed, before universal quantification over
the terminal's own realizations. -/
def AnchoredH67Leaf (seed : OriginalRealization U) : Prop :=
  ∃ A : AnchoredH56 seed, H67Leaves A.source

end Anchored
end Poincare4D.H7S
