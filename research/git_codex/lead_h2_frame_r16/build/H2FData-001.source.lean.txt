import H2R5LemmasR21
import H1FAnchoredRealization
import B2CStatementsR2
import C2AMain

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open NativeComparisonTransport H2R5
open H1.Handle.H1F (anchoredOriginalRealization)
open CompactTriadInterface (Corner5 triadModel)
open DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

abbrev AnchoredOutput (seed : OriginalRealization U) :=
  H1.H1Output (anchoredOriginalRealization seed)

variable {seed : OriginalRealization U}

/-- The three original cut indices and the possibly larger provenance bracket.
The first cut is selected from the actual buffered sequence supplied by H1. -/
structure Windows (O : AnchoredOutput seed) where
  select : ℕ → ℕ
  middle : ℕ → ℕ
  finish : ℕ → ℕ
  low : ℕ → ℕ
  high : ℕ → ℕ

def Windows.first {O : AnchoredOutput seed} (w : Windows O) (i : ℕ) : ℕ :=
  O.ends.selected.index (w.select i)

abbrev tail {O : AnchoredOutput seed} (_w : Windows O) := O.ends.raw.tail

def Windows.Y {O : AnchoredOutput seed} (w : Windows O) (i : ℕ) : Set (W U) :=
  tail w (w.first i) \ interior (tail w (w.middle i))

def Windows.Q {O : AnchoredOutput seed} (w : Windows O) (i : ℕ) : Set (W U) :=
  tail w (w.middle i) \ interior (tail w (w.finish i))

def Windows.whole {O : AnchoredOutput seed} (w : Windows O) (i : ℕ) : Set (W U) :=
  tail w (w.first i) \ interior (tail w (w.finish i))

def bottomFace (U : Opens P) : Set (W U) := range (bottom (U : Set P))
def topFace (U : Opens P) : Set (W U) := range (top (U : Set P))
def cylinderBoundary (U : Opens P) : Set (W U) := bottomFace U ∪ topFace U

def Windows.lowerEnd {O : AnchoredOutput seed} (w : Windows O) (i : ℕ) : Set (W U) :=
  if w.first i % 2 = 1 then topFace U else bottomFace U

def Windows.upperEnd {O : AnchoredOutput seed} (w : Windows O) (i : ℕ) : Set (W U) :=
  if w.first i % 2 = 1 then bottomFace U else topFace U

/-- Closed versions of the two faces in the construction of Y. -/
def Windows.Ylower {O : AnchoredOutput seed} (w : Windows O) (i : ℕ) : Set (W U) :=
  (w.Y i ∩ w.lowerEnd i) ∪ frontier (tail w (w.first i))

def Windows.Yupper {O : AnchoredOutput seed} (w : Windows O) (i : ℕ) : Set (W U) :=
  (w.Y i ∩ w.upperEnd i) ∪ frontier (tail w (w.middle i))

/-- Chart data on a specified literal subset of W; the subtype is the carrier. -/
structure CorneredPiece (S : Set (W U)) where
  charts : ChartedSpace Corner5 S
  manifold : letI := charts; IsManifold triadModel ∞ S
  inclusion_smooth : letI := charts;
    ContMDiff triadModel nativeModel ∞ (Subtype.val : S → W U)
  inclusion_tangent : letI := charts; ∀ x : S,
    Injective (mfderiv triadModel nativeModel (Subtype.val : S → W U) x)

structure UnroundedShell (S corners : Set (W U)) where
  piece : CorneredPiece S
  compact : IsCompact S
  nonempty : (interior S).Nonempty
  corner_eq : letI := piece.charts;
    ∀ x : S, ((chartAt Corner5 x x).1.val 0 = 0 ∧
      (chartAt Corner5 x x).2.val 0 = 0) ↔ x.val ∈ corners

/-- The marked candidates all live in the same capped cylinder. The A2/C2/D1
predicates say which actual subsets the candidates must realize. -/
structure Layout {O : AnchoredOutput seed} (w : Windows O) where
  Yplus : ℕ → RelTriad U
  Qplus : ℕ → RelTriad U
  Z : ℕ → RelTriad U
  B : ℕ → RelTriad U
  X : ℕ → RelTriad U

structure SlabPair (K : BoundaryCollar U) where
  away : RelTriad U
  toward : RelTriad U
  awayCarved : CarvedSlab K away
  towardCarved : CarvedSlab K toward

def SlabPair.carrier {K : BoundaryCollar U} (S : SlabPair K) : Set (W U) :=
  S.away.carrier ∪ S.toward.carrier

structure SlabLayout {O : AnchoredOutput seed} {w : Windows O} (_L : Layout w) where
  collar : BoundaryCollar U
  Yslabs : ℕ → SlabPair collar
  Qslabs : ℕ → SlabPair collar

/-- Prescribed collar data on a real rounded chunk. The open seed region is
retained along with the admissibility demanded by the B2 repair. -/
structure RoundedInput (Z : RelTriad U) where
  piece : CorneredPiece Z.carrier
  lowerCollar : letI := piece.charts; CompactTriadInterface.CollaredFace Z.carrier {x | x.val ∈ Z.lower}
  upperCollar : letI := piece.charts; CompactTriadInterface.CollaredFace Z.carrier {x | x.val ∈ Z.upper}
  sideCollar : letI := piece.charts; CompactTriadInterface.CollaredFace Z.carrier {x | x.val ∈ Z.side}
  side_nonempty : Z.side.Nonempty
  boundaryData : B2S.BoundaryData Z
  admissible : B2S.AdmissibleInput Z boundaryData
  seedRoom : (interior Z.carrier \ closure boundaryData.N).Nonempty

/-- The class representative lives in the actual smaller unrounded pair. -/
structure CarriedBasis {O : AnchoredOutput seed} (w : Windows O) (i : ℕ) where
  rank : ℕ
  basis : Module.Basis (Fin rank) ℤ
    (integralRelativeHomology 3 (tailLower O.ends.raw (w.first i)))

def Windows.YLowerInTail {O : AnchoredOutput seed} (w : Windows O) (i : ℕ) :
    Set (w.Y i) :=
  {x | (⟨x.val, x.property.1⟩ : tail w (w.first i)) ∈ tailLower O.ends.raw (w.first i)}

def Windows.YToTail {O : AnchoredOutput seed} (w : Windows O) (i : ℕ) :
    C(w.Y i, tail w (w.first i)) :=
  inc (w.Y i) (tail w (w.first i)) sdiff_subset

/-- Canonical data on a marked final piece. The smooth structure on the opened
middle is the remaining geometric input to the legacy sphere record. -/
structure CoreData (Z : RelTriad U) where
  canonical : CanonicalPresentationR5 U
  opening : CollarSlabEquivalence canonical Z
  middle : SmoothFourPiece U opening.middleLevel

/-- Legacy labels in Diagram 10.6. Each endpoint is explicitly a face-region
in the whole piece or one of its six actual slabs. -/
structure LegacySlabs {O : AnchoredOutput seed} {w : Windows O} {L : Layout w}
    (S : SlabLayout L) where
  slabs : ℕ → Fin 6 → RelTriad U
  carved : ∀ i s, CarvedSlab S.collar (slabs i s)
  source : Fin 3 → ℕ → Set (W U)
  target : Fin 3 → ℕ → Set (W U)
  seven : ∀ f i, SevenDeath (source f i) (target f i)
  source_in : ∀ f i, source f i ⊆ (L.Z i).boundary ∪ ⋃ s, (slabs i s).boundary
  target_in : ∀ f i, target f i ⊆ (L.Z i).boundary ∪ ⋃ s, (slabs i s).boundary

end Poincare4D.H2F
