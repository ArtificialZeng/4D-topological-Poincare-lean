import R11FFramedCanonicalR3
import R11FHonestR3
import R11FLocalWindow

noncomputable section

namespace Poincare4D.R11F.R3

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5Port H2R5PortBridge H3 H45 H456

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {C : CanonicalReturns seed}

structure CanonicalMinusTransport (b : CanonicalBAction C) where
  belt : ∀ i, (canonicalR3World C).M i → C(Sphere2,W U)
  flow : ∀ i c, TransportSegment (canonicalR3World C).flow (minusSource (canonicalR3World C) b i c)
    (belt i c)
  level : ∀ i c, range (belt i c) ⊆ (canonicalR3World C).level i

/-- The actual open signed comparison, after removing translated-domain
and propagated-regularity requirements by the native local flow laws. -/
def CanonicalPlusComparison (b : CanonicalBAction C) :=
  ∀ i c, OriginalSegmentBracket C.joint.flowExport (plusSource (canonicalR3World C) b i c)
    (H3.dir i) (lowerObstacles C.h3.toR3 i) (C.h3.toR3.T.M2 i)

def canonicalWindowsOfMoved (b : CanonicalBAction C)
    (minus : CanonicalMinusTransport b) (plus : CanonicalPlusComparison b) :
    BeltWindowsR3 (canonicalR3World C) b where
  honest := honestBeltOfPackage C.h3
  honest_range := honestBeltOfPackage_range C.h3
  honest_level := honestBeltOfPackage_level C.h3
  minus := minus.belt
  minus_flow := minus.flow
  minus_level := minus.level
  plus_window i c :=
    let L := plus i c
    { band := L.band (((b.Bmove i).map 1).symm.continuous.comp
        ((canonicalR3World C).rawA i c).continuous)
      levelHeight := L.levelHeight
      direction := L.direction
      score_read := fun _ _ => rfl }

def CanonicalMovedEmbedding {b : CanonicalBAction C}
    (L : BeltWindowsR3 (canonicalR3World C) b) : Prop :=
  ∀ i (a : (canonicalR3World C).P i ⊕ (canonicalR3World C).M i),
    IsEmbedding (L.belts.belt i (Sum.inr a))

def CanonicalMovedPairing {b : CanonicalBAction C} (x : CanonicalXSide C b)
    (L : BeltWindowsR3 (canonicalR3World C) b) : Prop :=
  ∀ i k (a : (canonicalR3World C).P i ⊕ (canonicalR3World C).M i),
    let G := canonicalR3World C
    let col : G.Column i := Sum.inr a
    let D := G.movedD x i k
    let A := G.movedA b i col
    D ∩ range (L.belts.belt i col) = D ∩ A ∧
      (G.matching i k = col → ∀ p, D ∩ A = {p} →
        G.transverse i (range (L.belts.belt i col)) D p)

theorem canonicalEmbedding_of_moved {b : CanonicalBAction C}
    (minus : CanonicalMinusTransport b) (plus : CanonicalPlusComparison b)
    (hem : CanonicalMovedEmbedding (canonicalWindowsOfMoved b minus plus)) :
    ∀ i a, IsEmbedding ((canonicalWindowsOfMoved b minus plus).belts.belt i a) := by
  intro i a
  rcases a with j | a
  · exact honestBeltOfPackage_embedding C.h3 i j
  · exact hem i a

theorem canonicalPairing_of_moved {b : CanonicalBAction C} (x : CanonicalXSide C b)
    (minus : CanonicalMinusTransport b) (plus : CanonicalPlusComparison b)
    (hc : CanonicalMovedPairing x (canonicalWindowsOfMoved b minus plus)) :
    FinalPairingR3 (canonicalR3World C) x (canonicalWindowsOfMoved b minus plus).belts := by
  intro i k a
  rcases a with j | a
  · exact canonical_honest_pairing b x i k j
  · exact hc i k a

/-- The R3 assembly on every supplied canonical H3/H4 package. The honest
belt, its embedding and level, and its partner pairing are all constructed. -/
theorem canonical_h5_of_h4_framing_R3_universal (C : CanonicalReturns seed)
    (M : H4BoundaryPhaseReads C.h3 C.h4)
    (framing : H4WhitneyFramingLeaf C.h3 C.h4 M)
    (geometry : CanonicalCalibratedAtlasInputs C M)
    (rooms : CanonicalRooms C (canonicalChartsOfH4Framing C M framing geometry))
    (moves : CanonicalExtensions C (canonicalChartsOfH4Framing C M framing geometry))
    (minus : CanonicalMinusTransport moves.b.side)
    (plus : CanonicalPlusComparison moves.b.side)
    (hem : CanonicalMovedEmbedding (canonicalWindowsOfMoved moves.b.side minus plus))
    (hc : CanonicalMovedPairing moves.x.side (canonicalWindowsOfMoved moves.b.side minus plus)) :
    Nonempty (CanonicalH5OutputR3 C) :=
  canonical_h5_of_leaves_R3 C (canonicalChartsOfH4Framing C M framing geometry) rooms moves
    (canonicalWindowsOfMoved moves.b.side minus plus) (canonicalEmbedding_of_moved minus plus hem)
    (canonicalPairing_of_moved moves.x.side minus plus hc)

end Poincare4D.R11F.R3
