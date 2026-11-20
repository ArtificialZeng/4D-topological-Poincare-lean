import H2FData

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open CompactTriadInterface (Foot Handle)
open H2.C2Algebra (ColOp colOpsMatrix)
open B2S (BoundaryData MorseState Crit Index)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

structure SlabInclusions {seed : OriginalRealization U} {O : AnchoredOutput seed}
    {w : Windows O} (L : Layout w) where
  carrier : ∀ i, w.Y i ⊆ (L.Yplus i).carrier
  lower : ∀ i, w.Ylower i ⊆ (L.Yplus i).lower
  upper : ∀ i, w.Yupper i ⊆ (L.Yplus i).upper

variable {Z : RelTriad U} {D : BoundaryData Z}

/-- A proposed cut about one actual critical point, retaining the literal
ambient foot and cell. The current cut is the union after the product part of
the passage has been incorporated in the attaching model. -/
structure NativeCut (S : MorseState D) (p : Crit S) where
  below : ℝ
  above : ℝ
  levels : 0 < below ∧ below < S.f p ∧ S.f p < above ∧ above < 1
  onlyCritical : ∀ q ∈ Crit S, S.f q ∈ Icc below above → q = p.val
  before : CanonicalPresentationR5 U
  before_eq : before.carrier = Z.carrier ∩ S.f ⁻¹' Iic below
  foot : C(Foot (Index S p), before.spaces.X)
  foot_embedding : IsClosedEmbedding foot
  foot_upper : ∀ q, foot q ∈ before.triad.faces.upper
  foot_away : ∀ q, foot q ∉ before.triad.sides.side
  cell : C(Handle (Index S p), W U)
  cell_embedding : IsClosedEmbedding cell
  seam : ∀ q : Foot (Index S p), cell q.val = before.final (foot q)
  carrier_eq : Z.carrier ∩ S.f ⁻¹' Iic above = before.carrier ∪ range cell

/-- A single sided R5.1 step, using the frozen one-layer adjunction and the
very same marked foot and native cell. -/
structure AttachedCut {S : MorseState D} {p : Crit S} (J : NativeCut S p) where
  after : CanonicalPresentationR5 U
  layer : TriadContractR3.Layer J.before.triad.faces after.triad.faces (Index S p) 1
  foot_eq : ∀ q, layer.attach (0,q) = J.foot q
  inclusion_eq : ∀ q, after.final (layer.inclusion q) = J.before.final q
  cell_eq : ∀ q, after.final (layer.cells (0,q)) = J.cell q
  carrier_eq : after.carrier = Z.carrier ∩ S.f ⁻¹' Iic J.above
  retain_side : MapsTo layer.inclusion J.before.triad.sides.side after.triad.sides.side

/-- Cut records and the full R5.1 presentation of the actual Morse state.
The matching predicates for the cuts and the height are separate leaves. -/
structure MorsePresentation (S : MorseState D) where
  cut : ∀ p : Crit S, NativeCut S p
  core : CoreData Z

def incidenceMatrix (C : CanonicalPresentationR5 U) :
    Matrix (Fin C.triad.filtration.two) (Fin C.triad.filtration.three) ℤ :=
  fun j k => C.triad.boundary (Pi.single k 1) j

/-- The algebraic operation list acts on the original native three-handles. -/
structure KernelChange (C : CanonicalPresentationR5 U) where
  ops : List (ColOp C.triad.filtration.three)
  rank : ℕ
  rank_le : rank ≤ C.triad.filtration.three
  inverse : Matrix (Fin C.triad.filtration.three) (Fin C.triad.filtration.three) ℤ
  right_inv : colOpsMatrix ops * inverse = 1
  left_inv : inverse * colOpsMatrix ops = 1
  kernel : ∀ v, (incidenceMatrix C).mulVec v = 0 ↔
    ∃ a : Fin C.triad.filtration.three → ℤ,
      (∀ j : Fin C.triad.filtration.three, rank ≤ j.val → a j = 0) ∧
      v = (colOpsMatrix ops).mulVec a

/-- The actual changed Y⁺ body, its intermediate presentations, and the
chosen B subbody. The C2 predicate fixes which handles were retained. -/
structure SlidBody (Y B : RelTriad U) (C : CanonicalPresentationR5 U) where
  change : KernelChange C
  stages : Fin (change.ops.length + 1) → CanonicalPresentationR5 U
  stageTwo : ∀ j, Fin (stages j).triad.filtration.two ≃ Fin C.triad.filtration.two
  stageThree : ∀ j, Fin (stages j).triad.filtration.three ≃ Fin C.triad.filtration.three
  slid : CoreData Y
  core : CoreData B
  two : Fin core.canonical.triad.filtration.two ≃ Fin slid.canonical.triad.filtration.two
  three : Fin core.canonical.triad.filtration.three ≃ Fin change.rank
  slidThree : Fin slid.canonical.triad.filtration.three ≃ Fin C.triad.filtration.three
  slidTwo : Fin slid.canonical.triad.filtration.two ≃ Fin C.triad.filtration.two

def SlidBody.retained {Y B : RelTriad U} {C : CanonicalPresentationR5 U}
    (K : SlidBody Y B C) (j : Fin K.core.canonical.triad.filtration.three) :
    Fin K.slid.canonical.triad.filtration.three :=
  K.slidThree.symm ⟨K.three j, lt_of_lt_of_le (K.three j).isLt K.change.rank_le⟩

def SlidBody.remaining {Y B : RelTriad U} {C : CanonicalPresentationR5 U}
    (K : SlidBody Y B C) :=
  {j : Fin K.slid.canonical.triad.filtration.three // K.change.rank ≤ (K.slidThree j).val}

/-- Exact handle labels in the D1 reorder: all twos of Q⁺, and precisely the
threes of Q⁺ together with the unused threes of the slid Y⁺. -/
structure ReorderedBody {Y B Q X : RelTriad U} {C : CanonicalPresentationR5 U}
    (K : SlidBody Y B C) (Qcore : CoreData Q) where
  core : CoreData X
  two : Fin core.canonical.triad.filtration.two ≃ Fin Qcore.canonical.triad.filtration.two
  three : Fin core.canonical.triad.filtration.three ≃
    (Fin Qcore.canonical.triad.filtration.three ⊕ K.remaining)
  moveTwo : Fin core.canonical.triad.filtration.two → C(unitInterval × Handle 2, W U)
  moveThree : Fin core.canonical.triad.filtration.three → C(unitInterval × Handle 3, W U)

end Poincare4D.H2F
