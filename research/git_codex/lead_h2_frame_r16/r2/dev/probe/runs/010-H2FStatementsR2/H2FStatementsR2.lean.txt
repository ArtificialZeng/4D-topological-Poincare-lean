import H2FCollarsR2
import H2FDiagramR2

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open DifferentialGeometry.Topology NativeComparisonTransport B2S
open CompactTriadInterface (Handle triadModel)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {O : AnchoredOutput seed} {w : Windows O} {L : Layout w} {S : SlabLayout L}

/-- Q1. Keep selection zero, forward windows and odd Q width. Match the
every-chunk parity used by the H3 cellular and flow directions. -/
def E1SelectionR2 (w : Windows O) : Prop :=
  E1Selection w ∧ ∀ i, w.select i % 2 = i % 2

/-- Q1. Optional input to the H6 literal shared-frontier route to ChunkSystem.cover
and Itinerary.continuation. These consumers can also be supplied by separate
cover and shared-face witnesses. R2 H2 itself uses neither. -/
def H6ConsecutiveWindows (w : Windows O) : Prop :=
  ∀ i, w.finish i = w.first (i+1)

/-- Q2. The fixed-collar representatives of the pre-rounding unions and
actual slab footprints. F:3586–3592,3652–3654,3683–3693,3712–3715. -/
def A2TargetR2 (L : Layout w) (S : SlabLayout L) (E : ∀ i, SlabPushR2 S i) : Prop :=
  (∃ i, ((S.Yslabs i).away.carrier \ w.Y i).Nonempty) ∧
  ∀ i,
    (L.Yplus i).carrier = range (E i).Ymap ∪ (S.Yslabs i).carrier ∧
    (L.Qplus i).carrier = range (E i).Qmap ∪ (S.Qslabs i).carrier ∧
    (L.Z i).carrier = range (fun x : w.whole i => (E i).push (1,x)) ∪
      ((S.Yslabs i).carrier ∪ (S.Qslabs i).carrier) ∧
    Disjoint (range (fun x : w.whole i => (E i).push (1,x)))
      (interior ((S.Yslabs i).carrier ∪ (S.Qslabs i).carrier)) ∧
    (S.Yslabs i).toward.carrier ⊆ w.Q i ∧
    SlabOn (S.Yslabs i).awayCarved (w.lowerEnd i) ∧
    SlabOn (S.Yslabs i).towardCarved (w.upperEnd i) ∧
    SlabOn (S.Qslabs i).awayCarved (w.upperEnd i) ∧
    SlabOn (S.Qslabs i).towardCarved (w.upperEnd i)

def Pi1ZeroMapR2 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (m : C(X,Y)) : Prop :=
  ∀ (x : X) (a : FundamentalGroup X x), FundamentalGroup.map m x a = 1

/-- Q2. F:3639–3662,3687–3690. The carrier map is the prescribed push,
and each face map is the push followed by its corner retraction. -/
def B1TargetR2 (L : Layout w) {S : SlabLayout L} {E : ∀ i, SlabPushR2 S i}
    (I : ∀ i, SlabFaceMapsR2 (E i)) : Prop :=
  ∀ i, (∀ y : w.Y i, Subsingleton (FundamentalGroup (w.Y i) y)) ∧
    Pi1ZeroMapR2 (I i).carrier ∧ Pi1ZeroMapR2 (I i).lower ∧ Pi1ZeroMapR2 (I i).upper ∧
    Pi1Data (L.Yplus i) ∧ Pi1Data (L.Qplus i)

/-- Q3. F:3577–3584,3663–3664,3712–3715. The one-cell adjunction
starts after extending the before cut by its actual product collar. -/
def B3aTargetR2 {Z : RelTriad U} {A : RoundedInput Z} {S : MorseState A.boundaryData}
    (M : MorsePresentationR2 S) : Prop :=
  ∀ p : Crit S, Nonempty (CollaredAttachedCutR2 (M.cut p))

/-- Q3. Compare the height on the smooth time-one opening. A3 fixes
horizontal levels on the opened marks. It gives no level identity at the
unopened core points, so a flow export must supply the rescaling there. -/
def B3bTargetR2 {Z : RelTriad U} {A : RoundedInput Z} {S : MorseState A.boundaryData}
    (M : MorsePresentationR2 S) : Prop :=
  ContMDiff triadModel nativeModel ∞ (fun x => M.core.opening.push (1,x)) ∧
  (∀ x, S.f (M.core.opening.push (1,x)) = M.core.canonical.triad.regular.height x) ∧
  ∀ p : Crit S,
    (Index S p = 2 → ∃ j,
      M.core.canonical.twoTrace j = range (M.cut p).cell ∧
      M.core.canonical.final (M.core.canonical.twoCenter j) = p.val) ∧
    (Index S p = 3 → ∃ j,
      M.core.canonical.threeTrace j = range (M.cut p).cell ∧
      M.core.canonical.final (M.core.canonical.threeCenter j) = p.val)

/-- Q5. F:3683–3718. Keep the individual cell isotopies, confine them to
the interior relative to the outer side, and mark the only B/X contacts. -/
def D1TargetR2 (Z : RelTriad U) {Y B Q X : RelTriad U} {C : CanonicalPresentationR5 U}
    {K : SlidBody Y B C} {Qcore : CoreData Q} (V : ReorderedBody (X := X) K Qcore) : Prop :=
  D1Target Z V ∧
  B.carrier ∩ X.carrier ⊆ (B.upper ∩ X.lower) ∪ (B.side ∩ X.side) ∧
  (∀ j t (q : Handle 2), V.moveTwo j (t,q) ∈ Z.carrier \ Z.side) ∧
  (∀ j t (q : Handle 3), V.moveThree j (t,q) ∈ Z.carrier \ Z.side)

/-- Q6. The unresolved diagram data are a parameter of the actual E2 witness. -/
def E2TargetR2 (S : SlabLayout L) (labels : Diagram106Labels) : Prop :=
  ∃ D : LegacySlabsR2 S labels, E2IncidenceR2 D

/-- Q7. Usual enlarged relative pair, with the same maps and classes. -/
def C3TargetR2 (B : BlueprintR21 O) : Prop :=
  classToTailTargetR21 B

/-- All R2 choices use the same anchored H1 output and preserve the
dependencies of the chosen native states, canonical cores, and slides. -/
structure FrameDataR2 (O : AnchoredOutput seed) (labels : Diagram106Labels) where
  windows : Windows O
  layout : Layout windows
  carving : SlabLayout layout
  push : ∀ i, SlabPushR2 carving i
  faceMaps : ∀ i, SlabFaceMapsR2 (push i)
  diagram : LegacySlabsR2 carving labels
  Yrounded : ∀ i, RoundedInput (layout.Yplus i)
  Qrounded : ∀ i, RoundedInput (layout.Qplus i)
  Ystate : ∀ i, MorseState (Yrounded i).boundaryData
  Qstate : ∀ i, MorseState (Qrounded i).boundaryData
  Ynative : ∀ i, MorsePresentationR2 (Ystate i)
  Qnative : ∀ i, MorsePresentationR2 (Qstate i)
  basis : ∀ i, CarriedBasis windows i
  B : ∀ i, SlidBody (layout.Yplus i) (layout.B i) (Ynative i).core.canonical
  X : ∀ i, ReorderedBody (X := layout.X i) (B i) (Qnative i).core

structure FrameChecksR2 {labels : Diagram106Labels} (F : FrameDataR2 O labels) : Prop where
  e1Selection : E1SelectionR2 F.windows
  a1 : A1Target F.windows
  a2 : A2TargetR2 F.layout F.carving F.push
  a3 : A3Target F.layout F.Yrounded F.Qrounded
  e2 : E2IncidenceR2 F.diagram
  b1 : B1TargetR2 F.layout F.faceMaps
  b2Y : ∀ i, B2Target (F.Yrounded i) (F.Ystate i)
  b2Q : ∀ i, B2Target (F.Qrounded i) (F.Qstate i)
  b3aY : ∀ i, B3aTargetR2 (F.Ynative i)
  b3aQ : ∀ i, B3aTargetR2 (F.Qnative i)
  b3bY : ∀ i, B3bTargetR2 (F.Ynative i)
  b3bQ : ∀ i, B3bTargetR2 (F.Qnative i)
  c1 : C1Target F.windows F.basis
  c2 : ∀ i, C2Target (F.B i)
  rank : ∀ i, (F.basis i).rank = (F.B i).core.canonical.triad.filtration.three
  d1 : ∀ i, D1TargetR2 (F.layout.Z i) (F.X i)
  d2 : ∀ i, D2Target (F.X i)
  a4 : ∀ i, A4Target (F.B i).core (F.X i).core
  b4 : ∀ i, B4Target (F.B i).core (F.X i).core
  e1Between : ∀ i, E1Between F.windows i (F.B i).core (F.X i).core

def VerifiedFrameR2 {labels : Diagram106Labels} (F : FrameDataR2 O labels) : Prop :=
  FrameChecksR2 F

end Poincare4D.H2F
