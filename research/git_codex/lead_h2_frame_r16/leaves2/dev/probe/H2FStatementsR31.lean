import H2FB3AfterR3
import H2FStatementsR3

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open DifferentialGeometry.Topology NativeComparisonTransport B2S
open CompactTriadInterface (triadModel)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The relative filtration attaches precisely index-two and index-three cells. -/
def B3PositiveR31 {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
    (p : Crit S) : Prop := Index S p = 2 ∨ Index S p = 3

/-- A single normalized presentation of the given native state. All cut,
after-stage, and matching labels are data. B3a still supplies the actual
sided adjunction on these same pieces. -/
structure ChosenB3PresentationR31 {Z : RelTriad U} {A : RoundedInput Z}
    (S : MorseState A.boundaryData) where
  core : CoreData Z
  opening_smooth : ContMDiff triadModel nativeModel ∞ (fun x => core.opening.push (1,x))
  normalized : ∀ x, S.f (core.opening.push (1,x)) = core.canonical.triad.regular.height x
  cut : ∀ p : Crit S, B3PositiveR31 p → NativeCutR2 S p
  after : ∀ (p : Crit S) (_ : B3PositiveR31 p), CanonicalPresentationR5 U
  twoLabel : ∀ (p : Crit S) (_ : Index S p = 2), Fin core.canonical.triad.filtration.two
  threeLabel : ∀ (p : Crit S) (_ : Index S p = 3), Fin core.canonical.triad.filtration.three
  two_range : ∀ (p : Crit S) (h : Index S p = 2),
    range (cut p (Or.inl h)).cell ⊆ core.canonical.twoTrace (twoLabel p h)
  three_range : ∀ (p : Crit S) (h : Index S p = 3),
    range (cut p (Or.inr h)).cell ⊆ core.canonical.threeTrace (threeLabel p h)
  two_centre : ∀ (p : Crit S) (h : Index S p = 2),
    core.canonical.final (core.canonical.twoCenter (twoLabel p h)) = p.val
  three_centre : ∀ (p : Crit S) (h : Index S p = 3),
    core.canonical.final (core.canonical.threeCenter (threeLabel p h)) = p.val

variable {Z : RelTriad U} {A : RoundedInput Z} {MS : MorseState A.boundaryData}

/-- The one-cell layer must realize the specific after-stage already named
by the frame. Index zero uses the initial regular product of `core`, and
B2 excludes critical points of index zero in the assembled frame. -/
def B3aTargetR31 (M : ChosenB3PresentationR31 MS) : Prop :=
  ∀ (p : Crit MS) (hp : B3PositiveR31 p),
    ∃ E : CollaredAttachedCutR2 (M.cut p hp), E.after = M.after p hp

/-- The exact opening equation and the readouts of the two fixed label maps. -/
def B3bTargetR31 (M : ChosenB3PresentationR31 MS) : Prop :=
  (ContMDiff triadModel nativeModel ∞ (fun x => M.core.opening.push (1,x))) ∧
  (∀ x, MS.f (M.core.opening.push (1,x)) = M.core.canonical.triad.regular.height x) ∧
  (∀ (p : Crit MS) (h : Index MS p = 2),
    range (M.cut p (Or.inl h)).cell ⊆ M.core.canonical.twoTrace (M.twoLabel p h) ∧
    M.core.canonical.final (M.core.canonical.twoCenter (M.twoLabel p h)) = p.val) ∧
  ∀ (p : Crit MS) (h : Index MS p = 3),
    range (M.cut p (Or.inr h)).cell ⊆ M.core.canonical.threeTrace (M.threeLabel p h) ∧
    M.core.canonical.final (M.core.canonical.threeCenter (M.threeLabel p h)) = p.val

/-- The unfilled seam certificates on the already chosen positive cuts. -/
def NativeCutOnlyFootSupplyR31 (M : ChosenB3PresentationR31 MS) : Prop :=
  ∀ (p : Crit MS) (hp : B3PositiveR31 p), NativeCutOnlyFootR3 (M.cut p hp)

/-- The exact marks on the already chosen after-stages. -/
def ChosenAfterMarksSupplyR31 (M : ChosenB3PresentationR31 MS) : Prop :=
  ∀ (p : Crit MS) (hp : B3PositiveR31 p), SidedAfterMarksR3 (M.cut p hp) (M.after p hp)

variable {O : AnchoredOutput seed} {w : Windows O}

/-- Geometry already chosen by the caller is an index. Only remaining data
over that geometry can be supplied by this record. The call site is to use
the actual H2J.jointLayout, its slabs and its push. -/
structure FrameDataR31 (L : Layout w) (S : SlabLayout L)
    (push : ∀ i, SlabPushR2 S i) (labels : Diagram106Labels) where
  faceMaps : ∀ i, SlabFaceMapsR2 (push i)
  diagram : LegacySlabsR3 S labels
  Yrounded : ∀ i, RoundedInput (L.Yplus i)
  Qrounded : ∀ i, RoundedInput (L.Qplus i)
  Ystate : ∀ i, MorseState (Yrounded i).boundaryData
  Qstate : ∀ i, MorseState (Qrounded i).boundaryData
  Ynative : ∀ i, ChosenB3PresentationR31 (Ystate i)
  Qnative : ∀ i, ChosenB3PresentationR31 (Qstate i)
  basis : ∀ i, CarriedBasis w i
  B : ∀ i, SlidBody (L.Yplus i) (L.B i) (Ynative i).core.canonical
  X : ∀ i, ReorderedBody (X := L.X i) (B i) (Qnative i).core

variable {L : Layout w} {S : SlabLayout L} {push : ∀ i, SlabPushR2 S i}
  {labels : Diagram106Labels}

structure FrameChecksR31 (F : FrameDataR31 L S push labels) : Prop where
  labelsAdmissible : LabelsAdmissible labels
  e1Selection : E1SelectionR2 w
  consecutive : H6ConsecutiveWindows w
  zOrientation : ZOrientationR3 L
  a1 : A1Target w
  a2 : A2TargetR2 L S push
  a3 : A3Target L F.Yrounded F.Qrounded
  e2 : E2IncidenceR3 F.diagram
  b1 : B1TargetR2 L F.faceMaps
  b2Y : ∀ i, B2Target (F.Yrounded i) (F.Ystate i)
  b2Q : ∀ i, B2Target (F.Qrounded i) (F.Qstate i)
  b3aY : ∀ i, B3aTargetR31 (F.Ynative i)
  b3aQ : ∀ i, B3aTargetR31 (F.Qnative i)
  c1 : C1Target w F.basis
  c2 : ∀ i, C2Target (F.B i)
  rank : ∀ i, (F.basis i).rank = (F.B i).core.canonical.triad.filtration.three
  d1 : ∀ i, D1TargetR2 (L.Z i) (F.X i)
  d2 : ∀ i, D2Target (F.X i)
  a4 : ∀ i, A4Target (F.B i).core (F.X i).core
  b4 : ∀ i, B4Target (F.B i).core (F.X i).core
  e1Between : ∀ i, E1Between w i (F.B i).core (F.X i).core

def VerifiedFrameR31 (F : FrameDataR31 L S push labels) : Prop :=
  FrameChecksR31 F

end Poincare4D.H2F
