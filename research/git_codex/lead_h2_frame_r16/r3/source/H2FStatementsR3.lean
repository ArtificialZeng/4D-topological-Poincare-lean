import H2FStatementsR2
import H2FDiagramR3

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

/-- The one-layer adjunction still follows the same product-collar extension. -/
def B3aTargetR3 {Z : RelTriad U} {A : RoundedInput Z} {S : MorseState A.boundaryData}
    (M : MorsePresentationR2 S) : Prop :=
  B3aTargetR2 M

/-- Exact opening and height readouts, independent of how far a handle's
canonical trace extends from its native critical cut. -/
def B3OpeningR3 {Z : RelTriad U} {A : RoundedInput Z} {S : MorseState A.boundaryData}
    (M : MorsePresentationR2 S) : Prop :=
  ContMDiff triadModel nativeModel ∞ (fun x => M.core.opening.push (1,x)) ∧
    ∀ x, S.f (M.core.opening.push (1,x)) = M.core.canonical.triad.regular.height x

/-- A native cell is contained in its SAME labelled collared core cell.
The ambient centre identification is still literal. A final trace may
extend through extra regular levels and across other critical windows. -/
def B3CellMatchingR3 {Z : RelTriad U} {A : RoundedInput Z} {S : MorseState A.boundaryData}
    (M : MorsePresentationR2 S) : Prop :=
  ∀ p : Crit S,
    (Index S p = 2 → ∃ j,
      range (M.cut p).cell ⊆ M.core.canonical.twoTrace j ∧
      M.core.canonical.final (M.core.canonical.twoCenter j) = p.val) ∧
    (Index S p = 3 → ∃ j,
      range (M.cut p).cell ⊆ M.core.canonical.threeTrace j ∧
      M.core.canonical.final (M.core.canonical.threeCenter j) = p.val)

def B3bTargetR3 {Z : RelTriad U} {A : RoundedInput Z} {S : MorseState A.boundaryData}
    (M : MorsePresentationR2 S) : Prop :=
  B3OpeningR3 M ∧ B3CellMatchingR3 M

def physicalHeightR3 (x : W U) : ℝ := x.val.2

variable {O : AnchoredOutput seed} {w : Windows O}

/-- Both physical traces of the marked whole chunk use the H2 orientation.
The two side ends are the exact t=0/1 marked sets of the same side chart.
Their endpoint heights are ordered from bottom to top in the even case;
an endpoint in an opened collar need not itself lie on the physical wall. -/
structure ZFaceSideOrientationR3 (w : Windows O) (i : ℕ) (Z : RelTriad U) : Prop where
  lower_physical : Z.lower ∩ cylinderBoundary U = Z.carrier ∩ w.lowerEnd i
  upper_physical : Z.upper ∩ cylinderBoundary U = Z.carrier ∩ w.upperEnd i
  side_lower : Z.side ∩ Z.lower = range (fun e : Z.edge => (Z.side_chart.symm (e,0)).val)
  side_upper : Z.side ∩ Z.upper = range (fun e : Z.edge => (Z.side_chart.symm (e,1)).val)
  side_direction : ∀ e : Z.edge,
    if w.first i % 2 = 1 then
      physicalHeightR3 (Z.side_chart.symm (e,1)).val <
        physicalHeightR3 (Z.side_chart.symm (e,0)).val
    else
      physicalHeightR3 (Z.side_chart.symm (e,0)).val <
        physicalHeightR3 (Z.side_chart.symm (e,1)).val

def ZOrientationR3 (L : Layout w) : Prop :=
  ∀ i, ZFaceSideOrientationR3 w i (L.Z i)

/-- Geometry already chosen by the caller is an index. Only remaining data
over that geometry can be supplied by this record. The call site is to use
the actual H2J.jointLayout, its slabs and its push. -/
structure FrameDataR3 (L : Layout w) (S : SlabLayout L)
    (push : ∀ i, SlabPushR2 S i) (labels : Diagram106Labels) where
  faceMaps : ∀ i, SlabFaceMapsR2 (push i)
  diagram : LegacySlabsR3 S labels
  Yrounded : ∀ i, RoundedInput (L.Yplus i)
  Qrounded : ∀ i, RoundedInput (L.Qplus i)
  Ystate : ∀ i, MorseState (Yrounded i).boundaryData
  Qstate : ∀ i, MorseState (Qrounded i).boundaryData
  Ynative : ∀ i, MorsePresentationR2 (Ystate i)
  Qnative : ∀ i, MorsePresentationR2 (Qstate i)
  basis : ∀ i, CarriedBasis w i
  B : ∀ i, SlidBody (L.Yplus i) (L.B i) (Ynative i).core.canonical
  X : ∀ i, ReorderedBody (X := L.X i) (B i) (Qnative i).core

variable {L : Layout w} {S : SlabLayout L} {push : ∀ i, SlabPushR2 S i}
  {labels : Diagram106Labels}

structure FrameChecksR3 (F : FrameDataR3 L S push labels) : Prop where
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
  b3aY : ∀ i, B3aTargetR3 (F.Ynative i)
  b3aQ : ∀ i, B3aTargetR3 (F.Qnative i)
  b3bY : ∀ i, B3bTargetR3 (F.Ynative i)
  b3bQ : ∀ i, B3bTargetR3 (F.Qnative i)
  c1 : C1Target w F.basis
  c2 : ∀ i, C2Target (F.B i)
  rank : ∀ i, (F.basis i).rank = (F.B i).core.canonical.triad.filtration.three
  d1 : ∀ i, D1TargetR2 (L.Z i) (F.X i)
  d2 : ∀ i, D2Target (F.X i)
  a4 : ∀ i, A4Target (F.B i).core (F.X i).core
  b4 : ∀ i, B4Target (F.B i).core (F.X i).core
  e1Between : ∀ i, E1Between w i (F.B i).core (F.X i).core

def VerifiedFrameR3 (F : FrameDataR3 L S push labels) : Prop :=
  FrameChecksR3 F

end Poincare4D.H2F
