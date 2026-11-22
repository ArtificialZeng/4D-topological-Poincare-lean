import RGCNonVacuity
import RGCBetaDirect
import H1FAnchoredRealization
import H45Target

/-! Statement freeze for the row-10 assembly on the canonical retained pair. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10F

open FiniteBranchingPlumbingTower ThreadingContract
open PlacementContractR3 PlacementContractR4
open JointAssociation JointAssociationR4 ActualBetaDesign ActualBetaDesignR4
open R4NonVacuity (actualGeometricTower5)

/-- Selection of the literal quotient of the actual defining sequence for the chosen tree. -/
def DefinesActual {T : LevelTree} (D : SBDefiningData T) : Prop :=
  D = ActualStableStage.definingData T D.infinite

/-- Theorem 5.1 on the designated corrected six-layer tower. -/
structure SourceChoice (Q : LevelTree) (hQ : CoreCassonTarget.NoTerminalVertices Q) where
  source : SourcePlacementR4 (actualGeometricTower5 Q hQ)
  defining_actual : DefinesActual source.defining

/-- The corrected/raw bridge and the larger admissible collar must use the same
prescribed frame. This is a joint selection on an individual request. -/
structure MarkedStageChoice {N : Type} [TopologicalSpace N] {Q : LevelTree}
    (F : FramedTower N Q) where
  raw : RawStageComparison Q
  collar : AdmissibleCollar Q F.cut
  frame_agreement : FrameAgreement F raw collar

/-- The higher geometric association is an output on the selected source. -/
structure AssociationChoice {Q : LevelTree} {G : GeometricTower Q 5}
    (S : SourcePlacementR4 G) where
  order : OrderedAssociation S.tree
  geometry : GeometricAssociationR4 order S.defining
  branch_actual : ∀ c, DefinesActual (geometry.branchData c)
  sibling_actual : ∀ e i, DefinesActual (geometry.sibling e i).defining

/-- B2–B5 meeting data, chosen together. The meeting fields give the actual
design embedding, selected descent, disk/gap identifications and full β model
equation on design representatives. -/
structure MeetingChoice {T : LevelTree} (O : OrderedAssociation T)
    (D : SBDefiningData T) where
  space : Type
  metric : MetricSpace space
  meeting : letI := metric; MeetingR4 O D space

/-- Full collar compatibility with the same β presentation. The base normalization
is pinned on the root. Inside the collar it may stretch radially to reach the
protected α locus. The normal-disk coordinate and both pointwise comparison
equations are retained. -/
structure FullCollarBinding {N : Type} [TopologicalSpace N] {Q T : LevelTree}
    {F : FramedTower N Q} {D : SBDefiningData T} {O : OrderedAssociation T}
    {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y)
    (P : OpenCassonPlacement F D.Retained) where
  nu : OpenHandle Q ≃ₜ IdealHandleModel.Handle
  nu_root : ∀ a : CoreCassonTarget.OpenAttachingRegion Q,
    (nu (CoreCassonTarget.standardAttachingMap Q a)).val.1 =
      ((4 / FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks Q) : ℝ) : ℂ) * a.1.val
  nu_normal : ∀ z, (nu z).val.2 = ((4 / GlobalSelfPlumbing.normalRadius : ℝ) : ℂ) * z.2.val
  delta : C(OpenCollar Q F.cut, OpenCollar T M.B.cut)
  collar_model : ∀ u, P.collar u = M.B.collar (delta u)
  collar_coordinates : ∀ u, (M.designLift (delta u)).val = nu u.val

/-- The B8 clauses on the selected B6 sphere identifications and their exact
quotient map. This keeps the source and target identifications individually
visible. -/
def SphereControlOn {T : LevelTree} {D : SBDefiningData T} (B : BetaPresentationR4 D)
    (s : OnePoint B.Interior ≃ₜ DiagramSphere) (t : B.SphereQuotient ≃ₜ DiagramSphere) : Prop :=
  (∀ δ : ℝ, 0 < δ → (LargeFiberValues (betaSphereMapR4 B s t) δ).Finite) ∧
  IsNowhereDense (SingularValues (betaSphereMapR4 B s t)) ∧
  ∃ C : Set DiagramSphere, IsClosed C ∧ Disjoint C (SingularValues (betaSphereMapR4 B s t)) ∧
    betaSphereMapR4 B s t (s OnePoint.infty) ∈ C ∧
    ∀ x : B.Interior, x.val ∈ range B.collar → betaSphereMapR4 B s t (s (OnePoint.some x)) ∈ C

/-- B6–B8, with one source chart and one target chart for the selected β map. -/
structure SphereChoice {T : LevelTree} {D : SBDefiningData T} (B : BetaPresentationR4 D) where
  source : OnePoint B.Interior ≃ₜ DiagramSphere
  target : B.SphereQuotient ≃ₜ DiagramSphere
  control : SphereControlOn B source target

/-- The geometric leaf tuple. All later leaves refer to the selected outputs
of earlier leaves. There is no uniform geometric claim about arbitrary
BetaPresentationR4, SourcePlacementR4 or MeetingR4 inputs. -/
structure Leaves {N : Type} [TopologicalSpace N] {Q : LevelTree}
    (F : FramedTower N Q) (hQ : CoreCassonTarget.NoTerminalVertices Q) where
  source : SourceChoice Q hQ
  markedStage : MarkedStageChoice F
  lift : CollarLiftR4 markedStage.collar source.source
  association : AssociationChoice source.source
  design : MeetingChoice association.order source.source.defining
  branchFrontier : letI := design.metric; BranchBindingR4 association.geometry design.meeting
  upperDiagonal : letI := design.metric; design.meeting.upperDiagonalControlTarget
  fullCollar : letI := design.metric; FullCollarBinding design.meeting
    ((⟨source.source, lift⟩ : ControlledSBPlacementR4 _ markedStage.collar).toPlacement
      markedStage.raw markedStage.frame_agreement)
  betaSeparation : letI := design.metric; betaCollarSeparationTargetR4 design.meeting.B
  betaProper : letI := design.metric; IsProperMap design.meeting.B.q
  sphere : letI := design.metric; SphereChoice design.meeting.B

variable {N : Type} [TopologicalSpace N] {Q : LevelTree} {F : FramedTower N Q}
  {hQ : CoreCassonTarget.NoTerminalVertices Q}

/-- Exact placement on the framed request, with the original collar and ambient tower. -/
def Leaves.placement (L : Leaves F hQ) : OpenCassonPlacement F L.source.source.defining.Retained :=
  (⟨L.source.source, L.lift⟩ : ControlledSBPlacementR4 _ L.markedStage.collar).toPlacement
    L.markedStage.raw L.markedStage.frame_agreement

/-- The row's output type is the literal full-collar type consumed by threading. -/
def row10Target (F : FramedTower N Q) (hQ : CoreCassonTarget.NoTerminalVertices Q) : Prop :=
  ∃ (S : SourceChoice Q hQ) (A : MarkedStageChoice F) (L : CollarLiftR4 A.collar S.source),
    Nonempty (RelativeOpenStandard
      ((⟨S.source, L⟩ : ControlledSBPlacementR4 _ A.collar).toPlacement A.raw A.frame_agreement))

section Anchored

open OriginalCountableMorseDecomposition Section10Skeleton H2R5Port
open H1.Handle.H1F (anchoredOriginalRealization)

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace Euclidean4 X]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ X] {U : Opens X} {S₀ S₁ : Set (W U)}

/-- Leaf contract on the exact request from the anchored original realization. -/
abbrev AnchoredLeaves (R : OriginalRealization U)
    (ρ : ThreadingRequestR3 (anchoredOriginalRealization R) S₀ S₁ Q)
    (hQ : CoreCassonTarget.NoTerminalVertices Q) :=
  Leaves ρ.sourceFrame.framed hQ

/-- The R4 request form of the row-10 supplier, indexed by the actual anchored
realization and the source frame chosen by the threading request. -/
def anchoredRow10Target (R : OriginalRealization U)
    (ρ : ThreadingRequestR3 (anchoredOriginalRealization R) S₀ S₁ Q)
    (hQ : CoreCassonTarget.NoTerminalVertices Q) : Prop :=
  row10Target ρ.sourceFrame.framed hQ

end Anchored

end Poincare4D.R10F
