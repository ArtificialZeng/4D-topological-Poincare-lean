import R10FSphereProtectedR42
import R10FStatementsR42
import R10FSourceControlR42

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Manifold ContDiff

namespace Poincare4D.R10F.R42

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociation JointAssociationR4 ActualBetaDesignR4
open R10F.Corrected (FramedTower)
open R41

/-- The regular finite germs supply rank on both actual loci. -/
def RegularReadLeaf {Q : LevelTree} {hQ : CoreCassonTarget.NoTerminalVertices Q}
    {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P} (I : IterationData P E Q hQ) : Prop :=
  letI := I.geometry.regularCharts
  FiniteChartRead I (Subtype.val : I.geometry.regular → I.defining.K)

theorem regularRead_iff {Q : LevelTree} {hQ : CoreCassonTarget.NoTerminalVertices Q}
    {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P} (I : IterationData P E Q hQ) :
    RegularReadLeaf I ↔ RegularChartLeaf I :=
  ⟨regularChart_of_regular_read I, fun C => C.regular⟩

/-- The first two Theorem 9.1 tests remain. The protected set is supplied by
the literal meeting and the proved α-induced target chart. -/
def SphereResidualOn {T : LevelTree} {D : SBDefiningData T} (B : BetaPresentationR4 D)
    (s : OnePoint B.Interior ≃ₜ DiagramSphere) (t : B.SphereQuotient ≃ₜ DiagramSphere) : Prop :=
  (∀ δ : ℝ, 0 < δ → (LargeFiberValues (betaSphereMapR4 B s t) δ).Finite) ∧
  IsNowhereDense (SingularValues (betaSphereMapR4 B s t))

theorem sphereControl_of_residue {N : Type} [TopologicalSpace N] {Q : LevelTree}
    {F : FramedTower N Q} {G : GeometricTower Q 5}
    (S : R41.SourcePlacement G) (hS : R10F.DefinesActual S.defining)
    (A : Corrected.MarkedStageChoice F) (L : R41.CollarLift A.collar S)
    {O : OrderedAssociation S.tree} {Y : Type} [MetricSpace Y] (M : MeetingR4 O S.defining Y)
    (C : R41.FullCollarBinding M (R41.placementOf A S L))
    (g : BetaInteriorGeometryR4 M.B) (Source : SphereSourceLeaf M.B hS)
    (H : SphereResidualOn M.B Source.chart (targetOnPlacement S hS A L M C g)) :
    R10F.SphereControlOn M.B Source.chart (targetOnPlacement S hS A L M C g) := by
  exact ⟨H.1, H.2, b8_protected_of_meeting M g Source.chart _⟩

end Poincare4D.R10F.R42
