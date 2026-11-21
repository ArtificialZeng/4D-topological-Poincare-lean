import R10FClosedDesignR42
import R10FSphereTargetR42
import R10FNamedFrame

/-! R4.2 assembly keeps the common-stage overlap inclusion. The compact design
comparison has its one fixed source. The sphere target is read from α. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped OnePoint ContinuousMap

namespace Poincare4D.R10F.R42

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociation JointAssociationR4 ActualBetaDesignR4
open R10F.Corrected (FramedTower)

/-- Freedman 2.1 on the interior of the canonical actual defining presentation. -/
structure SphereSourceLeaf {T : LevelTree} {D : SBDefiningData T}
    (B : BetaPresentationR4 D) (_actual : R10F.DefinesActual D) where
  chart : OnePoint B.Interior ≃ₜ DiagramSphere

def targetOnPlacement {N : Type} [TopologicalSpace N] {Q : LevelTree} {F : FramedTower N Q}
    {G : GeometricTower Q 5} (S : R41.SourcePlacement G) (hS : R10F.DefinesActual S.defining)
    (A : Corrected.MarkedStageChoice F) (L : R41.CollarLift A.collar S)
    {O : OrderedAssociation S.tree} {Y : Type} [MetricSpace Y] (M : MeetingR4 O S.defining Y)
    (C : R41.FullCollarBinding M (R41.placementOf A S L))
    (g : BetaInteriorGeometryR4 M.B) : M.B.SphereQuotient ≃ₜ DiagramSphere :=
  alphaSphereTarget M C (attaching_range_eq_negative A S L hS M.B) g

theorem b6_target_on_placement {N : Type} [TopologicalSpace N] {Q : LevelTree} {F : FramedTower N Q}
    {G : GeometricTower Q 5} (S : R41.SourcePlacement G) (hS : R10F.DefinesActual S.defining)
    (A : Corrected.MarkedStageChoice F) (L : R41.CollarLift A.collar S)
    {O : OrderedAssociation S.tree} {Y : Type} [MetricSpace Y] (M : MeetingR4 O S.defining Y)
    (C : R41.FullCollarBinding M (R41.placementOf A S L))
    (g : BetaInteriorGeometryR4 M.B) : Nonempty (M.B.SphereQuotient ≃ₜ DiagramSphere) :=
  ⟨targetOnPlacement S hS A L M C g⟩

def geometryOfProperSep {T : LevelTree} {D : SBDefiningData T}
    (B : BetaPresentationR4 D) (proper : IsProperMap B.q)
    (sep : betaCollarSeparationTargetR4 B) : BetaInteriorGeometryR4 B :=
  geometry_of_support_separation_r4 B proper (sep.mono_left (R10F.negativeFace_subset_collar B))

end Poincare4D.R10F.R42
