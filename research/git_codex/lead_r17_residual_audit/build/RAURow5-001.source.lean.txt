import H345MasterR4
import Nov18SmoothStageClosed
import ActualSBDefiningData
import ActualOffLimitRetainedSmooth
import PlacementSuppliersR3
import SpinesR3Instances
import PrefixComparisonProof
import CorrectedCarrier
import R10FCorrectedModel

/-! Row 5 (Finite Casson stages, marked attaching pairs):
compiled T3 connection terms and exact T3 gap propositions. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.RAU

open FiniteBranchingPlumbingTower PlacementContractR3 CoreCassonTarget
open OriginalCountableMorseDecomposition Section10Skeleton

/-! ## T3 CONNECTED terms (Row 5 accepted theorems -> Frame consumer inputs) -/

/-- Row 5 accepted calibration (`correctedCalibration`), finite spines (`finiteSpines`),
and Nov-18 smooth stage (`smoothStageTarget_holds_nov18`) assemble `GeometricTower T m`
for every nonterminal-through-`m` `LevelTree`. -/
def r5_canonicalGeometricTower (T : LevelTree) (m : ℕ)
    (hnt : ∀ d : Fin (m + 1), ∀ v, 0 < T.kinkCount d.val v) : GeometricTower T m where
  nonterminal := hnt
  calibration := PlacementContractR3.correctedCalibration
  spines := SpinesR3Assembly.finiteSpines T m
  smoothStage := ActualSBDefining.certifiedSmoothStage T m

theorem r5_geometricTower_connected (T : LevelTree) (m : ℕ)
    (hnt : ∀ d : Fin (m + 1), ∀ v, 0 < T.kinkCount d.val v) :
    Nonempty (GeometricTower T m) :=
  ⟨r5_canonicalGeometricTower T m hnt⟩

/-- Non-vacuity witness on `JointAssociation.unary` (actual infinite nonterminal tree). -/
theorem r5_geometricTower_unary_nonvacuous (m : ℕ) :
    Nonempty (GeometricTower JointAssociation.unary m) :=
  r5_geometricTower_connected JointAssociation.unary m (fun _ _ => Nat.zero_lt_one)

/-- Row 5 `ActualSBDefining.actualSBDefiningData` connects directly to `SBDefiningData T`. -/
theorem r5_sbDefiningData_connected (T : LevelTree) (hT : NoTerminalVertices T) :
    Nonempty (SBDefiningData T) :=
  ⟨ActualSBDefining.actualSBDefiningData T hT⟩

theorem r5_sbDefiningData_unary_nonvacuous :
    Nonempty (SBDefiningData JointAssociation.unary) :=
  r5_sbDefiningData_connected JointAssociation.unary (fun _ _ => Nat.zero_lt_one)

/-- Model-only inhabitant of `R10F.Corrected.FramedTower` and `ClosedFrame` on abstract `Stage Q 5`. -/
theorem r5_modelClosedFrame_unary_nonvacuous :
    ∃ F : R10F.Corrected.FramedTower (PlacementContractR3.Stage JointAssociation.unary 5) JointAssociation.unary,
      Nonempty (R10F.Corrected.ClosedFrame F) := by
  obtain ⟨F, _, hC⟩ := R10F.Corrected.Model.unary_wide_closedFrame
  exact ⟨F, hC⟩

/-! ## T3 GAP propositions (exact missing statements for Row 5 consumers) -/

/-- GAP R5.1: Raw-vs-corrected 6-stage tower comparison (`Stage Q 5 ≃ₜ FiniteBranchingPlumbingTower.Stage Q 5`).
Needed wherever H3/H2R5Port raw `Consumers.TowerIn` feeds corrected Row 8/10 contracts. -/
def R5Gap_RawStageComparison : Prop :=
  PlacementContractR3.rawStageComparisonTarget

/-- GAP R5.2: Converting raw `ThreadingRequestR3` into `R10F.Corrected.Request` preserving
flow, protected set, radius, cuts, and both open collar markings (`H345.R2.CorrectedRequestRead`). -/
def R5Gap_CorrectedRequestRead : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {R : OriginalRealization U}
    {S₀ S₁ : Set (W U)} {Q : LevelTree} (ρ : H2R5Port.ThreadingRequestR3 R S₀ S₁ Q),
    Nonempty (H345.R2.CorrectedRequestRead ρ)

/-- GAP R5.3: Constructing 6-stage embedded framed X-towers (`PostPassTowers`) covering every
excess sheet intersection in an actual post-pass middle `T.M2 i` of `W U`. -/
def R5Gap_PostPassTowers : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} {B : H2R5.BlueprintCore E}
    (T : H2R5PortBridge.RawMiddle B) (N : H2R5PortBridge.PassNormalization T),
    H2R5PortBridge.postPassTowerTarget N

/-- GAP R5.4: Constructing 6-stage embedded B-towers (`RawMiddle` + `H3aTargetR5`) inside
an actual anchored blueprint's `N i 7` levels and threading levels `BthreadLevel i`. -/
def R5Gap_ActualMiddleBConstructed : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
    (seed : OriginalRealization U) (labels : H2F.Diagram106Labels)
    (I : H3X.AnchoredH3Input seed labels),
    ∃ T : H2R5PortBridge.RawMiddle I.read.blueprint.core, H3X.H3aTargetR5 I T

/-- GAP R5.5: Producing `R10F.Corrected.MarkedStageChoice F` (an `AdmissibleCollar` agreeing
with `F.frame`) on an on-tower `FramedTower` (`range F.frame ⊆ range F.intoLevel`;
unconditional form without on-tower containment is refuted by `R10FAttackR44`). -/
def R5Gap_MarkedStageChoice : Prop :=
  ∀ {N : Type} [TopologicalSpace N] {Q : LevelTree} (F : R10F.Corrected.FramedTower N Q),
    range F.frame ⊆ range F.intoLevel → Nonempty (R10F.Corrected.MarkedStageChoice F)

/-- GAP R5.6: Extending the Casson isotopy from `N i 1` across `N i 7 \ N i 1` fixing
`finalBoundary \ cassonBoundary` (`H345.R2.CassonExtensionLeaf`). -/
def R5Gap_CassonExtensionLeaf : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {R : OriginalRealization U}
    {O : H1.H1Output R} {B : H2R5.BlueprintR21 O} {F : H3.FlowExportR3 B}
    (Pk : H3.PackageR3 B F), H345.R2.CassonExtensionLeaf Pk

/-- GAP R5.7: Completing R3 `RetainedGeometry (actualSBDefiningData T hT)` on the full
topological regular locus (whereas `ActualOffLimitStage` certifies the off-limit sublocus). -/
def R5Gap_ActualRetainedGeometryR3 : Prop :=
  ∀ (T : LevelTree) (hT : NoTerminalVertices T),
    Nonempty (RetainedGeometry (ActualSBDefining.actualSBDefiningData T hT))

end Poincare4D.RAU
