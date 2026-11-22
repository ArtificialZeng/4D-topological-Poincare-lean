import RGAAdapters
import PlacementSanityR2
import BetaIntFieldsTarget
import BetaRecognitionAdapter
import JointMeetingChecks

/-!
# T3 (Part 2): Real Downstream Consumer Theorems Re-stated with R3/R4 Inputs

Each theorem below re-states an actual frozen downstream consumer theorem with R3/R4 inputs
and proves it through the adapters in `RGAAdapters.lean`:
1. `beta_geometry_iff_interiorConditions_r3` (`BetaInterior.geometry_iff_interiorConditions`)
2. `beta_recognition_of_compact_core_r3` (`BetaSphereBridge.beta_recognition_of_compact_core`)
3. `jointAssociation_beta_common_instantiation_r4`
   (`JointAssociation.Meeting.ConsumerBinding.beta_common_instantiation`)
4. `sourcePlacementR4_retainedStage_openEmbedding_r2`
   (`PlacementContractR2.SourcePlacement.retainedStage_openEmbedding`)
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology TopologicalSpace
open scoped ContinuousMap

namespace Poincare4D.PlacementContractR4
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (GeometricTower SBDefiningData)

/-- Consumer instance 1 (`lead_beta_interior_conditions` / `lead_beta_design`):
`BetaInterior.geometry_iff_interiorConditions` re-stated on R3 `SBDefiningData T`
and proved through `r3ToR1SBDefiningData`. -/
theorem beta_geometry_iff_interiorConditions_r3
    {T : LevelTree} (D : SBDefiningData T) (br : RawSBDataBridge D)
    (B : ActualBetaDesign.BetaPresentation (r3ToR1SBDefiningData D br))
    {Y X : Type} [MetricSpace Y] [MetricSpace X]
    (r : B.Space ≃ₜ Y) (m : X ≃ₜ D.Retained) (q : C(X, Y))
    (model_eq : ∀ x, q x = ActualBetaDesign.realizedBetaMap B r (m x)) :
    BetaInterior.BetaInteriorGeometry B ↔
      BetaLocalization.InteriorConditions q (m ⁻¹' B.Interior) :=
  BetaInterior.geometry_iff_interiorConditions B r m q model_eq

/-- Consumer instance 2 (`lead_beta_sphere_bridge` / `lead_beta_design`):
`BetaSphereBridge.beta_recognition_of_compact_core` re-stated on R3 `SBDefiningData T`
and proved through `r3ToR1SBDefiningData`. -/
theorem beta_recognition_of_compact_core_r3
    {T : LevelTree} (D : SBDefiningData T) (br : RawSBDataBridge D)
    (B : ActualBetaDesign.BetaPresentation (r3ToR1SBDefiningData D br))
    {Y : Type} [MetricSpace Y] (r : B.Space ≃ₜ Y)
    (X : Type) [MetricSpace X] (m : X ≃ₜ D.Retained) (q : C(X, Y))
    (hq : ∀ x, q x = ActualBetaDesign.realizedBetaMap B r (m x))
    (U : Set X) (hproper : IsProperMap q) (hsur : Function.Surjective q)
    (hU : IsOpen U) (hV : IsOpen (q '' U)) (hsat : q ⁻¹' (q '' U) = U)
    (hsingle : ∀ x, x ∉ U → ∀ z, q z = q x → z = x)
    (S₀ T₀ : Type) [MetricSpace S₀] [CompactSpace S₀] [MetricSpace T₀] [CompactSpace T₀]
    (d : BetaSphereBridge.CompactCoreData q U (m ⁻¹' range B.collar) S₀ T₀)
    (happ : BetaSphereBridge.UniformRelative d.f d.C) :
    ActualBetaDesign.actualBetaRecognitionTarget B r :=
  BetaSphereBridge.beta_recognition_of_compact_core B r X m q hq U hproper hsur
    hU hV hsat hsingle S₀ T₀ d happ

/-- Consumer instance 3 (`lead_joint_association`, `JointMeetingChecks.lean:63` +
`JointAssociationTarget.lean:115` + `JointMeetingTarget.lean:113`):
from an R4 source placement `S : SourcePlacementR4 G3`, its adapter `r4ToR2SourcePlacement S br`,
and a `JointAssociation.Meeting` + `ConsumerBinding` with `recognitionTarget`, we obtain the exact
frozen `ActualBetaDesign.actualBetaToCommonQuotientTarget` on `S.defining.Retained`. -/
theorem jointAssociation_beta_common_instantiation_r4
    {Q : LevelTree} {G3 : GeometricTower Q 5} {G2 : PlacementContractR2.GeometricTower Q 5}
    (S : SourcePlacementR4 G3) (br : SourcePlacementR4ToR2Bridge S G2)
    (O : JointAssociation.OrderedAssociation S.tree)
    {Y : Type} [MetricSpace Y]
    (M : JointAssociation.Meeting O (r4ToR2SourcePlacement S br).defining Y)
    {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
    {F : ThreadingContract.FramedTower N Q}
    (P : ThreadingContract.OpenCassonPlacement F X)
    (model : X ≃ₜ S.defining.Retained)
    (C : M.ConsumerBinding P model)
    (hrec : M.recognitionTarget) :
    ActualBetaDesign.actualBetaToCommonQuotientTarget M.B P model
      (JointAssociation.Meeting.ConsumerBinding.qAlpha M C) :=
  JointAssociation.Meeting.ConsumerBinding.beta_common_instantiation M C hrec

/-- Consumer instance 4 (`lead_placement_contract_r2`, `PlacementSanityR2.lean:54`):
an R4 source placement yields an R2 open embedding of `S.defining.Retained` into raw `Stage Q 5`. -/
theorem sourcePlacementR4_retainedStage_openEmbedding_r2
    {Q : LevelTree} {G3 : GeometricTower Q 5} {G2 : PlacementContractR2.GeometricTower Q 5}
    (S : SourcePlacementR4 G3) (br : SourcePlacementR4ToR2Bridge S G2) :
    IsOpenEmbedding (r4ToR2SourcePlacement S br).retainedStageMap :=
  (r4ToR2SourcePlacement S br).retainedStage_openEmbedding

/-- R4 re-statement of `JointAssociation.geometricAssociationProducerTarget`
through `r4ToR2SourcePlacement`. -/
def geometricAssociationProducerTargetR4
    {Q : LevelTree} {G3 : GeometricTower Q 5} {G2 : PlacementContractR2.GeometricTower Q 5}
    (S : SourcePlacementR4 G3) (br : SourcePlacementR4ToR2Bridge S G2) : Prop :=
  JointAssociation.geometricAssociationProducerTarget (r4ToR2SourcePlacement S br)

/-- R4 re-statement of `JointAssociation.jointAssociationMeetingProducerTarget`
through `r4ToR2SourcePlacement`. -/
def jointAssociationMeetingProducerTargetR4
    {Q : LevelTree} {G3 : GeometricTower Q 5} {G2 : PlacementContractR2.GeometricTower Q 5}
    (S : SourcePlacementR4 G3) (br : SourcePlacementR4ToR2Bridge S G2)
    {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
    {F : ThreadingContract.FramedTower N Q}
    (P : ThreadingContract.OpenCassonPlacement F X)
    (model : X ≃ₜ S.defining.Retained) : Prop :=
  JointAssociation.jointAssociationMeetingProducerTarget (r4ToR2SourcePlacement S br) P model

end Poincare4D.PlacementContractR4
