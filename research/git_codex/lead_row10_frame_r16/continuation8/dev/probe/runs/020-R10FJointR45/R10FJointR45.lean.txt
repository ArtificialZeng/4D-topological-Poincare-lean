import R10FNonVacuityR45
import R10FEngulfingR44

/-!
# T3 — Joint Inhabitance Check in Exact R4.5 Binder Order (`Poincare4D.R10F.R45`)

Compiles ONE joint theorem (`joint_chain_R45`, instantiated on the canonical unary
instance as `canonical_joint_chain_R45`, as well as on `unaryPos` and `binaryMixed`)
proving that the input types of ALL R4.5 leaves are inhabited TOGETHER in the exact
order of choice of `row10Target_of_named_leaves_R45`, building every later input from
the earlier chosen outputs rather than independent witnesses:

1. Unconditional chain (NO open hypotheses):
   `Q, hQ ↦ F (RepairedFramedTower) ↦ CF (ClosedFrameLeafR45 F) ↦ (sourceHost, sourceHostPin)`.
2. Exact stopping point of accepted producers:
   The chain stops at **`P : R41.PlacementFamilyLeaf`** (Row 8 has no producer yet).
3. Continuation below `P` (with `P` as the only external hypothesis, then threading the
   open Row 10 leaves `U, J, O, M, Bind, SphereSource, B8` strictly in frame order):
   - `P ↦ placed P (sourceHost Q hQ) (sourceHostPin Q hQ)` + disjoint protected
     `π₁`-nullity smooth covers (`finite_protected_nullity_smooth_cover`)
   - `(P, U) ↦ E := protectedEngulfingR45 U` (interior + spine-protected + strict interior)
   - `(P, U, J) ↦ Bdry, S₅₁ (with DefinesActual), L, p`
   - `(P, U, J, O, M) ↦ proper_of_meeting, sep_of_meeting, geometryOfProperSep`
   - `(P, U, J, O, M, Bind, SphereSource) ↦ targetOnRepairedPlacementR45`
   - `(P, U, J, O, M, Bind, SphereSource, B8) ↦ R41.row10Target F.base hQ`.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.style.haveILetI false

open Set Metric Topology TopologicalSpace
open scoped ContinuousMap

namespace Poincare4D.R10F.R45

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open JointAssociation (unary OrderedAssociation)
open PlacementContractR3 ActualMitosis
open ActualBetaDesignR4
open R4NonVacuity (unary_nonterminal)
open R41 R42 R43 R44
open R10F (MeetingChoice)

/-- Prop asserting joint inhabitance of ALL R4.5 leaf input types in exact frame order
on `(Q, hQ)`, stopping unconditionally at `P : PlacementFamilyLeaf` and continuing below `P`. -/
def JointChainPropR45 (Q : LevelTree) (hQ : NoTerminalVertices Q) : Prop :=
  ∃ (F : RepairedFramedTower (Stage Q 5) Q)
    (CF : ClosedFrameLeafR45 F)
    (G : GeometricTower Q 5)
    (pin : Thm51Rows34.R2.BlockPin G),
    G = sourceHost Q hQ ∧
    R10F.DefinesActual (ActualStableStage.definingData Q hQ) ∧
    ∀ (P : PlacementFamilyLeaf),
      let pl := placed P G pin
      Nonempty (PlacementThirteen (sourceHost Q hQ)) ∧
      (∃ Ucov : Vertex pl.tree 6 → Opens (Stage Q 5),
        (∀ v, placedBranchTwelve pl v ⊆ Ucov v) ∧
        (∀ v, (Ucov v : Set (Stage Q 5)) ⊆
          (physicalBoundary Q 5 ∪ lowerSpine G.spines ⟨2, by decide⟩)ᶜ) ∧
        Pairwise (fun v w => Disjoint (Ucov v : Set (Stage Q 5)) (Ucov w))) ∧
      ∀ (U : ProtectedUpperChartLeaf P),
        EngulfingBallsInInterior (protectedEngulfingR45 U) ∧
        EngulfingBallsProtectedR45 (protectedEngulfingR45 U) ∧
        StrictUpperInterior (protectedEngulfingR45 U) ∧
        ∀ (J : RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF),
          let S₅₁ := sourceOfRepairedIterationR45 U J
          let L := markedLift_of_repaired_iteration_R45 U CF J
          let p := placementOfRepairedIterationR45 U CF J
          FrontierControlLeaf J.selected.base ∧
          R10F.DefinesActual S₅₁.source.defining ∧
          NoTerminalVertices S₅₁.source.tree ∧
          R41.LiftConditions L.frame S₅₁.source ∧
          ∀ (O : OrderedAssociation S₅₁.source.tree)
            (M : MeetingChoice O S₅₁.source.defining),
            letI := M.metric
            IsProperMap M.meeting.B.q ∧
            betaCollarSeparationTargetR4 M.meeting.B ∧
            Nonempty (BetaInteriorGeometryR4 M.meeting.B) ∧
            ∀ (Bind : R41.FullCollarBinding M.meeting p)
              (SphereSource : SphereSourceLeaf M.meeting.B S₅₁.defining_actual),
              Nonempty (M.meeting.B.SphereQuotient ≃ₜ DiagramSphere) ∧
              ∀ (B8 : SphereResidualOn M.meeting.B SphereSource.chart
                  (targetOnRepairedPlacementR45 U CF J M Bind)),
                R41.row10Target F.base hQ

/-- Uniform joint-inhabitance chain on any nonterminal tree `Q` in the exact order
of choice of `row10Target_of_named_leaves_R45`.
- Unconditionally constructs `F`, `CF`, `G = sourceHost Q hQ`, `pin = sourceHostPin Q hQ`.
- Stops at `P : PlacementFamilyLeaf` (Row 8, no producer yet).
- Continues below `P` threading every single R4.5 leaf input from the earlier chosen ones. -/
theorem joint_chain_R45 (Q : LevelTree) (hQ : NoTerminalVertices Q) :
    JointChainPropR45 Q hQ := by
  let F := canonicalRepairedFramedTower Q
  have hR : 0 < outerRadius (rootKinks Q) := outerRadius_pos _
  let CF : ClosedFrameLeafR45 F :=
    R10F.Corrected.Model.closedFrameOnCorrectedStage Q _ (half_pos hR) (half_lt_self hR)
  let G := sourceHost Q hQ
  let pin := sourceHostPin Q hQ
  refine ⟨F, CF, G, pin, rfl, rfl, fun P => ?_⟩
  let pl := placed P G pin
  refine ⟨⟨pl⟩, ?_, fun U => ?_⟩
  · obtain ⟨Ucov, hbr, hprot, hdisj, _, _⟩ := finite_protected_nullity_smooth_cover pl
    exact ⟨Ucov, hbr, hprot, hdisj⟩
  · refine ⟨protectedEngulfingR45_interior U, protectedEngulfingR45_protected U,
      protectedEngulfingR45_strict U, fun J => ?_⟩
    let S₅₁ := sourceOfRepairedIterationR45 U J
    let L := markedLift_of_repaired_iteration_R45 U CF J
    refine ⟨frontierControl_of_repaired_iteration_R45 U J, S₅₁.defining_actual,
      S₅₁.source.defining.infinite, L.covers, fun O M => ?_⟩
    letI := M.metric
    have hprop := proper_of_meeting M.meeting S₅₁.defining_actual
    have hsep := sep_of_meeting M.meeting
    refine ⟨hprop, hsep, ⟨geometryOfProperSep M.meeting.B hprop hsep⟩, fun Bind SphereSource => ?_⟩
    refine ⟨⟨targetOnRepairedPlacementR45 U CF J M Bind⟩, fun B8 => ?_⟩
    exact row10Target_of_named_leaves_R45 F CF P U J O M Bind SphereSource B8

/-- T3 CANONICAL JOINT CHECK: joint inhabitance of all R4.5 leaf input types on the
canonical unary instance (`JointAssociation.unary` with `DefinesActual`), stopping
unconditionally at `P : PlacementFamilyLeaf` and continuing below `P`. -/
theorem canonical_joint_chain_R45 : JointChainPropR45 unary unary_nonterminal :=
  joint_chain_R45 unary unary_nonterminal

/-- Joint check specialized to the opposite kink sign (`unaryPos`, `sign = true`). -/
theorem unaryPos_joint_chain_R45 : JointChainPropR45 unaryPos unaryPos_nonterminal :=
  joint_chain_R45 unaryPos unaryPos_nonterminal

/-- Joint check specialized to the branching mixed-sign binary tree (`binaryMixed`). -/
theorem binaryMixed_joint_chain_R45 : JointChainPropR45 binaryMixed binaryMixed_nonterminal :=
  joint_chain_R45 binaryMixed binaryMixed_nonterminal

end Poincare4D.R10F.R45
