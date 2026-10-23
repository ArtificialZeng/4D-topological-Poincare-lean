# CX-ACTUAL-TWO-BLOCK-SEAM-NEIGHBORHOOD

Already explicitly ACKed by Codex B in this ongoing work, exclusive `research/git_codex/actual_two_block_seam_neighborhood/` under codex-desk. This registers the actual task, not a new process.

Consumer: corrected actual two-block open seam neighborhood, then same-Stage boundary certification. Reuse TwoSidedCollarGlue and both actual collars; do not recreate existing finite raw-model atlas. No full4.4 or smooth/framing claim.

Exact author-frozen target at registration:

```lean
import TwoBlockCollapseTarget
import CorrectedChildCollarCore
import ParentPortCollarTarget
import Poincare4D.TwoSidedCollarGlue

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTwoBlockSeamNeighborhood
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold.Attachment
open ActualTwoBlockRelativeCollapse ActualCorrectedChildCollar ActualParentPortCollar
open ActualKinkyBlockMappingCylinder ActualAttachingCoreNDR CoreFramedTubeBridge GlobalSelfPlumbing

abbrev SeamDomain (m : ℕ) := TwoSidedCollarGlue.Domain (FiniteKinkPorts.OuterTorus m)
def positiveTime (t : I) : TwoSidedCollarGlue.Time := ⟨t,by constructor <;> linarith [t.property.1,t.property.2]⟩
def negativeTime (t : I) : TwoSidedCollarGlue.Time := ⟨-(t:ℝ),by constructor <;> linarith [t.property.1,t.property.2]⟩
def strictMiddle (m : ℕ) : Set (SeamDomain m) :=
  {p | ‖(p.1.2:Plane)‖<normalRadius ∧ -1<(p.2:ℝ) ∧ (p.2:ℝ)<1}

/-- Literal two-block, full original torus parameters and both time halves.
The openness statement excludes the normal-edge face. -/
def actualTwoBlockSeamNeighborhoodTarget : Prop :=
  ∀ (n m : ℕ) (sign : Fin n → Bool) (childSign : Fin m → Bool) (k : Fin n),
    ∃ F : C(SeamDomain m,TwoBlock sign childSign k),
      IsClosedEmbedding F ∧
      (∀ a t,F (a,positiveTime t)=
        adjunctionCell (FiniteCorrectedOuterMark.correctedMark childSign)
          (explicitAttachMap sign (fun _=>m) k) (correctedCollar childSign (a,t))) ∧
      (∀ a t,F (a,negativeTime t)=
        adjunctionLower (i:=FiniteCorrectedOuterMark.correctedMark childSign)
          (explicitAttachMap sign (fun _=>m) k)
          (blockRay sign (originalPositiveTube sign k
            (FiniteOuterCoordinates.torusCoordinates m (ExplicitFiniteGeneratorTubes.radius sign k)
              (ExplicitFiniteGeneratorTubes.radius_pos sign k) a),inwardHeight t))) ∧
      (∀ a,F (a,positiveTime 0)=
        adjunctionCell (FiniteCorrectedOuterMark.correctedMark childSign)
          (explicitAttachMap sign (fun _=>m) k)
          (FiniteCorrectedOuterMark.correctedMark childSign a)) ∧
      IsOpen (F '' strictMiddle m) ∧
      (∀ a : FiniteKinkPorts.OuterTorus m,‖(a.2:Plane)‖<normalRadius →
        adjunctionCell (FiniteCorrectedOuterMark.correctedMark childSign)
          (explicitAttachMap sign (fun _=>m) k)
          (FiniteCorrectedOuterMark.correctedMark childSign a)∈F '' strictMiddle m)
end Poincare4D.ActualTwoBlockSeamNeighborhood
```

Dependencies: actual two-block fa6522460bbb; corrected child6f5c155ad49b; parent collar author-compiled supplier pending exact seal. Compile owned raw/consumer/ALL std3/safety and preserve full original normal parameters. Commit+handoff only own scope; share CD index by explicit lease. No push.
