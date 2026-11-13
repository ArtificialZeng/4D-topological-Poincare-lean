import RequestBridgeTarget
import PlacementAlias

/-! Per-request diagram on one fixed source output. Original theorem INCOMPLETE.
Only the imported conditional projection and supplied standardness are used. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.Section10RequestBridge
open Section10Skeleton Section10SkeletonR3 OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {S₀ S₁ : Set (W U)} {Q : LevelTree}
  {J : ThreadingRequestR3 R S₀ S₁ Q}

/-- The selected source/raw/lift outputs are assembled without choosing again. -/
def PlacementInput.combined (I : PlacementInput J) :
    letI := J.sourceFrame.charts; Placement.ControlledSBPlacement I.geometry := by
  letI := J.sourceFrame.charts
  exact ⟨I.source,I.raw,I.lift⟩

def PlacementInput.placement (I : PlacementInput J) :
    ThreadingContract.OpenCassonPlacement J.sourceFrame.framed I.source.defining.Retained :=
  letI := J.sourceFrame.charts
  Placement.toPlacement I.combined

theorem fixed_source_output (I : PlacementInput J) :
    letI := J.sourceFrame.charts; I.combined.source = I.source := rfl

theorem fixed_raw_output (I : PlacementInput J) :
    letI := J.sourceFrame.charts; I.combined.raw = I.raw := rfl

theorem fixed_lift_output (I : PlacementInput J) :
    letI := J.sourceFrame.charts; I.combined.lift = I.lift := rfl

theorem per_request_intoTower (I : PlacementInput J) (x : I.source.defining.Retained) :
    I.placement.intoTower x = I.source.intoTower x.val := by
  let := J.sourceFrame.charts
  exact Placement.toPlacement_intoTower I.combined x

theorem per_request_collar (I : PlacementInput J)
    (x : ThreadingContract.OpenCollar Q J.sourceFrame.framed.cut) :
    letI := J.sourceFrame.charts; I.placement.collar x = I.lift.collar x := rfl

theorem per_request_attaching_model (I : PlacementInput J)
    (a : CoreCassonTarget.OpenAttachingRegion Q) :
    I.placement.attaching a = I.raw.model
      (CoreCassonTarget.attachingMap I.source.tree (I.raw.root.openMap a)) := by
  let := J.sourceFrame.charts
  exact Placement.toPlacement_attaching_model I.combined a

/-- Relative standardness is supplied for THIS projected placement. -/
def PlacementInput.chosen (I : PlacementInput J)
    (s : ThreadingContract.RelativeOpenStandard I.placement) :
    ThreadingContract.ChosenHandle J.sourceFrame.framed J.radius J.radius_ok :=
  ThreadingContract.chosenHandleOfRelative I.placement s J.radius J.radius_ok

theorem per_request_chosen_chart (I : PlacementInput J)
    (s : ThreadingContract.RelativeOpenStandard I.placement) (z : ThreadingContract.OpenHandle Q) :
    (I.chosen s).openChart z = J.sourceFrame.framed.tower.e
      (I.source.intoTower (s.e.symm z).val) := by
  exact ThreadingContract.chosenHandleOfRelative_open I.placement s J.radius J.radius_ok z

theorem per_request_chosen_collar (I : PlacementInput J)
    (s : ThreadingContract.RelativeOpenStandard I.placement)
    (z : ThreadingContract.OpenCollar Q J.sourceFrame.framed.cut) :
    (I.chosen s).openChart z.val = J.sourceFrame.framed.frame z :=
  ThreadingContract.chosenHandleOfRelative_frame I.placement s J.radius J.radius_ok z

end Poincare4D.Section10RequestBridge
