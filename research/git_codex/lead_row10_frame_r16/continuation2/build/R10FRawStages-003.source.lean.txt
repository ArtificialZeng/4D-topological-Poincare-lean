import R10FRawZero
import R10FAdjunction

/-! Literal corrected/raw recursion. The local equations remember both maps of
the full solid-torus gluing. The base step uses the actual common root block. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.RawStages

open FiniteBranchingPlumbingTower
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold.Attachment
open FiniteKinkMarkedAttachment (Trace childMark parentMark)
open ActualCorrectedFrontier (attaching reparamAttach successorHomeomorph)
open CoreFramedTubeBridge (explicitAttachMap)
open FiniteCorrectedOuterMark (markingTwist)

abbrev CorrectedTrace (T : LevelTree) (d : ℕ) :=
  Trace (fun w : Vertex T (d+1) => T.kinkCount (d+1) w)

abbrev RawTrace (T : LevelTree) (d : ℕ) := Trace (childCount T d)

def correctedFrontier (T : LevelTree) (d : ℕ) : C(Frontier T d, Corrected T d) :=
  ⟨fun x => PlacementContractR3.blockIn T d d le_rfl x.1 x.2,
    continuous_sigma fun w => (PlacementContractR3.blockIn T d d le_rfl w).continuous⟩

def correctedFrontierMark (T : LevelTree) (d : ℕ) (a : CorrectedTrace T d) : Frontier T d :=
  let w := a.1
  let p := T.children d w
  ⟨p.1, explicitAttachMap (T.sign d p.1) (fun _ => T.kinkCount (d+1) w) p.2
    ((markingTwist (T.sign (d+1) w)).symm a.2)⟩

def rawFrontierMark (T : LevelTree) (d : ℕ) (a : RawTrace T d) : Frontier T d :=
  frontierPort T d a.1 (childCount T d a.1) a.2

/-- The explicit tag reindexing. The corrected parent map already uses the
inverse marking twist, so the child read in this parameter is the raw mark. -/
def traceFromRaw (T : LevelTree) (d : ℕ) : RawTrace T d ≃ CorrectedTrace T d :=
  Equiv.sigmaCongr (T.children d).symm (fun _ => Equiv.refl _)

theorem traceFromRaw_child (T : LevelTree) (d : ℕ) (a : RawTrace T d) :
    childMark (T.sign (d+1)) (traceFromRaw T d a) =
      childFrontierHomeomorph T d (childMark (childSign T d) a) :=
  (childFrontierHomeomorph_outer T d a).symm

/-- Local rectification sufficient for a depth-preserving stage comparison.
The pointwise root and the raw neck parameter are part of the data. -/
structure Rectification (T : LevelTree) (m : ℕ) where
  frontier : ∀ d, Frontier T d ≃ₜ Frontier T d
  root_identity : frontier 0 = Homeomorph.refl _
  trace : ∀ d, CorrectedTrace T d ≃ RawTrace T d
  child_eq : ∀ d, d < m → ∀ a, frontier (d+1) (childMark (T.sign (d+1)) a) =
    childFrontierHomeomorph T d (childMark (childSign T d) (trace d a))
  parent_eq : ∀ d, d < m → ∀ a, frontier d (correctedFrontierMark T d a) =
    rawFrontierMark T d (trace d a)

structure MarkedPrefix (T : LevelTree) {m : ℕ} (H : Rectification T m) (d : ℕ) where
  e : Corrected T d ≃ₜ Raw T d
  root_eq : ∀ a, e (PlacementContractR3.rootMark T d a) = Consumers.rootAttaching T d a
  frontier_eq : ∀ x, e (correctedFrontier T d x) = frontierInclusion T d (H.frontier d x)

private def start (T : LevelTree) {m : ℕ} (H : Rectification T m) : MarkedPrefix T H 0 where
  e := zeroComparison T
  root_eq := zeroComparison_mark T
  frontier_eq := by
    rintro ⟨v, p⟩
    rw [H.root_identity]
    exact zeroComparison_block T v p

private def successor {T : LevelTree} {m : ℕ} {H : Rectification T m} {d : ℕ}
    (E : MarkedPrefix T H d) (hd : d < m) : MarkedPrefix T H (d+1) := by
  let child := (H.frontier (d+1)).trans (childFrontierHomeomorph T d).symm
  have hc (a : CorrectedTrace T d) : child (childMark (T.sign (d+1)) a) =
      childMark (childSign T d) (H.trace d a) := by
    change (childFrontierHomeomorph T d).symm (H.frontier (d+1) (childMark (T.sign (d+1)) a)) = _
    rw [H.child_eq d hd, Homeomorph.symm_apply_apply]
  have hp (a : CorrectedTrace T d) : E.e (parentMark (reparamAttach T d) a) =
      parentMark (attachingMap T d) (H.trace d a) := by
    change E.e (correctedFrontier T d (correctedFrontierMark T d a)) =
      frontierInclusion T d (rawFrontierMark T d (H.trace d a))
    rw [E.frontier_eq, H.parent_eq d hd]
  let h := adjunctionCongr child E.e (H.trace d) hc hp
  let e : Corrected T (d+1) ≃ₜ Raw T (d+1) := (successorHomeomorph T d).symm.trans h
  refine ⟨e, ?_, ?_⟩
  · intro a
    have hm : PlacementContractR3.rootMark T (d+1) a =
        PlacementContractR3.stageMap T (Nat.le_succ d) (PlacementContractR3.rootMark T d a) := rfl
    rw [hm, ← ActualCorrectedFrontier.successorHomeomorph_parent]
    change h ((successorHomeomorph T d).symm
      (successorHomeomorph T d (FiniteKinkMarkedAttachment.parentInclusion _ _ _))) = _
    rw [Homeomorph.symm_apply_apply]
    change step T d (E.e (PlacementContractR3.rootMark T d a)) = Consumers.rootAttaching T (d+1) a
    rw [E.root_eq]
    rfl
  · rintro ⟨w, p⟩
    change e (PlacementContractR3.blockIn T (d+1) (d+1) le_rfl w p) = _
    rw [← ActualCorrectedFrontier.successorHomeomorph_child]
    change h ((successorHomeomorph T d).symm
      (successorHomeomorph T d (FiniteKinkMarkedAttachment.childInclusion _ _ _ _))) = _
    rw [Homeomorph.symm_apply_apply, frontierInclusion_succ]
    rfl

def markedPrefix (T : LevelTree) {m : ℕ} (H : Rectification T m) (d : ℕ)
    (hd : d ≤ m) : MarkedPrefix T H d :=
  Nat.rec (motive := fun d => d ≤ m → MarkedPrefix T H d) (fun _ => start T H)
    (fun _ ih hs => successor (ih (Nat.le_of_lt hs)) hs) d hd

theorem markedPrefix_parent (T : LevelTree) {m : ℕ} (H : Rectification T m) (d : ℕ)
    (hd : d < m) (x : Corrected T d) :
    (markedPrefix T H (d+1) hd).e (PlacementContractR3.stageMap T (Nat.le_succ d) x) =
      step T d ((markedPrefix T H d (Nat.le_of_lt hd)).e x) := by
  change (successor (markedPrefix T H d (Nat.le_of_lt hd)) hd).e _ = _
  rw [← ActualCorrectedFrontier.successorHomeomorph_parent]
  simp only [successor, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  rfl

def rawStageComparison (T : LevelTree) (H : Rectification T 5) :
    PlacementContractR3.RawStageComparison T :=
  let E := markedPrefix T H 5 le_rfl
  ⟨E.e, E.root_eq⟩

/-- The first parent equation for the block-identity recursion. The full
input torus is read after the correction determined by the child equation. -/
def PointwiseParentComparison (T : LevelTree) (d : ℕ) : Prop :=
  ∀ a : RawTrace T d, correctedFrontierMark T d (traceFromRaw T d a) =
    rawFrontierMark T d a

def identityRectification (T : LevelTree) (m : ℕ)
    (h : ∀ d < m, PointwiseParentComparison T d) : Rectification T m := by
  refine ⟨fun _ => Homeomorph.refl _, rfl, fun d => (traceFromRaw T d).symm, ?_, ?_⟩
  · intro d _ a
    simpa using traceFromRaw_child T d ((traceFromRaw T d).symm a)
  · intro d hd a
    simpa using h d hd ((traceFromRaw T d).symm a)

theorem identityBlocks_of_pointwise (T : LevelTree) (m : ℕ)
    (h : ∀ d < m, PointwiseParentComparison T d) : Nonempty (Rectification T m) :=
  ⟨identityRectification T m h⟩

/-- With identity block reads the child map determines the trace parameter,
so the full parent equation is necessary for this particular recursion. -/
theorem pointwise_of_identityBlocks {T : LevelTree} {m : ℕ} (H : Rectification T m)
    (hidentity : ∀ d, H.frontier d = Homeomorph.refl _) (d : ℕ) (hd : d < m) :
    PointwiseParentComparison T d := by
  intro a
  have hc := H.child_eq d hd (traceFromRaw T d a)
  rw [hidentity, Homeomorph.refl_apply, traceFromRaw_child] at hc
  have ht : a = H.trace d (traceFromRaw T d a) :=
    (FiniteKinkMarkedAttachment.injective_childMark _)
      ((childFrontierHomeomorph T d).injective hc)
  have hp := H.parent_eq d hd (traceFromRaw T d a)
  simpa only [hidentity, Homeomorph.refl_apply, id_eq, ← ht] using hp

theorem nonempty_rectification_zero (T : LevelTree) : Nonempty (Rectification T 0) :=
  identityBlocks_of_pointwise T 0 (fun _ h => (Nat.not_lt_zero _ h).elim)

end Poincare4D.R10F.RawStages
