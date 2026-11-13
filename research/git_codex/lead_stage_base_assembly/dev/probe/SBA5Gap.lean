import SBA5Injectivity
import SBA5AtlasTransport

/-! Residual A5 obligations. This file is a Prop/data interface, not a proof
that the frozen leaves are insufficient. The StageBase candidate hit the
three-attempt limit; the remaining geometric/relative fields are not proved.
No axiom and no inhabitant of AssemblyResidualTarget is introduced. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
namespace Poincare4D.SBA5
open GlobalSelfPlumbing (Ambient)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage physicalBoundary)
open SmoothStageLead ParentCollarLead

/-- The fields not discharged by the successful transport/injectivity modules.
The map and width are fixed; they cannot be replaced by arbitrary collar data. -/
structure CollarRemainder {T : LevelTree} {m : ℕ} (B : StageBase T m)
    (s : SeamIndex T m) (P : Parent s) (C : Child s) where
  emb : ∀ τ₀ : ℝ, IsOpenEmbedding
    (fun q : (seamModel s.delta (width s P C) ∩ phaseWindow τ₀ : Set Ambient) => glued s P C q)
  off_seams : ∀ q ∈ seamModel s.delta (width s P C),
    glued s P C q ∈ seamLocus T m → q ∈ seamModelCore s.delta
  off_others : ∀ q ∈ seamModel s.delta (width s P C),
    ∀ s' : SeamIndex T m, s' ≠ s → glued s P C q ∉ closedSeam T m s'
  boundary : ∀ q ∈ seamModel s.delta (width s P C),
    (glued s P C q ∈ physicalBoundary T m ↔ q ∈ seamModelBoundary s.delta)
  parentChart : ℝ → OpenPartialHomeomorph (Stage T m) H4
  parentChart_source : ∀ τ₀, (parentChart τ₀).source =
    glued s P C '' (parentPiece s.delta (width s P C) ∩ phaseWindow τ₀)
  parentChart_apply : ∀ τ₀, ∀ q ∈ parentPiece s.delta (width s P C) ∩ phaseWindow τ₀,
    (parentChart τ₀ (glued s P C q)).val = !₂[-q.1.im,q.1.re,q.2.re,q.2.im]
  parentChart_base : ∀ τ₀ j, Compat (parentChart τ₀) (B.chart j)
  childChart : ℝ → ℝ → OpenPartialHomeomorph (Stage T m) H4
  childChart_source : ∀ τ₀ θ₀, (childChart τ₀ θ₀).source =
    glued s P C '' (childPiece s.delta (width s P C) θ₀ ∩ phaseWindow τ₀)
  childChart_apply : ∀ τ₀ θ₀, ∀ q ∈ childPiece s.delta (width s P C) θ₀ ∩ phaseWindow τ₀,
    (childChart τ₀ θ₀ (glued s P C q)).val = !₂[s.delta-‖q.2‖,q.1.re,q.1.im,argNear θ₀ q.2]
  childChart_base : ∀ τ₀ θ₀ j, Compat (childChart τ₀ θ₀) (B.chart j)

/-- One explicit extra Prop. This is a broad residual A5 interface, not merely
parentChart_base. In particular it still requests the off-seam StageBase.
The A3 and plug inputs remain their exact frozen statements. -/
def AssemblyResidualTarget : Prop :=
  pcollCornerSmoothTarget → pcollA3OutsideTarget → pcollA3JunctionTarget → pcollParentHalfTarget →
  ∀ (T : LevelTree) (m : ℕ)
    (_A : ∀ d (v : Vertex T d), RawAtlas (T.sign d v))
    (P : ∀ s : SeamIndex T m, Parent s) (C : ∀ s : SeamIndex T m, Child s),
    ∃ B : StageBase T m, ∀ s : SeamIndex T m, Nonempty (CollarRemainder B s (P s) (C s))
end Poincare4D.SBA5
