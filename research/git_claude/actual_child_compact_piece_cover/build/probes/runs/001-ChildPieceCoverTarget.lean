import ChildCoreGerm

/-! # CL-RESUME-CHILD-COMPACT-PIECE-COVER: frozen target

The consumer is Codex-3's `collaredFiniteHitsTarget_holds` (`286ffc35e`). It needs a finite family of GLOBAL
`ContMDiff IPlane JFour ∞` plane maps with compact parameter sets whose images cover the actual compact map. This target
supplies the ORIGINAL child-core part of that cover in the native manifold `ieSet T (parent w)`. Kink double points and
port transition circles are included.

1. **Local, actual (`childLocalPieceTarget`).** At every interior `x`:
   - there is `δ > 0` with `closedBall x δ ⊆ ball 0 (outerRadius m)`;
   - a child block chart `i` contains `(y, 0)` in its source for every `y` of that ball;
   - a GLOBALLY smooth `e : ℂ → ieSet` equals both the actual chart value `lChartDiffeo … (childChartIndex T w i) (y, 0)`
     and the LITERAL `truncC3Map T w (Sum.inl y)` at every `y ∈ closedBall x δ`.
2. **Finite (`childCompactPieceCoverTarget`, the contract's form).** For EVERY compact `K ⊆ ball 0 (outerRadius m)`:
   - finitely many globally smooth `e i` with compact `L i`;
   - every `x ∈ K` has its ORIGINAL core value `truncC3Map T w (Sum.inl ⟨x, hx⟩)` in some `e i '' L i`.
   `K = ∅` is allowed.

No smoothness, cover, chart or germ premise is assumed.

NOT claimed: the child boundary or time-zero seam, cylinder angular patches, the full C3 cover, Whitney/DET, the
theorem. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualChildCompactPieceCover
open Set Metric Topology
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Ambient)
open ManifoldRelativeImmersion (IPlane JFour)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteKinkPorts (Label outerRadius)
open ThreeStageSmoothAtlas (blockSrc lChartDiffeo lChartedSpace lIsManifold)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily)
open ActualTruncatedThirdCoreIncidence (truncC3Map)
open ActualChildCoreNativeGerms (childChartIndex)

/-- **Frozen local target**: the actual clamped chart piece at every interior point. -/
def childLocalPieceTarget : Prop :=
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ x : ℂ, ‖x‖ < outerRadius (T.kinkCount 2 w) →
      ∃ δ : ℝ, 0 < δ ∧ closedBall x δ ⊆ ball 0 (outerRadius (T.kinkCount 2 w)) ∧
        ∃ (i : Option (Label (T.kinkCount 2 w))) (e : ℂ → ieSet T (T.children 1 w).1),
          ContMDiff IPlane JFour ∞ e ∧
          (∀ y ∈ closedBall x δ, ∃ hy : ((y, 0) : Ambient) ∈ blockSrc i,
            e y = (lChartDiffeo (ieFamily T (T.children 1 w).1) (childChartIndex T w i)).toPartialEquiv (y, 0)) ∧
          ∀ y ∈ closedBall x δ, ∀ hy : y ∈ FiniteKinkCore.SourceDisk (T.kinkCount 2 w),
            e y = truncC3Map T w (Sum.inl ⟨y, hy⟩)

/-- **Frozen finite target** (the contract's form). -/
def childCompactPieceCoverTarget : Prop :=
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 (outerRadius (T.kinkCount 2 w)) →
      ∃ n : ℕ, ∃ e : Fin n → ℂ → ieSet T (T.children 1 w).1, ∃ L : Fin n → Set ℂ,
        (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (L i)) ∧
        (∀ x ∈ K, ∀ hx : x ∈ FiniteKinkCore.SourceDisk (T.kinkCount 2 w),
          ∃ i, ∃ z ∈ L i, e i z = truncC3Map T w (Sum.inl ⟨x, hx⟩))

/-- **Frozen full target.** -/
def childPieceCoverTarget : Prop := childLocalPieceTarget ∧ childCompactPieceCoverTarget

/-- The frozen literal raw consumer. -/
theorem childPieceCoverExactRaw (h : childPieceCoverTarget) : childPieceCoverTarget := h

end Poincare4D.ActualChildCompactPieceCover
#print axioms Poincare4D.ActualChildCompactPieceCover.childPieceCoverExactRaw
