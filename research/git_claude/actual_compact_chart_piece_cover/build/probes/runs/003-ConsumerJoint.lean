import CompactChartPiece
import LocalBranchTarget
/-! Diagnostic only (not a receipt): my producer and root's frozen consumer target load TOGETHER on the consumer's
path, and the `ieSet` specialization accepts root's `fSrc` membership shape with `g = branchCoord ∘ (re, im)`. -/
open Poincare4D FiniteBranchingPlumbingTower ThreeStageSmoothAtlas.Incoming
example (T : LevelTree) (w : Vertex T 2) (b : Bool) (idx : FIndex T (T.children 1 w).1)
    (hg : ContDiff ℝ ⊤ (fun z : ℂ => ActualLocalTrackBranchReadout.branchCoord T w b (z.re, z.im)))
    (K : Set ℂ) (hK : IsCompact K)
    (hKs : ∀ x ∈ K, ActualLocalTrackBranchReadout.branchCoord T w b (x.re, x.im) ∈ fSrc T (T.children 1 w).1 idx) :=
  ActualCompactChartPieceCover.ieChartCompactPieceCoverTarget_holds T (T.children 1 w).1 idx
    (fun z => ActualLocalTrackBranchReadout.branchCoord T w b (z.re, z.im)) (hg.of_le le_top) K hK hKs
