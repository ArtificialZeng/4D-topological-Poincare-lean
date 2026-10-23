import CorrectedSeamSmoothPiecesTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualCorrectedSeamSmoothPiecesNext
open Set Metric Topology
open scoped ContDiff
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open ActualPeriodicBoundarySmoothPieces (Piece cell extension outsidePhysical)

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : correctedSeamSmoothPiecesTarget) :
  ∀ (n : ℕ) (parentSign : Fin n → Bool) (count : Fin n → ℕ) (childSign : ∀ k, Fin (count k) → Bool) (k : Fin n),
    -- closed convex pieces with globally smooth physical maps, covering exactly D
    (∀ i, IsClosed (piece parentSign k i) ∧ Convex ℝ (piece parentSign k i) ∧
      ContDiff ℝ ∞ (physicalMap parentSign k i)) ∧
    (⋃ i, piece parentSign k i) = D ∧
    -- each local piece: an actual original parent-kink local representative
    (∀ (j : Piece) (p : ℝ × ℂ) (hp : p ∈ piece parentSign k (.inl j)),
      ∃ r : GlobalSelfPlumbing.LocalPatch (parentSign k),
        KinkyPlumbing.closedRealization (parentSign k) (by norm_num : normalRadius ≤ portRadius) r =
          physicalMap parentSign k (.inl j) p ∧
        FiniteKinkPlumbing.localInclusion parentSign k r =
          CoreFramedTubeBridge.explicitAttachMap parentSign count k (seamPoint count k p hp.1.1.2) ∧
        CoreFramedTubeBridge.childrenInclusion parentSign count childSign
            ⟨k, FiniteCorrectedOuterMark.correctedMark (childSign k) (seamPoint count k p hp.1.1.2)⟩ =
          CoreFramedTubeBridge.parentInclusion parentSign count childSign (FiniteKinkPlumbing.localInclusion parentSign k r)) ∧
    -- the outside piece: an actual original parent Outside representative
    (∀ (p : ℝ × ℂ) (hp : p ∈ piece parentSign k (.inr ())),
      ∃ r : FiniteKinkPorts.Outside n,
        ((r.1 : Plane), (r.2 : Plane)) = physicalMap parentSign k (.inr ()) p ∧
        FiniteKinkPlumbing.outsideInclusion parentSign r =
          CoreFramedTubeBridge.explicitAttachMap parentSign count k (seamPoint count k p hp.1.2) ∧
        CoreFramedTubeBridge.childrenInclusion parentSign count childSign
            ⟨k, FiniteCorrectedOuterMark.correctedMark (childSign k) (seamPoint count k p hp.1.2)⟩ =
          CoreFramedTubeBridge.parentInclusion parentSign count childSign (FiniteKinkPlumbing.outsideInclusion parentSign r)) ∧
    -- the child side: actual outside representative with the existing smooth physical pair
    (∀ (p : ℝ × ℂ) (hp : p ∈ D),
      FiniteCorrectedOuterMark.correctedMark (childSign k) (seamPoint count k p hp.2) =
        FiniteKinkPlumbing.outsideInclusion (childSign k)
          (FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist (childSign k) (seamPoint count k p hp.2))) ∧
      (((FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist (childSign k) (seamPoint count k p hp.2))).1 : Plane),
        ((FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist (childSign k) (seamPoint count k p hp.2))).2 : Plane)) =
        ActualCorrectedMarkSmoothLiftNext.physical (childSign k) p) ∧
    -- the contract's LITERAL outside orientation fails (counterexample at (1/2, 0))
    ¬ (∀ (p : ℝ × ℂ) (hp : p ∈ piece parentSign k (.inr ())),
      ∃ r : FiniteKinkPorts.Outside n,
        ((r.1 : Plane), (r.2 : Plane)) = outsideF_literal parentSign k p ∧
        FiniteKinkPlumbing.outsideInclusion parentSign r =
          CoreFramedTubeBridge.explicitAttachMap parentSign count k (seamPoint count k p hp.1.2)) := h

end Poincare4D.ActualCorrectedSeamSmoothPiecesNext

#print axioms Poincare4D.ActualCorrectedSeamSmoothPiecesNext.exactRaw
