"""Generate the FROZEN Target/Raw of CL-ACTUAL-CORRECTED-SEAM-SMOOTH-PIECES (integration c924b14bd).

All formulas are the contract's, with ONE reported correction: the outside time is `2 - 2*t` (= symm(2t-1), by
`periodicFamily_second_half`) instead of the literal `2*t - 1`. The literal version's failure is frozen as the last
clause (counterexample `(1/2, 0)`). The parent normal uses the SAME `diskScale`: `(radius/normalRadius) • w`."""
import os
here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, '..', 'source')
HDR = '''noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualCorrectedSeamSmoothPiecesNext
open Set Metric Topology
open scoped ContDiff
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open ActualPeriodicBoundarySmoothPieces (Piece cell extension outsidePhysical)
'''
DEFS = '''/-- The seam parameter domain: closed phase interval × the WHOLE closed normal disk. -/
def D : Set (ℝ × ℂ) := Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) normalRadius

/-- The SAME parent `diskScale` normal. -/
def scaled {n : ℕ} (parentSign : Fin n → Bool) (k : Fin n) (w : ℂ) : ℂ :=
  (ExplicitFiniteGeneratorTubes.radius parentSign k / normalRadius) • w

/-- First-half real affine input to root's local cells. -/
def firstHalf {n : ℕ} (parentSign : Fin n → Bool) (k : Fin n) (p : ℝ × ℂ) : ActualPeriodicBoundarySmoothPieces.Coordinates :=
  (AffineMap.lineMap (BoundaryPeriodicLocal.leftParameter (parentSign k))
      (BoundaryPeriodicLocal.rightParameter (parentSign k)) (2 * p.1),
    (scaled parentSign k p.2).re, (scaled parentSign k p.2).im)

/-- Outside physical pair with the CORRECTED orientation (outside time `2 - 2t`) and the finite corridor translation. -/
def outsideF {n : ℕ} (parentSign : Fin n → Bool) (k : Fin n) (p : ℝ × ℂ) : Plane × Plane :=
  (FiniteKinkGeneratorTubes.translation k
      (outsidePhysical (parentSign k) (2 - 2 * p.1, (scaled parentSign k p.2).re, (scaled parentSign k p.2).im)).1,
    (outsidePhysical (parentSign k) (2 - 2 * p.1, (scaled parentSign k p.2).re, (scaled parentSign k p.2).im)).2)

/-- The contract's LITERAL outside formula (outside time `2t - 1`); its failure is the last clause. -/
def outsideF_literal {n : ℕ} (parentSign : Fin n → Bool) (k : Fin n) (p : ℝ × ℂ) : Plane × Plane :=
  (FiniteKinkGeneratorTubes.translation k
      (outsidePhysical (parentSign k) (2 * p.1 - 1, (scaled parentSign k p.2).re, (scaled parentSign k p.2).im)).1,
    (outsidePhysical (parentSign k) (2 * p.1 - 1, (scaled parentSign k p.2).re, (scaled parentSign k p.2).im)).2)

/-- The 19 closed convex parameter pieces. -/
def piece {n : ℕ} (parentSign : Fin n → Bool) (k : Fin n) : Piece ⊕ Unit → Set (ℝ × ℂ)
  | .inl j => D ∩ {p | p.1 ≤ 1/2} ∩ firstHalf parentSign k ⁻¹' cell (parentSign k) j
  | .inr _ => D ∩ {p | 1/2 ≤ p.1}

/-- The physical maps (globally defined on `ℝ × ℂ`). -/
def physicalMap {n : ℕ} (parentSign : Fin n → Bool) (k : Fin n) : Piece ⊕ Unit → ℝ × ℂ → Plane × Plane
  | .inl j => extension (parentSign k) j ∘ firstHalf parentSign k
  | .inr _ => outsideF parentSign k

/-- The seam point `a(p)`. -/
def seamPoint {n : ℕ} (count : Fin n → ℕ) (k : Fin n) (p : ℝ × ℂ) (hw : p.2 ∈ closedBall (0:ℂ) normalRadius) :
    FiniteKinkPorts.OuterTorus (count k) :=
  ((FiniteOuterCoordinates.circleCoordinate (count k)).symm (p.1 : loopCircle), ⟨p.2, hw⟩)

'''
BODY = '''  ∀ (n : ℕ) (parentSign : Fin n → Bool) (count : Fin n → ℕ) (childSign : ∀ k, Fin (count k) → Bool) (k : Fin n),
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
          CoreFramedTubeBridge.explicitAttachMap parentSign count k (seamPoint count k p hp.1.2))'''
DOC = '''/-- **UNPROVED specification (CL-ACTUAL-CORRECTED-SEAM-SMOOTH-PIECES).** For EVERY original `n`, `parentSign`,
`count`, `childSign` and `k`: a 19-piece closed convex cover of the WHOLE seam domain `D` (phase `[0,1]` × the closed
normal disk). On each piece the ORIGINAL `explicitAttachMap` point has an ACTUAL parent representative realized by a
globally smooth physical map. On the child side the original `correctedMark` has the existing smooth physical pair.
The whole seam equality comes through the original `corrected_coherence`.

The outside orientation is CORRECTED to `2 - 2t`; the literal `2t - 1` is proved false. NOT claimed: Kirby zero
framing, full Stage PS atlas, general position, 4.3, DET. -/
def correctedSeamSmoothPiecesTarget : Prop :=
'''
tgt = ('import BoundarySmoothPiecesMain\nimport CorrectedMarkSmoothLiftTarget\n'
       'import Poincare4D.Freedman.Casson.FiniteCancellation.ExplicitCorrectedAttachment\n'
       'import Poincare4D.FiniteCorridorEmbeddings\n\n'
       '/-! CL-ACTUAL-CORRECTED-SEAM-SMOOTH-PIECES: the FROZEN target (generated by `spec/gen_target.py`). -/\n\n'
       + HDR + '\n' + DEFS + DOC + BODY + '\n\nend Poincare4D.ActualCorrectedSeamSmoothPiecesNext\n\n'
       '#print axioms Poincare4D.ActualCorrectedSeamSmoothPiecesNext.correctedSeamSmoothPiecesTarget\n')
open(os.path.join(out, 'CorrectedSeamSmoothPiecesTarget.lean'), 'w').write(tgt)
raw = ('import CorrectedSeamSmoothPiecesTarget\n\n' + HDR + '\n'
       '/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/\n'
       'theorem exactRaw (h : correctedSeamSmoothPiecesTarget) :\n' + BODY + ' := h\n\n'
       'end Poincare4D.ActualCorrectedSeamSmoothPiecesNext\n\n'
       '#print axioms Poincare4D.ActualCorrectedSeamSmoothPiecesNext.exactRaw\n')
open(os.path.join(out, 'CorrectedSeamSmoothPiecesRaw.lean'), 'w').write(raw)
print('ok')
