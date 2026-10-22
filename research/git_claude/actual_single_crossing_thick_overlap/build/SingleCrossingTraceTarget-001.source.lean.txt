import SingleCrossingThickTarget

/-!
# CL-ACTUAL-SINGLE-CROSSING-THICK-OVERLAP frozen target (CP3: the first-handle trace gap)

Contract `6e65f4bee` CP3, after CP1/CP2 (`a3a5596ae`).

* `beltGapTarget` states the precise gap, for EVERY original Morse chart `D`.
  - The full belt normal tube is NOT contained in the original `closedHandle D`. Its positive coordinate has norm
    `√(r² + ‖n‖²) > r` when `n ≠ 0`, while the handle's is at most `r`.
  - The original handle meets the upper level `c + r²/2` exactly in its belt sphere.
* `domeLeafTarget` is the first SAME-original-trace leaf: the domed first handle `domeHandle D = χ ∘ domeModel D`, of
  negative width `s = 2r`, in the SAME chart. It claims:
  - the explicit norm bound `3r`, so the dome lies in the chart source and smooth ball;
  - a closed embedding with independently specified image `χ '' domeSet D`;
  - containment of the WHOLE old closed handle;
  - the exact value formula, with every positive-face point at the belt level;
  - the literal full belt tube on the positive face, in both directions;
  - the exact curved lower cap `-s²‖x‖² + (r² + s²‖x‖²)‖y‖² ≤ -2h`, which is NOT the standard face `‖x‖ = 1`.

NOT claimed, and remaining OPEN as the hard M3 leaf: the SAME-W relative comparison of
`oldLower ∪ range (closedHandle D)` with `oldLower ∪ range (domeHandle D)` plus its actual regular collar. That
comparison must preserve old lower and vertical-side marks, give forward/inverse seam equations, and identify the
outgoing full tube with the SAME `B`. No successful model-realization homeomorphism is an input here.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.SingleCrossingThickOverlap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment DifferentialGeometry.Topology.Morse.CellAttachment
open ProperMorseHandleAttachment ActualMorseLevelSpheres

variable {n k : ℕ} {hk : k ≤ n} {c : ℝ}
variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
variable {I : ModelWithCorners ℝ (MorseModel n) H} {f : X → ℝ}

/-- The independent negative width `s = 2 r` of the dome (`r = handleRadius D`). With `s = r` the dome would not
contain the old core, whose negative extent is `√3 r`. -/
def domeWidth (D : MorseChart n k hk c I f) : ℝ := 2 * handleRadius D

/-- The domed model handle on `StandardHandle k (n-k)`: negative coordinate `s • x`, positive coordinate
`√(r² + ‖s • x‖²) • y`. -/
def domeModel (D : MorseChart n k hk c I f) (p : StandardHandle k (n-k)) : MorseModel n :=
  recombine hk (domeWidth D • (p.1 : EuclideanSpace ℝ (Fin k)))
    (Real.sqrt (handleRadius D ^ 2 + ‖domeWidth D • (p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) •
      (p.2 : EuclideanSpace ℝ (Fin (n-k))))

/-- The domed handle in the SAME original chart. -/
def domeHandle (D : MorseChart n k hk c I f) (p : StandardHandle k (n-k)) : X := D.χ (domeModel D p)

/-- The independently specified coordinate image of the dome. -/
def domeSet (D : MorseChart n k hk c I f) : Set (MorseModel n) :=
  {q | ‖negPart hk q‖ ≤ domeWidth D ∧ ‖posPart hk q‖ ^ 2 ≤ handleRadius D ^ 2 + ‖negPart hk q‖ ^ 2}

/-- The dome source point `(n/s, v)` of a belt tube point `(n, v)`. -/
def domeBeltSource (D : MorseChart n k hk c I f) (w : BeltTubeDomain D) : StandardHandle k (n-k) :=
  (⟨(domeWidth D)⁻¹ • w.1.val, by
    have hr := beltNormalRadius_pos D
    have hs : 0 < domeWidth D := by unfold domeWidth; positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
    calc (domeWidth D)⁻¹ * ‖w.1.val‖ ≤ (domeWidth D)⁻¹ * handleRadius D :=
          mul_le_mul_of_nonneg_left w.1.2.le (inv_pos.2 hs).le
      _ ≤ 1 := by unfold domeWidth; rw [mul_inv, mul_assoc, inv_mul_cancel₀ hr.ne']; norm_num⟩,
    cellBoundaryInclusion (n-k) w.2)

/-- CP3 (gap, part 1): the full belt normal tube is NOT a face of the original closed handle. A belt tube point with
nonzero normal has positive Morse coordinate of norm `√(r² + ‖n‖²) > r`. The original closed handle meets the upper
level `c + r²/2` exactly in its belt sphere `{x = 0, ‖y‖ = 1}`. -/
def beltGapTarget : Prop :=
  ∀ D : MorseChart n k hk c I f,
    (∀ w : BeltTubeDomain D, w.1.val ≠ 0 → (beltTubeMap D w).val ∉ range (closedHandle D)) ∧
    ∀ p : StandardHandle k (n-k), f (closedHandle D p) = c + handleRadius D ^ 2 / 2 ↔
      (p.1 : EuclideanSpace ℝ (Fin k)) = 0 ∧ ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ = 1

/-- CP3 (first SAME-original-trace leaf): the domed first handle in the SAME original chart. It is a closed
embedding with an independently specified image and contains the whole old closed handle. Its positive face lies at
the belt level and carries the literal full belt tube. Its old-lower set is exactly the curved cap below, and that
cap is NOT the standard face `‖x‖ = 1`. -/
def domeLeafTarget : Prop :=
  ∀ D : MorseChart n k hk c I f,
    (∀ p, morseNorm n (domeModel D p) ≤ 3 * handleRadius D) ∧
    (∀ p, domeModel D p ∈ D.χ.source ∧ domeModel D p ∈ ball (0 : MorseModel n) D.smoothRadius) ∧
    (T2Space X → IsClosedEmbedding (domeHandle D)) ∧
    range (domeHandle D) = D.χ '' domeSet D ∧
    range (closedHandle D) ⊆ range (domeHandle D) ∧
    (∀ p, f (domeHandle D p) = c + 1/2 *
      ((handleRadius D ^ 2 + domeWidth D ^ 2 * ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) *
          ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ ^ 2 -
        domeWidth D ^ 2 * ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2)) ∧
    (∀ p, f (domeHandle D p) ≤ c - handleHeight D ↔
      -(domeWidth D ^ 2 * ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) +
          (handleRadius D ^ 2 + domeWidth D ^ 2 * ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) *
            ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ ^ 2 ≤ -(2 * handleHeight D)) ∧
    (∀ p, ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ = 1 → f (domeHandle D p) = c + handleRadius D ^ 2 / 2) ∧
    (∀ w : BeltTubeDomain D, domeHandle D (domeBeltSource D w) = (beltTubeMap D w).val) ∧
    (∀ p, ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ = 1 → ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ < 1/2 →
      domeHandle D p ∈ range (fun w : BeltTubeDomain D => (beltTubeMap D w).val)) ∧
    (∀ p, ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ = 1 → ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ = 1 →
      ¬ f (domeHandle D p) ≤ c - handleHeight D)

end Poincare4D.SingleCrossingThickOverlap

#print Poincare4D.SingleCrossingThickOverlap.beltGapTarget
#print Poincare4D.SingleCrossingThickOverlap.domeLeafTarget
