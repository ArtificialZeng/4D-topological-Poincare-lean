import ThirdCoreRadialMain

/-! # CL-RESUME-C3-NEGATIVE-CORNER: frozen first target (the ORIGINAL negative local coordinates)

These are the ORIGINAL `BoundaryPeriodicLocal.localCoordinates true` at the ORIGINAL
`radialLongitudinal true r = 3π/2 + r - 1/8`, on `0 < r < 1/4`. The definitions are unmodified.

**Proposed piecewise formula** (from the ORIGINAL `graph_middle`/`graph_right` definitions; it is a claim, not an
assumption):
- `r ≤ 1/8` (`graph` = identity): `(0, 3π/2 + r - 1/8, 3π/2 + r - 1/8)`. The normal coordinate is ZERO, so the polar
  radii are EQUAL and only the angles move.
- `r > 1/8` (`graph` reflects): `(1/8 - r, 3π/2, 3π/2)`. The angles are fixed and the normal coordinate moves.
- At `r = 1/8` both give `(0, 3π/2, 3π/2)`.

Two-sided nonempty witnesses: the formula is evaluated at `r = 1/16` (left) and `r = 3/16` (right). -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3NegativeCornerFormula
open Set Metric Topology
open ActualThirdCoreTrack (radialLongitudinal)

/-- **Frozen first target.** -/
def negativeLocalTarget : Prop :=
  (∀ r : ℝ, 0 < r → r < 1/4 →
    BoundaryPeriodicLocal.localCoordinates true (radialLongitudinal true r, 0, 0) =
      if r ≤ 1/8 then (0, 3*Real.pi/2+r-1/8, 3*Real.pi/2+r-1/8) else (1/8-r, 3*Real.pi/2, 3*Real.pi/2)) ∧
  BoundaryPeriodicLocal.localCoordinates true (radialLongitudinal true (1/16), 0, 0) =
    (0, 3*Real.pi/2+1/16-1/8, 3*Real.pi/2+1/16-1/8) ∧
  BoundaryPeriodicLocal.localCoordinates true (radialLongitudinal true (3/16), 0, 0) =
    (1/8-3/16, 3*Real.pi/2, 3*Real.pi/2)

theorem negativeLocalExactRaw (h : negativeLocalTarget) : negativeLocalTarget := h

end Poincare4D.ActualC3NegativeCornerFormula
#print axioms Poincare4D.ActualC3NegativeCornerFormula.negativeLocalTarget
