import TypeIIDiskFramedTarget

/-!
# CL-ACTUAL-TYPE-II-DISK-FRAMED: supplementary frozen raw target, the POINTWISE boundary (proof awaits root review)

Codex root's review `integration 71cfbdf31` asks that a set image not replace the original point parameters. The
second clause of `typeIIDiskFramedTarget` is a set equality. This target adds the pointwise form, for the ORIGINAL
boundary parametrization `innerCircleMap R u = collarMap R (u, 1)` of the truncated disk
(`WhiteheadSpanningDiskCollarRetained`):
- its point with source angle `u`, lifted by the ORIGINAL `boxLift W L`, is literally the chart point `(u, R, 0)` of
  `diskFramedBox`, for every level half-width `w`;
- in the design's twisted chart it is `(u, conj (relativeFrame u) · R, 0)`.

Not claimed: anything beyond these two identities and those of `typeIIDiskFramedTarget`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIDiskFramed

open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualTwistedLongitudeFraming (relativeFrame)

/-- **The original boundary, pointwise, in both product charts.** -/
def typeIIBoundaryPointwiseTarget : Prop :=
  ∀ {R : ℝ}, 0 < R → R ≤ 2 → ∀ (W L w : ℝ) (u : Real.Angle),
    boxLift W L (innerCircleMap R u) = diskFramedBox L w (u, ((R : ℝ) : ℂ), 0) ∧
    boxLift W L (innerCircleMap R u) =
      twistedBox L w (u, (starRingEnd ℂ) (relativeFrame u) * ((R : ℝ) : ℂ), 0)

end Poincare4D.ActualTypeIIDiskFramed
