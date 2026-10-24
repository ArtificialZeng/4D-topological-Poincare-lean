import OriginalSourceCollarMain

/-! # CL-RESUME-C3-SOURCE-SMOOTH-INVERSE: frozen target

The consumer is the compatibility of the original disk modification with the smooth structure of the ORIGINAL complex
plane. Root's `originalSourceCollar m sign x = (1 + x.1) • originalBoundaryCurve m sign x.2` gets:
- global smoothness `ContDiff ℝ ∞`;
- at every point `x` with `-1 < x.1`, a GENUINE local smooth inverse. This is an `OpenPartialHomeomorph` `e` with
  `x ∈ e.source`, `e = originalSourceCollar` pointwise on `e.source` (the source may be shrunk), `e` smooth on its
  source, and `e.symm` smooth on its target.

There is no successful diffeomorphism or rank hypothesis. Root's derivative, determinant
`(1+t) · speed · R²`, `speed > 0`, `R > 0` and exp formula are CONSUMED, not reproved.

NOT claimed: a global disk immersion, boundary or time-zero seam smoothing, Whitney/DET. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3SourceSmoothInverse
open Set Metric Function Topology
open scoped ContDiff
open ActualOriginalC3TransverseAssembly (originalSourceCollar)

/-- **The frozen target.** -/
def sourceSmoothInverseTarget : Prop :=
  (∀ (m : ℕ) (sign : Bool), ContDiff ℝ ∞ (originalSourceCollar m sign)) ∧
  ∀ (m : ℕ) (sign : Bool) (x : ℝ × ℝ), -1 < x.1 →
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) ℂ,
      x ∈ e.source ∧
      (∀ y ∈ e.source, e y = originalSourceCollar m sign y) ∧
      ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target

theorem sourceSmoothInverseExactRaw (h : sourceSmoothInverseTarget) : sourceSmoothInverseTarget := h

end Poincare4D.ActualC3SourceSmoothInverse
#print axioms Poincare4D.ActualC3SourceSmoothInverse.sourceSmoothInverseTarget
