import OriginalInteriorRegularity

/-! The actual five-dimensional capped W, its ORIGINAL native interval model,
and the original interior correction.  Reindexing to `fiveModel` is discharged
by the existing exact critical-point equivalence, not an atlas replacement. -/

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualInteriorCorrectionRegularity

open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism ProperJointHandles ProperMorseHandleCharts
open ActualJointRoundingContract AllStrataCommonCut ActualInteriorMorseCorrection

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U : Set P))}
  {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ}

/-- The original interior rounding is noncritical in the original native-Icc
model of the SAME W.  The model-strip inequality is the genuine rounded one. -/
theorem actual_interior_corrected_noncritical
    (A : JointRoundings F c η) (p : InteriorAt (g := g) (u := u) (v := v) c)
    {y : MorseModel 5} (hy : morseNorm 5 y < (A.qI p).R₂)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hval : |modelSublevelFamily (F.interior.hk p.val) (g p.val.val)
        (A.qI p).ε (A.qI p).r (A.qI p).δ (A.qI p).R₀ (A.qI p).R₁ s y| ≤
      2 * (A.qI p).τ) :
    ¬ IsCriticalPointAt ((𝓘(ℝ, Euclidean4)).prod (𝓡∂ 1))
      (fun z => g z + interiorCorrection (D := A.DI p) (q := A.qI p) (z, s))
      ((A.DI p).χ y) := by
  have hfive : ¬ IsCriticalPointAt fiveModel
      (fun z => g z + interiorCorrection (D := A.DI p) (q := A.qI p) (z, s))
      ((A.DI p).χ y) :=
    add_interiorCorrection_mfderiv_ne_zero (D := A.DI p) (q := A.qI p) hy s hs hval
  intro hcrit
  apply hfive
  exact (isCriticalPointAt_transContinuousLinearEquiv_iff
    ((𝓘(ℝ, Euclidean4)).prod (𝓡∂ 1)) fiveCoordinates _ _).mpr hcrit

end Poincare4D.ActualInteriorCorrectionRegularity

#print axioms Poincare4D.ActualInteriorCorrectionRegularity.actual_interior_corrected_noncritical
