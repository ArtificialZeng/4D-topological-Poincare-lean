import CornerTarget
import TruncatedC3Incidence
import IncomingAtlas

/-! # CL-ACTUAL-C3-CORNER-FORMULA: frozen Stage 2 targets (diagnosis from the actual formula)

**Physical (`physicalCornerTarget`).** The displayed PHYSICAL curve is the time-`1/8` slice of `cornerRadii` on the
original positive crossing angles. It is exactly the closed realization of the ORIGINAL track at `t = 1/8` (the Stage 1
link). At `r = 1/8` it has one-sided velocities `(-(9/8) a₁, 0)` from the left and `(0, (9/8) a₂)` from the right.
These are nonzero and linearly independent, so the physical curve is not differentiable at `r = 1/8`.

**Native (`nativeCornerTarget`).** One member `i` of the SAME `ieFamily` atlas of the native manifold `ieSet T v`
reads the ORIGINAL map near `r = 1/8` as the physical curve plus a constant. That map is
`r ↦ truncC3Map T w (Sum.inr (1/8, radialSource r))`. Its literal chart value `fMap i` agrees with the physical curve
on a neighbourhood. Hence the ORIGINAL map into the native manifold is not `MDifferentiableAt` at `r = 1/8`.

NOT claimed:
- that the original C3 has no smooth or immersed reparametrization, rounding or isotopy;
- anything about Freedman's theorem: a corner in OUR literal parametrization is not a defect of it;
- any general smoothing. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3CornerFormula
open Set Metric Filter Topology unitInterval
open scoped Manifold ContDiff
open GlobalSelfPlumbing (normalRadius portRadius)
open ManifoldRelativeImmersion (JFour)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ActualThirdCoreTrack (thirdCoreTrack radialSource crossingAngles)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily FIndex fSrc fMap)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)

/-- The displayed physical curve: the time-`1/8` slice on the original positive crossing angles. -/
def physicalCurve (r : ℝ) : ℂ × ℂ :=
  ((cornerRadii ((1/8 : ℝ), r)).1 • ((crossingAngles false).1 : ℂ),
   (cornerRadii ((1/8 : ℝ), r)).2 • ((crossingAngles false).2 : ℂ))

/-- The left velocity at `r = 1/8`. -/
def leftVelocity : ℂ × ℂ := ((-(9/8 : ℝ)) • ((crossingAngles false).1 : ℂ), 0)

/-- The right velocity at `r = 1/8`. -/
def rightVelocity : ℂ × ℂ := (0, (9/8 : ℝ) • ((crossingAngles false).2 : ℂ))

/-- **Frozen Stage 2, physical.** -/
def physicalCornerTarget : Prop :=
  HasDerivWithinAt physicalCurve leftVelocity (Iic (1/8)) (1/8) ∧
  HasDerivWithinAt physicalCurve rightVelocity (Ici (1/8)) (1/8) ∧
  leftVelocity ≠ 0 ∧ rightVelocity ≠ 0 ∧ (∀ c : ℝ, leftVelocity ≠ c • rightVelocity) ∧
  ¬ DifferentiableAt ℝ physicalCurve (1/8) ∧
  ∀ (T : LevelTree) (w : Vertex T 2),
    T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = false →
    ∀ (r : ℝ), 0 < r → r < 1/4 →
    ∃ p : GlobalSelfPlumbing.LocalPatch (T.sign 1 (T.children 1 w).1 (T.children 1 w).2),
      thirdCoreTrack T w ⟨1/8, by norm_num, by norm_num⟩
          (radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) r) =
        blockIn T 1 (T.children 1 w).1
          (FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 p) ∧
      KinkyPlumbing.closedRealization (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
        (by norm_num : normalRadius ≤ portRadius) p = physicalCurve r

/-- The ORIGINAL map at `t = 1/8`, as a curve in the native manifold. -/
def nativeCurve (T : LevelTree) (w : Vertex T 2) (r : ℝ) : ieSet T (T.children 1 w).1 :=
  truncC3Map T w (Sum.inr ⟨(⟨1/8, by norm_num, by norm_num⟩,
    radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) r), by norm_num [t₁]⟩)

/-- **Frozen Stage 2, native.** -/
def nativeCornerTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2),
    T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = false →
    letI := ThreeStageSmoothAtlas.lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := ThreeStageSmoothAtlas.lIsManifold (ieFamily T (T.children 1 w).1)
    ∃ (i : FIndex T (T.children 1 w).1) (c : ℂ × ℂ),
      (∀ᶠ r in 𝓝 (1/8 : ℝ), ∃ h : physicalCurve r + c ∈ fSrc T (T.children 1 w).1 i,
        nativeCurve T w r = fMap T (T.children 1 w).1 i ⟨physicalCurve r + c, h⟩) ∧
      ¬ MDifferentiableAt 𝓘(ℝ, ℝ) JFour (nativeCurve T w) (1/8)

theorem physicalCornerExactRaw (h : physicalCornerTarget) : physicalCornerTarget := h

theorem nativeCornerExactRaw (h : nativeCornerTarget) : nativeCornerTarget := h

end Poincare4D.ActualC3CornerFormula
#print axioms Poincare4D.ActualC3CornerFormula.physicalCornerTarget
#print axioms Poincare4D.ActualC3CornerFormula.nativeCornerTarget
