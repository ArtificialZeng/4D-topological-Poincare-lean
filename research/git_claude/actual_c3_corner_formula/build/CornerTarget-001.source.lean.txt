import ThirdCoreRadialMain

/-! # CL-ACTUAL-C3-CORNER-FORMULA: frozen Stage 1 target

Freedman 1982, printed pp. 385 and 388: C3 is the original core together with its cylinder, and Lemma 4.2 needs an
immersed surface.

The literal clipped SDR (`LocalPlumbingRetraction.homotopyAmbient C`, with `C = 2`) and the piecewise polar
boundary (`polarMap`, with radii `r + max (±s) 0`) may give the ORIGINAL third-core track a corner at the radial
parameter `r = 1/8`. This target is the exact formula of the SAME original quotient track at the ORIGINAL
`radialSource`, for every original `T` and `w` with POSITIVE plumbing sign (`false`). It covers the whole interval
`0 < r < 1/4`: the left side, `r = 1/8` and the right side.

`cornerRadii` only NAMES the displayed explicit pair; it is not a replacement parameter. There is no smoothness,
coordinate or readout premise.

A corner in OUR literal parametrization is NOT a defect of Freedman's theorem. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3CornerFormula
open Set Metric Topology unitInterval
open GlobalSelfPlumbing (normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ActualThirdCoreTrack (thirdCoreTrack radialSource crossingAngles)

/-- The explicit physical radius pair of the contract (a name only). -/
def cornerRadii (x : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - x.1) / 8 + (1 + x.1) * max (1 / 8 - x.2) 0,
   (1 - x.1) / 8 + (1 + x.1) * max (x.2 - 1 / 8) 0)

/-- **The frozen Stage 1 target.** -/
def cornerFormulaTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2),
    T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = false →
    ∀ (t : I) (r : ℝ), 0 < r → r < 1/4 →
    ∃ p : GlobalSelfPlumbing.LocalPatch
        (T.sign 1 (T.children 1 w).1 (T.children 1 w).2),
      thirdCoreTrack T w t (radialSource (T.kinkCount 2 w)
        (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) r) =
        blockIn T 1 (T.children 1 w).1
          (FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1)
            (T.children 1 w).2 p) ∧
      KinkyPlumbing.closedRealization
        (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
        (by norm_num : normalRadius ≤ portRadius) p =
        ((cornerRadii ((t:ℝ),r)).1 • ((crossingAngles false).1 : ℂ),
         (cornerRadii ((t:ℝ),r)).2 • ((crossingAngles false).2 : ℂ))

theorem cornerFormulaExactRaw (h : cornerFormulaTarget) : cornerFormulaTarget := h

end Poincare4D.ActualC3CornerFormula
#print axioms Poincare4D.ActualC3CornerFormula.cornerFormulaTarget
