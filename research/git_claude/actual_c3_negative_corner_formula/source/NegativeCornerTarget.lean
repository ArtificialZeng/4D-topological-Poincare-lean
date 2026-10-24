import NegativeLocalTarget

/-! # CL-RESUME-C3-NEGATIVE-CORNER: frozen main target (after the first-formula check `negativeLocalTarget_holds`)

The statement is for every original `T`, `w` with plumbing sign `true`, every `t : I` and every `0 < r < 1/4`, at the
ORIGINAL `radialSource`. It gives the SAME `thirdCoreTrack` as `blockIn T 1 v (localInclusion p)`, together with the
ACTUAL ambient value of `closedRealization p`. With `ρ = (1 - t)/8` and `s = 3π/2 + r - 1/8`:
- `r ≤ 1/8`: `(ρ • e^{is}, ρ • e^{is})`. The radii are EQUAL and the angles MOVE with `r`. This is not the positive
  radial plane.
- `r > 1/8`: `(ρ • e^{i3π/2}, (ρ + (1+t)(r - 1/8)) • e^{i3π/2})`. The angles are fixed and the second radius moves.

**Notation adjustment.** The contract writes `p : LocalPatch true`. Since `localInclusion (T.sign 1 v) j` needs
`p : LocalPatch (T.sign 1 v j)`, which equals `true` only propositionally (by the hypothesis), the patch type is
`LocalPatch (T.sign 1 v j)`. The positive corner target `7dddb35fb` does the same.

NOT claimed: that the positive radius homeomorphism resolves the negative corner; global smoothing; Whitney disks;
DET; a global immersion. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3NegativeCornerFormula
open Set Metric Topology unitInterval
open GlobalSelfPlumbing (normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ActualThirdCoreTrack (thirdCoreTrack radialSource)

/-- **Frozen main target.** -/
def negativeCornerTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2),
    T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true →
    ∀ (t : I) (r : ℝ), 0 < r → r < 1/4 →
    ∃ p : GlobalSelfPlumbing.LocalPatch (T.sign 1 (T.children 1 w).1 (T.children 1 w).2),
      thirdCoreTrack T w t (radialSource (T.kinkCount 2 w)
        (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) r) =
        blockIn T 1 (T.children 1 w).1
          (FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 p) ∧
      KinkyPlumbing.closedRealization (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
        (by norm_num : normalRadius ≤ portRadius) p =
        (let rho := (1 - (t : ℝ)) / 8
         let s := 3 * Real.pi / 2 + r - 1 / 8
         if r ≤ 1/8 then (rho • (Circle.exp s : ℂ), rho • (Circle.exp s : ℂ))
         else (rho • (Circle.exp (3 * Real.pi / 2) : ℂ),
           (rho + (1 + (t : ℝ)) * (r - 1/8)) • (Circle.exp (3 * Real.pi / 2) : ℂ)))

theorem negativeCornerExactRaw (h : negativeCornerTarget) : negativeCornerTarget := h

end Poincare4D.ActualC3NegativeCornerFormula
#print axioms Poincare4D.ActualC3NegativeCornerFormula.negativeCornerTarget
