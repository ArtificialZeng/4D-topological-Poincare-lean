import C3TerminalNegBoundary

/-! # CL-RESUME-C3-NEGATIVE-PIECE-COVER: frozen Target001

The consumer is root's `compactCrossDiskFamilyPreparationTarget_holds`. It takes finite families `e i : ℂ → X`, each
`ContMDiff IPlane JFour ∞`, with compact `K i`. So this target gives a TWO-piece smooth plane-image cover of the ACTUAL
negative corner window of the ORIGINAL baseline `truncC3Map`, INCLUDING the terminal time `t₁ = 1/4`. Nothing about the
whole C3 being globally smooth is claimed.

- **Pieces.** `eLeft`, `eRight : ℂ → ieSet T (parent w)` are both GLOBALLY `ContMDiff IPlane JFour ∞` under the
  ORIGINAL `lChartedSpace (ieFamily T (parent w))`.
- **Old chart.** On `pieceRect` each piece is the SAME `lChartDiffeo … (readoutIndex T w hk)` applied to the ORIGINAL
  branch (`negLeft` or `negRight`) plus `readoutShift T w`. The branches are root's `negativePhysical` on `r ≤ 1/8`
  and `r ≥ 1/8` respectively.
- **Pointwise labels at the TRUE parameters.** For `t ∈ Icc (1/16) (1/4)` and `r ∈ Icc (31/256) (33/256)`, the
  ORIGINAL value `truncC3Map (Sum.inr ⟨(⟨t, _⟩, radialSource (kinkCount 2 w) true r), _⟩)` is `eLeft (t + r i)` if
  `r ≤ 1/8` and `eRight (t + r i)` if `1/8 ≤ r`. Both hold at `r = 1/8`.
- **Cover.** `pieceRect = K` is compact, and the ORIGINAL window image lies in `eLeft '' K ∪ eRight '' K`.

NOT claimed: global C3 smoothness, the other angular pieces and child disks, cap general position, finiteness of source
pairs, genericity, the theorem. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3NegativePieceCover
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualThirdCoreTrack (radialSource)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas (lChartedSpace lChartDiffeo)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily)
open ManifoldRelativeImmersion (JFour IPlane)
open ActualC3NegativeNativeReadout (negativePhysical readoutIndex readoutShift)

/-- The ORIGINAL negative LEFT branch (equal radii, moving angle), on all of `ℝ²`. -/
def negLeft (x : ℝ × ℝ) : ℂ × ℂ :=
  (((1 - x.1) / 8 : ℝ) • ((Circle.exp (3 * Real.pi / 2 + x.2 - 1/8) : Circle) : ℂ),
    ((1 - x.1) / 8 : ℝ) • ((Circle.exp (3 * Real.pi / 2 + x.2 - 1/8) : Circle) : ℂ))

/-- The ORIGINAL negative RIGHT branch (fixed angle, moving second radius), on all of `ℝ²`. -/
def negRight (x : ℝ × ℝ) : ℂ × ℂ :=
  (((1 - x.1) / 8 : ℝ) • ((Circle.exp (3 * Real.pi / 2) : Circle) : ℂ),
    ((1 - x.1) / 8 + (1 + x.1) * (x.2 - 1/8) : ℝ) • ((Circle.exp (3 * Real.pi / 2) : Circle) : ℂ))

/-- The compact parameter rectangle `K`. -/
def pieceRect : Set ℂ :=
  {z | z.re ∈ Icc (1/16 : ℝ) (1/4) ∧ z.im ∈ Icc (31/256 : ℝ) (33/256)}

/-- The ORIGINAL window image: the literal `truncC3Map` on the negative corner window, `t` up to `t₁ = 1/4`. -/
def originalWindow (T : LevelTree) (w : Vertex T 2) : Set (ieSet T (T.children 1 w).1) :=
  {y | ∃ (t r : ℝ) (h0 : t ∈ I) (h1 : ((⟨t, h0⟩ : I) : ℝ) ≤ t₁),
    t ∈ Icc (1/16 : ℝ) (1/4) ∧ r ∈ Icc (31/256 : ℝ) (33/256) ∧
    y = truncC3Map T w (Sum.inr ⟨(⟨t, h0⟩, radialSource (T.kinkCount 2 w) true r), h1⟩)}

/-- **Frozen Target001.** -/
def negativePieceCoverTarget : Prop :=
  -- the branches are the ORIGINAL readout formula on their sides
  (∀ x : ℝ × ℝ, x.2 ≤ 1/8 → negativePhysical x = negLeft x) ∧
  (∀ x : ℝ × ℝ, 1/8 ≤ x.2 → negativePhysical x = negRight x) ∧
  IsCompact pieceRect ∧
  ∀ (T : LevelTree) (w : Vertex T 2) (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    ∃ eLeft eRight : ℂ → ieSet T (T.children 1 w).1,
      ContMDiff IPlane JFour ∞ eLeft ∧ ContMDiff IPlane JFour ∞ eRight ∧
      -- the SAME old chart and shift, at the true parameters
      (∀ z ∈ pieceRect, eLeft z = (lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)).toPartialEquiv
        (negLeft (z.re, z.im) + readoutShift T w)) ∧
      (∀ z ∈ pieceRect, eRight z = (lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)).toPartialEquiv
        (negRight (z.re, z.im) + readoutShift T w)) ∧
      -- pointwise labels: the ORIGINAL value at the TRUE parameters
      (∀ (t r : ℝ) (h0 : t ∈ I) (h1 : ((⟨t, h0⟩ : I) : ℝ) ≤ t₁),
        t ∈ Icc (1/16 : ℝ) (1/4) → r ∈ Icc (31/256 : ℝ) (33/256) →
        (r ≤ 1/8 → truncC3Map T w (Sum.inr ⟨(⟨t, h0⟩, radialSource (T.kinkCount 2 w) true r), h1⟩) =
          eLeft ((t : ℂ) + (r : ℂ) * Complex.I)) ∧
        (1/8 ≤ r → truncC3Map T w (Sum.inr ⟨(⟨t, h0⟩, radialSource (T.kinkCount 2 w) true r), h1⟩) =
          eRight ((t : ℂ) + (r : ℂ) * Complex.I))) ∧
      -- the literal compact image cover
      originalWindow T w ⊆ eLeft '' pieceRect ∪ eRight '' pieceRect

/-- The frozen literal raw consumer. -/
theorem negativePieceCoverExactRaw (h : negativePieceCoverTarget) : negativePieceCoverTarget := h

end Poincare4D.ActualC3NegativePieceCover
#print axioms Poincare4D.ActualC3NegativePieceCover.negativePieceCoverExactRaw
