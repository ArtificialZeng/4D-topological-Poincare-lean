import ThirdCoreRadialMain

/-! # CL-RESUME-FULL-LOCAL-ARC-FORMULA: frozen target

Freedman 1982, printed pp. 385 and 388: the original C3 tube and its SDR. This is the exact SDR polar formula of the
ORIGINAL `thirdCoreTrack` on the ENTIRE original local attaching arc:
- BOTH plumbing signs;
- EVERY `τ ∈ Icc 0 (1/2)` (closed, endpoints included), at the ORIGINAL circle point `(circleCoordinate m).symm τ`;
- EVERY `t : I` (`t = 0` and `t = 1` included).
The old `radialSource` window `0 < r < 1/4` covers only part of the negative arc, so it is NOT used.

With `s` the parent port sign, `L = lineMap (leftParameter s) (rightParameter s) (2τ)` (`arcLongitudinal`),
`(σ, θ₁, θ₂) = localCoordinates s (L, 0, 0)` (`arcCoordinates`) and `ρ = (1 - t)/8`:
`closedRealization s p = ((ρ + (1+t) max σ 0) • e^{iθ₁}, (ρ + (1+t) max (-σ) 0) • e^{iθ₂})`.

`arcLongitudinal`/`arcCoordinates` only NAME the contract's literal expressions. There is no readout, realization or
polar-form premise.

`localArcPiecesTarget` lists the ACTUAL pieces:
- positive sign, one piece: `(σ, θ₁, θ₂) = (-L, π/2, π/2)` on `[-1/8, 1/8]`;
- negative sign, three pieces on `[π/2 - 1/8, 3π/2 + 1/8]`: left `L ≤ π/2` `(π/2 - L, π/2, π/2)`; middle
  `π/2 ≤ L ≤ 3π/2` `(0, L, L)`; right `L ≥ 3π/2` `(3π/2 - L, 3π/2, 3π/2)`;
- and `|σ| ≤ 1/8` on the whole arc, for both signs.

NOT claimed: a smooth immersion, a global cover, Whitney/DET, the original theorem. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualFullLocalArcFormula
open Set Metric Topology unitInterval
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ActualThirdCoreTrack (thirdCoreTrack)

/-- The contract's `L` (a name only). -/
def arcLongitudinal (s : Bool) (τ : ℝ) : ℝ :=
  AffineMap.lineMap (BoundaryPeriodicLocal.leftParameter s) (BoundaryPeriodicLocal.rightParameter s) (2 * τ)

/-- The contract's `(σ, θ₁, θ₂)` (a name only). -/
def arcCoordinates (s : Bool) (τ : ℝ) : BoundaryPeriodicLocal.Coordinates :=
  BoundaryPeriodicLocal.localCoordinates s (arcLongitudinal s τ, 0, 0)

/-- **The frozen main target**: the exact SDR polar formula on the whole closed local arc, both signs. -/
def fullLocalArcTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2) (τ : ℝ), τ ∈ Icc (0 : ℝ) (1/2) → ∀ t : I,
    ∃ p : GlobalSelfPlumbing.LocalPatch (T.sign 1 (T.children 1 w).1 (T.children 1 w).2),
      thirdCoreTrack T w t ((FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm ((τ : ℝ) : loopCircle)) =
        blockIn T 1 (T.children 1 w).1
          (FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 p) ∧
      KinkyPlumbing.closedRealization (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
        (by norm_num : normalRadius ≤ portRadius) p =
        (((1 - (t : ℝ)) / 8 + (1 + (t : ℝ)) *
            max (arcCoordinates (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) τ).1 0) •
          (Circle.exp (arcCoordinates (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) τ).2.1 : ℂ),
         ((1 - (t : ℝ)) / 8 + (1 + (t : ℝ)) *
            max (-(arcCoordinates (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) τ).1) 0) •
          (Circle.exp (arcCoordinates (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) τ).2.2 : ℂ))

/-- **The frozen pieces target**: the actual `(σ, θ₁, θ₂)` on each longitudinal piece, and the arc bound. -/
def localArcPiecesTarget : Prop :=
  -- positive sign: one piece
  BoundaryPeriodicLocal.leftParameter false = -1/8 ∧ BoundaryPeriodicLocal.rightParameter false = 1/8 ∧
  (∀ L : ℝ, BoundaryPeriodicLocal.localCoordinates false (L, 0, 0) = (-L, Real.pi / 2, Real.pi / 2)) ∧
  -- negative sign: three pieces
  BoundaryPeriodicLocal.leftParameter true = Real.pi / 2 - 1/8 ∧
  BoundaryPeriodicLocal.rightParameter true = 3 * Real.pi / 2 + 1/8 ∧
  (∀ L : ℝ, L ≤ Real.pi / 2 →
    BoundaryPeriodicLocal.localCoordinates true (L, 0, 0) = (Real.pi / 2 - L, Real.pi / 2, Real.pi / 2)) ∧
  (∀ L : ℝ, Real.pi / 2 ≤ L → L ≤ 3 * Real.pi / 2 →
    BoundaryPeriodicLocal.localCoordinates true (L, 0, 0) = (0, L, L)) ∧
  (∀ L : ℝ, 3 * Real.pi / 2 ≤ L →
    BoundaryPeriodicLocal.localCoordinates true (L, 0, 0) = (3 * Real.pi / 2 - L, 3 * Real.pi / 2, 3 * Real.pi / 2)) ∧
  -- the arc stays in the closed local box `|σ| ≤ gap = 1/8`
  (∀ (s : Bool) (τ : ℝ), τ ∈ Icc (0 : ℝ) (1/2) → |(arcCoordinates s τ).1| ≤ 1/8)

/-- **The frozen full target.** -/
def fullLocalArcFormulaTarget : Prop := fullLocalArcTarget ∧ localArcPiecesTarget

/-- The frozen literal raw consumer. -/
theorem fullLocalArcFormulaExactRaw (h : fullLocalArcFormulaTarget) : fullLocalArcFormulaTarget := h

end Poincare4D.ActualFullLocalArcFormula
#print axioms Poincare4D.ActualFullLocalArcFormula.fullLocalArcFormulaExactRaw
