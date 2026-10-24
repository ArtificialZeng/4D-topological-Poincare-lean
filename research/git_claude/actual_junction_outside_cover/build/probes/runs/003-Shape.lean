import CompactChartPiece
import TruncatedC3Incidence

/-! # CL-RESUME-JUNCTION-OUTSIDE-COVER: frozen target

This target concerns the OUTSIDE half-neighbourhood of each original concatenation junction `j` (both signs, through
the parent sign), including time zero and the junction endpoint itself. It uses the literal original baseline
`truncC3Map` at `(circleCoordinate m).symm τ`, with `t ≤ δ`, `|τ - jTau j| ≤ δ` and `jSide j * (τ - jTau j) ≤ 0`.

1. **Lift and loop equality.** On the outside half, `outsideLift j τ` lies in the CLOSED outside arc `[1/2, 1]`:
   `τ + 1` at the left junction (`τ ≤ 0`) and `τ` at the right one. At the left, `(τ + 1 : loopCircle) = τ` is an
   actual circle equality; `τ` is NOT assumed `≥ 0`.
2. **Physical exactness.** The literal value is `blockIn T 1 v (outsideInclusion o)`, with the ORIGINAL outside base
   point and the REDUCED normal `(1 - t) •` of `parentCoord (outsideLift j τ, 0)`.
3. **Junction chart readout.** `junctionQ t τ = (τ - i t/8, 0)` lies in the actual junction chart source `fSrc`, and
   `fMap` of the junction chart there IS the literal value.
4. **Cover.** There are finitely many GLOBAL `ContMDiff IPlane JFour ∞` maps `e i` with compact `K i` covering every such
   literal value.

There is no readout, equality or cover premise. NOT claimed: the LOCAL half-neighbourhood (Codex-2), a full C3 cover,
Whitney/DET, the theorem. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualJunctionOutsideCover
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ThreeStageSmoothAtlas (jTau jSide parentCoord lChartedSpace)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily FIndex fSrc fMap fVal)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)

/-- The junction chart `j` of `w`, as a member of the parent's `ieFamily`. -/
def junctionIndex (T : LevelTree) (w : Vertex T 2) (j : Bool) : FIndex T (T.children 1 w).1 :=
  Sum.inl (Sum.inr (⟨w, rfl⟩, j))

/-- The junction-chart parameter of `(t, τ)`: `(τ - i t/8, 0)`. -/
def junctionQ (t τ : ℝ) : ℂ × ℂ := (⟨τ, -t / 8⟩, 0)

/-- The outside-arc parameter: `τ + 1` at the left junction, `τ` at the right junction. -/
def outsideLift (j : Bool) (τ : ℝ) : ℝ := if j then τ else τ + 1

/-- **The frozen target.** -/
def junctionOutsideCoverTarget : Prop :=
  -- the contract's displayed form of `Q`
  (∀ t τ : ℝ, junctionQ t τ = ((τ : ℂ) - Complex.I * (t : ℂ) / 8, 0)) ∧
  -- the left junction's actual circle equality
  (∀ τ : ℝ, ((outsideLift false τ : ℝ) : loopCircle) = (τ : loopCircle)) ∧
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2) (j : Bool),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    ∃ δ : ℝ, 0 < δ ∧ δ < t₁ ∧ δ < 1/8 ∧
      -- 1. the outside half lands in the CLOSED outside arc
      (∀ τ : ℝ, |τ - jTau j| ≤ δ → jSide j * (τ - jTau j) ≤ 0 → outsideLift j τ ∈ Icc (1/2 : ℝ) 1) ∧
      -- 2. physical exactness: the ORIGINAL outside point with the reduced normal
      (∀ (t : I), (t : ℝ) ≤ δ → ∀ τ : ℝ, |τ - jTau j| ≤ δ → jSide j * (τ - jTau j) ≤ 0 →
        ∀ ht : (t : ℝ) ≤ t₁,
        ∃ o : FiniteKinkPorts.Outside (T.kinkCount 1 (T.children 1 w).1),
          fVal T (T.children 1 w).1 (truncC3Map T w (Sum.inr ⟨(t,
            (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)), ht⟩)) =
            blockIn T 1 (T.children 1 w).1 (FiniteKinkPlumbing.outsideInclusion (T.sign 1 (T.children 1 w).1) o) ∧
          ((o.1 : ℂ), (o.2 : ℂ)) =
            ((parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 (((outsideLift j τ : ℝ) : ℂ), 0)).1,
             (1 - (t : ℝ)) •
              (parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 (((outsideLift j τ : ℝ) : ℂ), 0)).2)) ∧
      -- 3. the actual junction chart reads the literal value (t = 0 and the endpoint included)
      (∀ (t : I), (t : ℝ) ≤ δ → ∀ τ : ℝ, |τ - jTau j| ≤ δ → jSide j * (τ - jTau j) ≤ 0 →
        ∀ ht : (t : ℝ) ≤ t₁,
        ∃ hm : junctionQ t τ ∈ fSrc T (T.children 1 w).1 (junctionIndex T w j),
          fMap T (T.children 1 w).1 (junctionIndex T w j) ⟨junctionQ t τ, hm⟩ =
            truncC3Map T w (Sum.inr ⟨(t,
              (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)), ht⟩)) ∧
      -- 4. the finite compact global smooth cover
      ∃ (n : ℕ) (e : Fin n → ℂ → ieSet T (T.children 1 w).1) (K : Fin n → Set ℂ),
        (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (K i)) ∧
        ∀ (t : I), (t : ℝ) ≤ δ → ∀ τ : ℝ, |τ - jTau j| ≤ δ → jSide j * (τ - jTau j) ≤ 0 →
          ∀ ht : (t : ℝ) ≤ t₁,
          truncC3Map T w (Sum.inr ⟨(t,
            (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)), ht⟩) ∈
            ⋃ i, e i '' K i

/-- The frozen literal raw consumer. -/
theorem junctionOutsideCoverExactRaw (h : junctionOutsideCoverTarget) : junctionOutsideCoverTarget := h

open ThreeStageSmoothAtlas in
example (T : LevelTree) (w : Vertex T 2) (j : Bool) (q : ℂ × ℂ) (h : q ∈ jSW T w j) :
    q ∈ fSrc T (T.children 1 w).1 (junctionIndex T w j) := h
open ThreeStageSmoothAtlas in
example (T : LevelTree) (w : Vertex T 2) (j : Bool) (q : ℂ × ℂ) (h : q ∈ fSrc T (T.children 1 w).1 (junctionIndex T w j)) :
    fVal T (T.children 1 w).1 (fMap T (T.children 1 w).1 (junctionIndex T w j) ⟨q, h⟩) = jChart T w j ⟨q, h⟩ := rfl
end Poincare4D.ActualJunctionOutsideCover
#print axioms Poincare4D.ActualJunctionOutsideCover.junctionOutsideCoverExactRaw
