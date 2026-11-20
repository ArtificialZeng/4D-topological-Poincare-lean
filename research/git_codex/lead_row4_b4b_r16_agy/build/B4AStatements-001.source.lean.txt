import R4DStatements

/-!
# LEAD-R16-AGY-B4B, module 1 (FROZEN): repaired statements of Row 4 leaf B4b

STATEMENTS ONLY. No theorem of this file proves any target.

The frozen leaf `geometricDualNegligibleTarget` in `R4DStatements.lean` omits the boundary-avoidance
condition on `MovedCores.core` (compare `RelativeCoreMove.off_boundary` in `R34Row4.lean`, l. 100).
Because `coreAmbient E` uses charts on `Handle Q` rather than `interior (Stage Q 2)`, a moved core
can touch `physicalBoundary Q 2` along an annulus enclosing an interior dome, creating a
nontrivial complement meridian that vanishes in `Complement Q` (see `B4AObstruction`).

This file freezes the smallest repair:
* `MovedCoresOffBoundary M`: every moved core avoids `physicalBoundary Q 2`;
* `geometricDualNegligibleTargetR2`: `geometricDualNegligibleTarget` restricted to off-boundary moved cores;
* `lemma31MovesTargetR2`: `lemma31MovesTarget` producing an off-boundary moved core, so the exact
  frozen consumer `lemma31Target` follows by `lemma31_of_partsR2` without changing `lemma31Target`
  or `theorem41Strong_of`;
* `BoundaryDomeData M`: the explicit half-space dome chart interface used to certify the obstruction.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.Row4Design.B4A
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2 Poincare4D.Row4Design

/-- Every moved core avoids `physicalBoundary Q 2` (the omitted analogue of
`RelativeCoreMove.off_boundary` in `R34Row4.lean`). -/
def MovedCoresOffBoundary {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) : Prop :=
  ∀ (a : PortIndex Q 1) (z : Plane), (M.core a z).val ∉ physicalBoundary Q 2

/-- **B4b (repaired).** Off-boundary geometric duals make the union of the moved cores `π₁`-negligible. -/
def geometricDualNegligibleTargetR2 : Prop :=
  ∀ Q : LevelTree, LowNonterminal Q 2 → ∀ (E : Row3Geometry Q) (M : MovedCores E),
    MovedCoresOffBoundary M → M.Negligible

/-- **B4a (repaired).** Casson moves produce moved cores avoiding `physicalBoundary Q 2`. -/
def lemma31MovesTargetR2 : Prop :=
  ∀ Q : LevelTree, LowNonterminal Q 2 →
    ∀ (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q),
      (∀ a, Nonempty (NormalCrossings (E.core_immersion a))) →
      Row3AlgebraicDualOutput R E → ∃ M : MovedCores E, MovedCoresOffBoundary M

/-- Closed half-space box `{(u, z, w) ∈ ℂ × ℝ × ℝ | ‖u‖ ≤ 2 ∧ |z| ≤ 1 ∧ 0 ≤ w ≤ 1}`. -/
def halfBox : Set ((ℂ × ℝ) × ℝ) :=
  {p | ‖p.1.1‖ ≤ 2 ∧ |p.1.2| ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}

/-- Smooth bump height `exp (-1 / (1 - ‖u‖^2))` for `‖u‖ < 1`, zero for `‖u‖ ≥ 1`. -/
def domeHeight (u : ℂ) : ℝ :=
  if ‖u‖ < 1 then Real.exp (-1 / (1 - ‖u‖ ^ 2)) else 0

/-- A boundary-dome configuration in `Complement Q`: an embedded half-box chart whose open interior
in `Complement Q` is `‖u‖ < 2, |z| < 1, 0 ≤ w < 1`, inside which `M.spine` intersects the dome
annulus `‖u‖ ≤ 3/2` precisely along the smooth graph `z = 0, w = domeHeight u`. -/
structure BoundaryDomeData {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) where
  chart : C(↥halfBox, Complement Q)
  embedding : IsEmbedding chart
  open_inner : IsOpen (chart '' {p : ↥halfBox | ‖p.val.1.1‖ < 2 ∧ |p.val.1.2| < 1 ∧ p.val.2 < 1})
  spine_eq : ∀ p : ↥halfBox, ‖p.val.1.1‖ ≤ 3 / 2 →
    ((chart p).val ∈ M.spine ↔ p.val.1.2 = 0 ∧ p.val.2 = domeHeight p.val.1.1)

end Poincare4D.Row4Design.B4A
