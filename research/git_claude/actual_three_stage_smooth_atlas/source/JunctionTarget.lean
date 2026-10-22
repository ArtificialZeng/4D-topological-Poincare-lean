import LocalArcCrossingAtlas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# CL-ACTUAL-SEAM-JUNCTION-ATLAS, checkpoint 1: frozen junction-chart target

Task: integration `ad24908a4` (`coord/lead/tasks/CL-ACTUAL-SEAM-JUNCTION-ATLAS/TASK.md`). Every earlier target
and source is unchanged. The terminal remains the unchanged frozen `seamAtlasTarget` (`SeamTarget.lean:166`).

**The two concatenation junctions.** The original periodic family is the local family at time `2τ` on
`τ ∈ [0, 1/2]` and the reversed outside family at time `2 − 2τ` on `τ ∈ [1/2, 1]`. They meet at the port faces:
- `j = false`: `τ = 0 ≡ 1`, the LEFT port `(k, false)`. Real lift `x = τ` on the local side and `x = τ − 1` on the
  outside side, so the outside time is `t = −2x`.
- `j = true`: `τ = 1/2`, the RIGHT port `(k, true)`, read through `portMap` (`signedSwap`/`planeTwist`). The
  outside time is `t = 2 − 2x`.

**The speed jump is real.** In the common port polar coordinates `(r, α)` of `b − c` and `(ρ, θ)` of `w`, the
first jets at the junction slice in the chart parameters `(Re x, Im x, Re ζ, Im ζ)` are:
- LOCAL (`collarReal`): base radius `r = pR ∓ 2(R − L)·(x − τ_j) + Im x`, with `2(R − L) = 1/2` for the positive
  sign and `2π + 1/2` for the negative sign; normal radius `ρ = nR + Im x`.
- OUTSIDE (`parentCoord`): base radius `r = pR ∓ (3/2)(x − τ_j)`, normal radius `ρ = nR + Im x`.
The angles `α` and `θ' = θ + ε·α − phase` agree to first order on both sides. So the concatenated original
attaching map is NOT `C¹` in the parent port coordinates, and the original local collar also moves the base
radius with the depth. Both differences sit in the single radial row.

**The junction chart (definitions frozen here; every property is to be proved).** One common formula per
junction. The child half is the unchanged `childCoord`. The parent half, for `Im x < 0`, is a cone smoothing in
the port polar coordinates, with weight `w = 1 − smoothTransition(2·s_j·(Re x − τ_j)/(−Im x))`:
- `w = 1` exactly for `s_j (Re x − τ_j) ≤ 0`, where the parent half is the EXACT full outside collar `parentCoord`
  (`jOut`);
- `w = 0` exactly for `s_j (Re x − τ_j) ≥ (−Im x)/2`, where it is the EXACT full local collar `collarReal`
  (`jLocal`).
Here `s_j = +1` at the left port and `−1` at the right port. So at every non-junction seam point the junction chart
coincides with an old crossing chart near that point. The negative right port carries a `2π` angle lift so both
sides use the same real angle at the slice.

**Frozen target (`seamJunctionTarget`).** For the original `T`, depth-one `v`, every child `w` of `v` and both
junctions `j`, there are `η > 0` and `Ψ` on `jSrc δ η j = {|Re x − τ_j| < η, |Im x| < η, ‖ζ‖ < δ}` with
`δ = seamDelta T w`, such that:
- `Ψ` is an open embedding into the ORIGINAL quotient `BlockUnion T`, with range in `threeStagePrefix \ lowSpine`;
- on `Im x < 0` it is the ORIGINAL CP3 port `diskChart (k, j)` of the parent at `jParent`;
- on `Im x > 0` it is the ORIGINAL child `outsideChart` at `childCoord`;
- on `Im x = 0` it is the ORIGINAL `correctedMark` at `circleCoordinate.symm x` and normal `(nR/δ)·ζ`;
- it covers every corrected seam point at the junction with full open normal disk;
- both half-coordinate maps are `C^∞` with `C^∞` inverses on their open images;
- it is smoothly compatible, on the ACTUAL overlaps and in both directions, with EVERY chart of the existing
  integrated family `lasFamily` (`LocalArcCrossingAtlas.lean`).
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian (threeStagePrefix lowSpine ThreeStageLowSpineComplement)
open BoundaryPeriodicLocal (gap epsilon phaseConstant leftParameter rightParameter)

/-! ### Junction data -/

/-- The junction value of `τ`: `0` at the left port, `1/2` at the right port. -/
def jTau (j : Bool) : ℝ := if j then 1 / 2 else 0

/-- `+1` when the local arc lies at larger `x` (left port), `−1` at the right port. -/
def jSide (j : Bool) : ℝ := if j then -1 else 1

/-- The original outside time on the real lift: `t = 2 − 2x` (right port), `t = −2x` (left port, `x = τ − 1`). -/
def jOutT (j : Bool) (q : ℂ × ℂ) : ℝ := if j then 2 - 2 * q.1.re else -2 * q.1.re

/-- The port centre minus the block centre: `+1` at the left port, `−1` at the right port. -/
def jShift (j : Bool) : ℂ := if j then -1 else 1

/-- The junction source: an internal box around the junction slice with the full open normal disk. -/
def jSrc (δ η : ℝ) (j : Bool) : Set (ℂ × ℂ) :=
  {q | |q.1.re - jTau j| < η ∧ |q.1.im| < η ∧ ‖q.2‖ < δ}

/-- The cone weight of the outside collar: `1` for `s_j (Re x − τ_j) ≤ 0`, `0` for
`s_j (Re x − τ_j) ≥ (−Im x)/2` (used only at `Im x < 0`). -/
def jWeight (j : Bool) (q : ℂ × ℂ) : ℝ :=
  1 - Real.smoothTransition (2 * jSide j * (q.1.re - jTau j) / -q.1.im)

/-- The EXACT original local collar `collarReal` at depth `−Im x`, in the port polar coordinates
`(⟨r, ρ⟩, ⟨α, θ'⟩)`, `θ' = θ + ε·α − phase`. At the right port the radii are swapped by `portMap`, the base angle
is `ε·a₂` and, for the negative sign, lifted by `2π`. -/
def jLocal (negative j : Bool) (q : ℂ × ℂ) : ℂ × ℂ :=
  let d := -q.1.im
  let b := collarBase negative d
    (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2 * q.1.re), q.2.re)
  if j then
    (⟨collarRadius2 d b.1, collarRadius1 d b.1⟩,
      ⟨-b.2 + epsilon negative * phaseConstant negative +
          epsilon negative * (1 - smoothWeight d b.1) * q.2.im + (if negative then 2 * Real.pi else 0),
        q.2.im⟩)
  else
    (⟨collarRadius1 d b.1, collarRadius2 d b.1⟩,
      ⟨b.2 + epsilon negative * smoothWeight d b.1 * q.2.im, q.2.im⟩)

/-- The EXACT original outside collar `parentCoord` in the same port polar coordinates. -/
def jOut (negative j : Bool) (q : ℂ × ℂ) : ℂ × ℂ :=
  (⟨‖BoundaryPeriodicOutside.gamma (jOutT j q) q.2.re - jShift j‖, normalRadius + q.1.im⟩,
    ⟨argAt (Real.pi / 2) (BoundaryPeriodicOutside.gamma (jOutT j q) q.2.re - jShift j),
      BoundaryPeriodicFamily.normalAngle negative (jOutT j q) q.2.re q.2.im +
        epsilon negative * argAt (Real.pi / 2) (BoundaryPeriodicOutside.gamma (jOutT j q) q.2.re - jShift j) -
        phaseConstant negative⟩)

/-- The cone-smoothed parent polar point. -/
def jPolar (negative j : Bool) (q : ℂ × ℂ) : ℂ × ℂ :=
  jLocal negative j q + jWeight j q • (jOut negative j q - jLocal negative j q)

/-- Port polar coordinates back to port disk coordinates `(b, w)`, `θ = θ' − ε·α + phase`. -/
def jDisk (negative : Bool) (c : ℂ) (p : ℂ × ℂ) : Ambient :=
  (c + p.1.re • expI p.2.re, p.1.im • expI (p.2.im - epsilon negative * p.2.re + phaseConstant negative))

/-- The parent half of the junction chart in the ORIGINAL port disk coordinates of `(k, j)`. -/
def jParent (T : LevelTree) (w : Vertex T 2) (j : Bool) (q : ℂ × ℂ) : Ambient :=
  jDisk (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) (center ((T.children 1 w).2, j))
    (jPolar (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) j q)

/-- Smooth transitions from `f` to `g` on their ACTUAL overlap (the `LocalFamily` transition condition). -/
def compatOn {S₁ S₂ : Set Ambient} {X : Type*} (f : S₁ → X) (g : S₂ → X) : Prop :=
  ∃ τ : Ambient → Ambient, ContDiffOn ℝ ∞ τ {p | ∃ hp : p ∈ S₁, f ⟨p, hp⟩ ∈ range g} ∧
    ∀ (p : S₁) (q : S₂), f p = g q → (q : Ambient) = τ p

/-! ### The frozen target -/

/-- **Target (frozen).** The two original concatenation junctions: an actual open embedding across the original
quotient with the exact unchanged seam value, explicit half-coordinate maps with smooth inverses, and smooth
transitions on the actual overlaps with every chart of the existing integrated family. -/
def seamJunctionTarget : Prop :=
  ∀ (T : LevelTree) (v : Vertex T 1) (w : ChildOf T v) (j : Bool),
    ∃ η : ℝ, 0 < η ∧ ∃ Ψ : jSrc (seamDelta T w.1) η j → BlockUnion T,
      IsOpenEmbedding Ψ ∧
      (∀ q, Ψ q ∈ threeStagePrefix T \ lowSpine T) ∧
      (∀ q : jSrc (seamDelta T w.1) η j, (q : ℂ × ℂ).1.im < 0 →
        ∃ h : jParent T w.1 j q ∈ diskSource (((T.children 1 w.1).2, j) : Label (T.kinkCount 1 (T.children 1 w.1).1)),
          Ψ q = blockIn T 1 (T.children 1 w.1).1
            (diskChart (T.sign 1 (T.children 1 w.1).1) ((T.children 1 w.1).2, j) ⟨_, h⟩)) ∧
      (∀ q : jSrc (seamDelta T w.1) η j, 0 < (q : ℂ × ℂ).1.im →
        ∃ h : childCoord (T.kinkCount 2 w.1) (FiniteCorrectedOuterMark.correction (T.sign 2 w.1))
            (seamDelta T w.1) q ∈ FiniteNormalGerms.outsideSource (T.kinkCount 2 w.1),
          Ψ q = blockIn T 2 w.1 (FiniteNormalGerms.outsideChart (T.sign 2 w.1) ⟨_, h⟩)) ∧
      (∀ q : jSrc (seamDelta T w.1) η j, (q : ℂ × ℂ).1.im = 0 →
        ∃ a : FiniteKinkPorts.OuterTorus (T.kinkCount 2 w.1),
          a.1 = (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w.1)).symm
            (((q : ℂ × ℂ).1.re : ℝ) : loopCircle) ∧
          (a.2 : ℂ) = (normalRadius / seamDelta T w.1) • (q : ℂ × ℂ).2 ∧
          Ψ q = blockIn T 2 w.1 (FiniteCorrectedOuterMark.correctedMark (T.sign 2 w.1) a)) ∧
      (∀ a : FiniteKinkPorts.OuterTorus (T.kinkCount 2 w.1), ‖(a.2 : ℂ)‖ < normalRadius →
        a.1 = (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w.1)).symm ((jTau j : ℝ) : loopCircle) →
        blockIn T 2 w.1 (FiniteCorrectedOuterMark.correctedMark (T.sign 2 w.1) a) ∈ range Ψ) ∧
      ContDiffOn ℝ ∞ (jParent T w.1 j) (jSrc (seamDelta T w.1) η j ∩ {q | q.1.im < 0}) ∧
      (∃ Q : Ambient → ℂ × ℂ,
        IsOpen (jParent T w.1 j '' (jSrc (seamDelta T w.1) η j ∩ {q | q.1.im < 0})) ∧
        ContDiffOn ℝ ∞ Q (jParent T w.1 j '' (jSrc (seamDelta T w.1) η j ∩ {q | q.1.im < 0})) ∧
        ∀ q ∈ jSrc (seamDelta T w.1) η j ∩ {q | q.1.im < 0}, Q (jParent T w.1 j q) = q) ∧
      ContDiffOn ℝ ∞ (childCoord (T.kinkCount 2 w.1) (FiniteCorrectedOuterMark.correction (T.sign 2 w.1))
          (seamDelta T w.1)) (jSrc (seamDelta T w.1) η j ∩ {q | 0 < q.1.im}) ∧
      (∃ Q : ℂ × ℂ → ℂ × ℂ,
        IsOpen (childCoord (T.kinkCount 2 w.1) (FiniteCorrectedOuterMark.correction (T.sign 2 w.1))
            (seamDelta T w.1) '' (jSrc (seamDelta T w.1) η j ∩ {q | 0 < q.1.im})) ∧
        ContDiffOn ℝ ∞ Q (childCoord (T.kinkCount 2 w.1) (FiniteCorrectedOuterMark.correction (T.sign 2 w.1))
            (seamDelta T w.1) '' (jSrc (seamDelta T w.1) η j ∩ {q | 0 < q.1.im})) ∧
        ∀ q ∈ jSrc (seamDelta T w.1) η j ∩ {q | 0 < q.1.im},
          Q (childCoord (T.kinkCount 2 w.1) (FiniteCorrectedOuterMark.correction (T.sign 2 w.1))
            (seamDelta T w.1) q) = q) ∧
      ∀ i : LIndex T v,
        compatOn (fun p : lasSrc T v i => lasVal T v (lasMap T v i p)) Ψ ∧
        compatOn Ψ (fun p : lasSrc T v i => lasVal T v (lasMap T v i p))

end Poincare4D.ThreeStageSmoothAtlas

#print Poincare4D.ThreeStageSmoothAtlas.jLocal
#print Poincare4D.ThreeStageSmoothAtlas.jOut
#print Poincare4D.ThreeStageSmoothAtlas.jPolar
#print Poincare4D.ThreeStageSmoothAtlas.seamJunctionTarget
