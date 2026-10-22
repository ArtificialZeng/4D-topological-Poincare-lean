import HalfCollar

/-!
# CL-ACTUAL-LOCAL-ARC-CROSSING-CHART: frozen target

Task: integration `5cc8b8fad` (`coord/lead/tasks/CL-ACTUAL-LOCAL-ARC-CROSSING-CHART/TASK.md`). Every earlier target
and source is unchanged.

**The crossing chart over the open local arc.** Coordinates `q = (x, ζ)`, with `τ = Re x ∈ (0, 1/2)` and signed
depth `s = Im x`.
- `s ≤ 0`, the parent side: the proved ORIGINAL parent half-collar at inward depth `−s`. This is the original
  `localInclusion` of `collarReal ((τ, ζ), −s)` in the ORIGINAL parent block `v`, pushed through `blockIn`.
  Strictly inside it is the CP3 `localChart`.
- `s ≥ 0`, the child side: the EXACT existing twisted `childCoord`
  `((R − s)·e(τ), e(τ)^m (normalRadius/δ) ζ)`, followed by the ORIGINAL child `outsideChart` and `blockIn`.
- `s = 0`: the point must be literally the ORIGINAL corrected mark `correctedMark (circleCoordinate.symm τ,
  (normalRadius/δ)·ζ)`, equal to the parent's `explicitAttachMap` of the same parameter. This is to be proved
  from the half-collar formula and the original quotient relation.

**Explicit half-side inverses (definitions frozen here; all properties are to be proved).**
- `crossParentInv`: the explicit half-collar inverse `collarInv`, reading back `(τ + i·(−d), ζ)`.
- `childInvL`: the local-arc branch of the child inverse, with `τ = arg/(2π)`. The outside-arc `childInv` uses the
  branch `1 + arg/(2π)` and does NOT invert `childCoord` for `τ < 1/2`.

**Frozen target (`localArcCrossingTarget`).** It quantifies only `T, w, τ₀, ζ₀` and their numerical memberships,
and asks for `ε, V, c₁, c₂` and `Ψ` on `crossSrc V ε` such that:
- `Ψ` is an open embedding into the ORIGINAL quotient, with range in `T₃ − C₁₋₂`;
- its parent side is the half-collar (and the CP3 `localChart` strictly inside);
- its child side is the twisted `childCoord`;
- at depth zero it is the exact corrected mark and the parent's attaching map;
- the centre lies in the domain and maps to the corrected mark of `(τ₀, ζ₀)`;
- on each OPEN half, the coordinate map is `C^∞` with open image and an explicit `C^∞` left inverse.

`collarReal` is NOT claimed smooth across zero depth. The junctions `τ = 1/2` and `τ = 0 ≡ 1` and `seamAtlasTarget`
are not part of this target.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian (threeStagePrefix lowSpine ThreeStageLowSpineComplement)

/-- The crossing-chart source: `(Re x, ζ) ∈ V` and `|Im x| < ε`. -/
def crossSrc (V : Set (ℝ × ℂ)) (ε : ℝ) : Set (ℂ × ℂ) := {q | (q.1.re, q.2) ∈ V ∧ |q.1.im| < ε}

/-- Parent-side realization coordinates: the half-collar at inward depth `−Im x`. -/
def crossParent (negative : Bool) (q : ℂ × ℂ) : Ambient := collarReal negative ((q.1.re, q.2), -q.1.im)

/-- The explicit parent-side inverse, through the half-collar inverse. -/
def crossParentInv (negative : Bool) (c₁ c₂ : ℝ) (x : Ambient) : ℂ × ℂ :=
  (⟨(collarInv negative c₁ c₂ x).1.1, -(collarInv negative c₁ c₂ x).2⟩, (collarInv negative c₁ c₂ x).1.2)

/-- The local-arc branch of the child inverse: `τ = arg/(2π)`. -/
def childInvL (nC : ℕ) (m : ℤ) (δ : ℝ) (y : ℂ × ℂ) : ℂ × ℂ :=
  (⟨Complex.arg y.1 / (2 * Real.pi), FiniteKinkPorts.outerRadius nC - ‖y.1‖⟩,
    (δ / normalRadius) • (eArg (Complex.arg y.1 / (2 * Real.pi)) ^ (-m) * y.2))

/-- **Target (frozen).** The original crossing chart over an open piece of the local arc. -/
def localArcCrossingTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2) (τ₀ : ℝ) (ζ₀ : ℂ), τ₀ ∈ Ioo (0 : ℝ) (1 / 2) → ‖ζ₀‖ < seamDelta T w →
    ∃ ε : ℝ, 0 < ε ∧ ∃ V : Set (ℝ × ℂ), IsOpen V ∧ (τ₀, ζ₀) ∈ V ∧
      V ⊆ Ioo (0 : ℝ) (1 / 2) ×ˢ ball (0 : ℂ) (seamDelta T w) ∧
      ∃ c₁ c₂ : ℝ, ∃ Ψ : crossSrc V ε → BlockUnion T,
        IsOpenEmbedding Ψ ∧
        (∀ q, Ψ q ∈ threeStagePrefix T \ lowSpine T) ∧
        (∀ q : crossSrc V ε, (q : ℂ × ℂ).1.im ≤ 0 →
          ∃ h : crossParent (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) q ∈
              KinkyPlumbing.closedCrossSet normalRadius portRadius,
            Ψ q = blockIn T 1 (T.children 1 w).1
              (FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1) (T.children 1 w).2
                ((KinkyPlumbing.closedPlumbingHomeomorph (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
                  (by norm_num : normalRadius ≤ portRadius)).symm ⟨_, h⟩))) ∧
        (∀ q : crossSrc V ε, (q : ℂ × ℂ).1.im < 0 →
          ∃ h : crossParent (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) q ∈
              GlobalPlumbingInteriorCharts.localSource,
            Ψ q = blockIn T 1 (T.children 1 w).1
              (FiniteNormalGerms.localChart (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 ⟨_, h⟩)) ∧
        (∀ q : crossSrc V ε, 0 < (q : ℂ × ℂ).1.im →
          ∃ h : childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q ∈
              FiniteNormalGerms.outsideSource (T.kinkCount 2 w),
            Ψ q = blockIn T 2 w (FiniteNormalGerms.outsideChart (T.sign 2 w) ⟨_, h⟩)) ∧
        (∀ q : crossSrc V ε, (q : ℂ × ℂ).1.im = 0 →
          ∃ a : FiniteKinkPorts.OuterTorus (T.kinkCount 2 w),
            a.1 = (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
              (((q : ℂ × ℂ).1.re : ℝ) : loopCircle) ∧
            (a.2 : ℂ) = (normalRadius / seamDelta T w) • (q : ℂ × ℂ).2 ∧
            Ψ q = blockIn T 2 w (FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) a) ∧
            Ψ q = blockIn T 1 (T.children 1 w).1 (CoreFramedTubeBridge.explicitAttachMap
              (T.sign 1 (T.children 1 w).1) (fun _ => T.kinkCount 2 w) (T.children 1 w).2 a)) ∧
        (∃ hc : ((τ₀ : ℂ), ζ₀) ∈ crossSrc V ε, ∃ a : FiniteKinkPorts.OuterTorus (T.kinkCount 2 w),
          a.1 = (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm ((τ₀ : ℝ) : loopCircle) ∧
          (a.2 : ℂ) = (normalRadius / seamDelta T w) • ζ₀ ∧
          Ψ ⟨_, hc⟩ = blockIn T 2 w (FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) a)) ∧
        ContDiffOn ℝ ∞ (crossParent (T.sign 1 (T.children 1 w).1 (T.children 1 w).2))
          (crossSrc V ε ∩ {q | q.1.im < 0}) ∧
        IsOpen (crossParent (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) '' (crossSrc V ε ∩ {q | q.1.im < 0})) ∧
        ContDiffOn ℝ ∞ (crossParentInv (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) c₁ c₂)
          (crossParent (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) '' (crossSrc V ε ∩ {q | q.1.im < 0})) ∧
        (∀ q ∈ crossSrc V ε ∩ {q | q.1.im < 0},
          crossParentInv (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) c₁ c₂
            (crossParent (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) q) = q) ∧
        ContDiffOn ℝ ∞ (childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w))
          (crossSrc V ε ∩ {q | 0 < q.1.im}) ∧
        IsOpen (childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) ''
          (crossSrc V ε ∩ {q | 0 < q.1.im})) ∧
        ContDiffOn ℝ ∞ (childInvL (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w))
          (childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) ''
            (crossSrc V ε ∩ {q | 0 < q.1.im})) ∧
        ∀ q ∈ crossSrc V ε ∩ {q | 0 < q.1.im},
          childInvL (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w)
            (childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q) = q

end Poincare4D.ThreeStageSmoothAtlas

#print Poincare4D.ThreeStageSmoothAtlas.crossSrc
#print Poincare4D.ThreeStageSmoothAtlas.childInvL
#print Poincare4D.ThreeStageSmoothAtlas.localArcCrossingTarget
