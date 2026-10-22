import SmoothAtlasTarget
import Poincare4D.BoundaryPeriodicFamily
import Poincare4D.FiniteGeneratorCorridor
import Poincare4D.ExplicitFiniteGeneratorTubes
import Poincare4D.FiniteCorrectedOuterMark
import Poincare4D.Freedman.Casson.FiniteCancellation.ExplicitCorrectedAttachment

/-!
# CL-ACTUAL-THREE-STAGE-SMOOTH-ATLAS, continuation: frozen corrected-seam targets

Continuation contract: integration `27e6fcebd` (`CONTINUATION-CP4-SEAMS.md`). The main
`actualSmoothAtlasTarget` (frozen at `a61d7ab46`) is unchanged.

**The original corrected seam.** It is the edge `Edge.seam d w` of `InfiniteCorrectedBlockRelation`. For every
point `a` of the outer solid torus of the child `w`, the parent point
`explicitAttachMap (sign parent) (fun _ => kinkCount w) k a` is identified with the child point
`correctedMark (sign w) a`.
- **Child side.** `correctedMark (z, n) = outerMark (z, phase(θ(z))^m · n)`, with
  `m = correction (sign w)`. This is the child's outside point `(z, e(θ)^m n)`.
- **Parent side.** The attaching map is `tube ∘ torusCoordinates`, so `θ(z)` is the angle of `z` and the
  transverse coordinate is `ζ = (δ/normalRadius)·n`, with `δ = ExplicitFiniteGeneratorTubes.radius`. The tube
  is the single-kink `periodicFamily`, transported by the common-space maps. That family is
  `closedPath = (local arc).trans (outside arc reversed)`.
- **The outside arc.** On `θ = τ ∈ [1/2, 1]` the tube is `outsideFamily (2 − 2τ)`. Translated by
  `blockCenter k`, it is the explicit smooth outside point
  `(blockCenter k + gamma(2 − 2τ, Re ζ), normalRadius · exp(i·normalAngle(2 − 2τ, Re ζ, Im ζ)))`.
- **The local arc `τ ∈ [0, 1/2]`.** It runs through the patch's lateral boundary. It uses the PL clamp
  `BoundaryPeriodicLocal.weight` and `lateralHomeomorph` through the cross's concave corner, and it meets the
  outside arc at the two port junctions. It is NOT claimed smooth here.

**Frozen targets.**
- `outsideArcFormulaTarget`: the exact original formula of `explicitAttachMap` over the outside arc.
- `gammaJacobianTarget`: the base curve `(t, u) ↦ gamma t u` has invertible derivative on
  `[0, 1] × (−1/16, 1/16)`, and every actual attaching radius is `< 1/16`.
- `outsideArcSeamChartTarget`: for each depth-2 vertex `w`, a genuine crossing seam chart over the open
  outside arc.
  - It is an open embedding into the ORIGINAL quotient and lies in `T₃ − C₁₋₂`.
  - Its parent half is the ORIGINAL block-`v` outside chart at `parentCoord`.
  - Its child half is the ORIGINAL block-`w` outside chart at `childCoord`.
  - On the seam it is the ORIGINAL corrected mark, and it covers every interior seam point over the arc.
  - Both transitions are smooth, and so are their inverses.
- `seamAtlasTarget` (OPEN): the CP4 structure extended across all depth-1↔2 corrected seams of `v`. It covers
  every non-boundary point of every depth-2 child and every interior seam point, still with the SAME marked
  chart.

No smoothness of the PL local arc is assumed or claimed.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian (threeStagePrefix lowSpine ThreeStageLowSpineComplement)
open TorusNeighborhood (innerOpenPoint collarWidth)

/-- `e(τ) = exp(2πiτ)`. -/
def eArg (τ : ℝ) : ℂ := (Circle.exp (2 * Real.pi * τ) : ℂ)

/-- Parent-side coordinates of a seam-chart point `q = (x, ζ)`: `Re x` is the arc parameter `τ`, `Im x ≤ 0`
is the inward normal depth, and `ζ` is the transverse tube coordinate. -/
def parentCoord {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (q : ℂ × ℂ) : ℂ × ℂ :=
  (FiniteKinkGeneratorTubes.blockCenter k + BoundaryPeriodicOutside.gamma (2 - 2 * q.1.re) q.2.re,
    (normalRadius + q.1.im) •
      (Circle.exp (BoundaryPeriodicFamily.normalAngle (sign k) (2 - 2 * q.1.re) q.2.re q.2.im) : ℂ))

/-- Child-side coordinates of a seam-chart point: `Im x ≥ 0` is the depth into the child, and the normal
carries the corrected twist `e(τ)^m`. -/
def childCoord (nC : ℕ) (m : ℤ) (δ : ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  ((outerRadius nC - q.1.im) • eArg q.1.re, eArg q.1.re ^ m * ((normalRadius / δ) • q.2))

/-- The actual attaching radius of the depth-2 vertex `w` in its parent. -/
def seamDelta (T : LevelTree) (w : Vertex T 2) : ℝ :=
  ExplicitFiniteGeneratorTubes.radius (T.sign 1 (T.children 1 w).1) (T.children 1 w).2

/-- The seam-chart source over the open outside arc. -/
def seamSrc (δ ε : ℝ) : Set (ℂ × ℂ) :=
  {q | 1 / 2 < q.1.re ∧ q.1.re < 1 ∧ |q.1.im| < ε ∧ ‖q.2‖ < δ}

/-- **Leaf (frozen).** The exact original formula of the corrected attaching map over the outside arc. -/
def outsideArcFormulaTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (count : Fin n → ℕ) (k : Fin n) (τ : ℝ), τ ∈ Icc (1 / 2 : ℝ) 1 →
    ∀ nn : closedBall (0 : ℂ) normalRadius,
      ∃ o : FiniteKinkPorts.Outside n,
        CoreFramedTubeBridge.explicitAttachMap sign count k
            ((FiniteOuterCoordinates.circleCoordinate (count k)).symm (τ : loopCircle), nn) =
          FiniteKinkPlumbing.outsideInclusion sign o ∧
        ((o.1 : ℂ), (o.2 : ℂ)) = parentCoord sign k
          ((τ : ℂ), (ExplicitFiniteGeneratorTubes.radius sign k / normalRadius) • (nn : ℂ))

/-- **Leaf (frozen).** The outside base curve is a local diffeomorphism on the strip `|u| < 1/16`, which
contains every actual attaching radius. -/
def gammaJacobianTarget : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℝ, |u| < 1 / 16 →
    (fderiv ℝ (fun p : ℝ × ℝ => BoundaryPeriodicOutside.gamma p.1 p.2) (t, u)).IsInvertible) ∧
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n), ExplicitFiniteGeneratorTubes.radius sign k < 1 / 16

/-- **Leaf (frozen).** The crossing chart of the actual depth-1↔2 corrected seam over the open outside arc. -/
def outsideArcSeamChartTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2),
    ∃ ε : ℝ, 0 < ε ∧
      ∃ Ψ : seamSrc (seamDelta T w) ε →
          BlockUnion T,
        IsOpenEmbedding Ψ ∧
        (∀ q, Ψ q ∈ threeStagePrefix T \ lowSpine T) ∧
        (∀ q : seamSrc (seamDelta T w) ε, (q : ℂ × ℂ).1.im < 0 →
          ∃ h : parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 q ∈
              FiniteNormalGerms.outsideSource (T.kinkCount 1 (T.children 1 w).1),
            Ψ q = blockIn T 1 (T.children 1 w).1
              (FiniteNormalGerms.outsideChart (T.sign 1 (T.children 1 w).1) ⟨_, h⟩)) ∧
        (∀ q : seamSrc (seamDelta T w) ε, 0 < (q : ℂ × ℂ).1.im →
          ∃ h : childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w))
              (seamDelta T w) q ∈
              FiniteNormalGerms.outsideSource (T.kinkCount 2 w),
            Ψ q = blockIn T 2 w (FiniteNormalGerms.outsideChart (T.sign 2 w) ⟨_, h⟩)) ∧
        (∀ q : seamSrc (seamDelta T w) ε, (q : ℂ × ℂ).1.im = 0 →
          ∃ a : FiniteKinkPorts.OuterTorus (T.kinkCount 2 w),
            a.1 = (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (((q : ℂ × ℂ).1.re : ℝ) : loopCircle) ∧
            (a.2 : ℂ) = (normalRadius /
              seamDelta T w) • (q : ℂ × ℂ).2 ∧
            Ψ q = blockIn T 2 w (FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) a)) ∧
        (∀ a : FiniteKinkPorts.OuterTorus (T.kinkCount 2 w), ‖(a.2 : ℂ)‖ < normalRadius →
          (∃ τ ∈ Ioo (1 / 2 : ℝ) 1,
            a.1 = (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)) →
          blockIn T 2 w (FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) a) ∈ range Ψ) ∧
        ContDiffOn ℝ ∞ (parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2)
          (seamSrc (seamDelta T w) ε ∩
            {q | q.1.im < 0}) ∧
        (∃ Q : ℂ × ℂ → ℂ × ℂ,
          IsOpen (parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 ''
            (seamSrc (seamDelta T w) ε ∩
              {q | q.1.im < 0})) ∧
          ContDiffOn ℝ ∞ Q (parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 ''
            (seamSrc (seamDelta T w) ε ∩
              {q | q.1.im < 0})) ∧
          ∀ q ∈ seamSrc (seamDelta T w) ε ∩
              {q | q.1.im < 0},
            Q (parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 q) = q) ∧
        ContDiffOn ℝ ∞ (childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w))
            (seamDelta T w))
          (seamSrc (seamDelta T w) ε ∩
            {q | 0 < q.1.im}) ∧
        ∃ Q : ℂ × ℂ → ℂ × ℂ,
          IsOpen (childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w))
              (seamDelta T w) ''
            (seamSrc (seamDelta T w) ε ∩
              {q | 0 < q.1.im})) ∧
          ContDiffOn ℝ ∞ Q (childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w))
              (seamDelta T w) ''
            (seamSrc (seamDelta T w) ε ∩
              {q | 0 < q.1.im})) ∧
          ∀ q ∈ seamSrc (seamDelta T w) ε ∩
              {q | 0 < q.1.im},
            Q (childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w))
              (seamDelta T w) q) = q

/-- **Seam target (frozen, OPEN).** The CP4 structure extended across every depth-1↔2 corrected seam of `v`. -/
def seamAtlasTarget : Prop :=
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    ∃ W : Set (ThreeStageLowSpineComplement T), IsOpen W ∧
      (∀ p ∈ blockInterior (T.sign 1 v), ∀ h : blockIn T 1 v p ∈ threeStagePrefix T \ lowSpine T,
        (⟨blockIn T 1 v p, h⟩ : ThreeStageLowSpineComplement T) ∈ W) ∧
      (∀ w : Vertex T 2, (T.children 1 w).1 = v → ∀ p ∈ blockInterior (T.sign 2 w),
        ∀ h : blockIn T 2 w p ∈ threeStagePrefix T \ lowSpine T,
          (⟨blockIn T 2 w p, h⟩ : ThreeStageLowSpineComplement T) ∈ W) ∧
      (∀ w : Vertex T 2, (T.children 1 w).1 = v → ∀ a : FiniteKinkPorts.OuterTorus (T.kinkCount 2 w),
        ‖(a.2 : ℂ)‖ < normalRadius →
        ∀ h : blockIn T 2 w (FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) a) ∈
            threeStagePrefix T \ lowSpine T,
          (⟨_, h⟩ : ThreeStageLowSpineComplement T) ∈ W) ∧
      ∃ A : ChartedSpace (EuclideanHalfSpace 4) W,
        @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 4) ∞ W _ A ∧
        (∀ x : W, @ModelWithCorners.IsInteriorPoint ℝ _ _ _ _ _ _ (𝓡∂ 4) _ _ A x) ∧
        ∀ j : Fin (T.kinkCount 1 v),
          ∃ c : @PartialDiffeomorph ℝ _ Ambient _ _ (EuclideanSpace ℝ (Fin 4)) _ _ Ambient _
              (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient) (𝓡∂ 4) Ambient _ _ W _ A ∞,
            annulus (collarWidth / 2) ⊆ c.source ∧
            ∀ (p : Ambient) (hp : p ∈ annulus (collarWidth / 2)),
              (((c.toPartialEquiv p : W) : ThreeStageLowSpineComplement T) : BlockUnion T) =
                innerOpenPoint T v j (annulusMark p hp)

end Poincare4D.ThreeStageSmoothAtlas

#print Poincare4D.ThreeStageSmoothAtlas.outsideArcFormulaTarget
#print Poincare4D.ThreeStageSmoothAtlas.gammaJacobianTarget
#print Poincare4D.ThreeStageSmoothAtlas.outsideArcSeamChartTarget
#print Poincare4D.ThreeStageSmoothAtlas.seamAtlasTarget
