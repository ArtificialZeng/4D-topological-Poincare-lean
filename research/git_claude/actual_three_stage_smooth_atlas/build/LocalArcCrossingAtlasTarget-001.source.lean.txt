import LocalArcCrossing

/-!
# CL-ACTUAL-LOCAL-ARC-CROSSING-CHART, checkpoint 2: frozen targets

The crossing chart itself (`localArcCrossingTarget`) is proved. These targets are the compatibility checkpoint of
the same task; earlier frozen targets and sources are unchanged.

**`localArcCollarInjTarget` (leaf).** The regularized collar is globally injective over the local arc:
`τ ∈ (0, 1/2)`, `|Re ζ|, |Im ζ| < 1/16`, depth `0 ≤ d < 1/16`. Consequently two crossing charts of the SAME
child preserve the exact `τ`, `ζ` and depth on their overlap. This is a statement about the explicit formula,
independent of the chosen centres and phase windows.

**`localArcAtlasTarget`.** There is ONE `C^∞` atlas `A`, with every point interior, on an open set `W` of the
ORIGINAL complement. `W` contains the outside-seam footprint `outsideSeamSet T v` and every corrected seam point
of `v` over the open local arc (`localArcSeamSet`). The SAME `A` carries:
- the marked chart, literally `innerOpenPoint T v j (annulusMark p)`;
- every outside-arc seam chart `seamChart T w`;
- every parent CP3 chart off the spine;
- every child CP3 chart;
- for every local-arc centre, a crossing chart with source `crossSrc V ε`, given by the EXACT crossing formulas:
  - on `Im x = 0`, the corrected mark and the attaching map;
  - on `Im x > 0`, the child `outsideChart` at `childCoord`;
  - on `Im x ≤ 0`, the parent `localInclusion` at `crossParent`;
  - on `Im x < 0`, the CP3 `localChart` at `crossParent`.

The path junctions `τ = 1/2` and `τ = 0 ≡ 1` are NOT covered, so this is not `seamAtlasTarget`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian (threeStagePrefix lowSpine ThreeStageLowSpineComplement)
open TorusNeighborhood (innerOpenPoint collarWidth)

/-- **Leaf (frozen).** Global injectivity of the regularized collar over the local arc. -/
def localArcCollarInjTarget : Prop :=
  ∀ (negative : Bool) (p p' : (ℝ × ℂ) × ℝ),
    p.1.1 ∈ Ioo (0 : ℝ) (1 / 2) → p'.1.1 ∈ Ioo (0 : ℝ) (1 / 2) →
    |p.1.2.re| < 1 / 16 → |p.1.2.im| < 1 / 16 → |p'.1.2.re| < 1 / 16 → |p'.1.2.im| < 1 / 16 →
    0 ≤ p.2 → p.2 < 1 / 16 → 0 ≤ p'.2 → p'.2 < 1 / 16 →
    collarReal negative p = collarReal negative p' → p = p'

/-- The corrected seam points of `v` over the open local arc. -/
def localArcSeamSet (T : LevelTree) (v : Vertex T 1) : Set (ThreeStageLowSpineComplement T) :=
  {x | ∃ w : Vertex T 2, (T.children 1 w).1 = v ∧ ∃ a : FiniteKinkPorts.OuterTorus (T.kinkCount 2 w),
    ‖(a.2 : ℂ)‖ < normalRadius ∧
    (∃ τ ∈ Ioo (0 : ℝ) (1 / 2), a.1 = (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)) ∧
    x.val = blockIn T 2 w (FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) a)}

/-- **Target (frozen).** One atlas across the outside-seam footprint and every local-arc crossing chart. -/
def localArcAtlasTarget : Prop :=
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    ∃ W : Set (ThreeStageLowSpineComplement T), IsOpen W ∧ outsideSeamSet T v ⊆ W ∧ localArcSeamSet T v ⊆ W ∧
    ∃ A : ChartedSpace (EuclideanHalfSpace 4) W,
      @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 4) ∞ W _ A ∧
      (∀ x : W, @ModelWithCorners.IsInteriorPoint ℝ _ _ _ _ _ _ (𝓡∂ 4) _ _ A x) ∧
      (∀ j : Fin (T.kinkCount 1 v),
        ∃ c : @PartialDiffeomorph ℝ _ Ambient _ _ (EuclideanSpace ℝ (Fin 4)) _ _ Ambient _
            (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient) (𝓡∂ 4) Ambient _ _ W _ A ∞,
          annulus (collarWidth / 2) ⊆ c.source ∧
          ∀ (p : Ambient) (hp : p ∈ annulus (collarWidth / 2)),
            (((c.toPartialEquiv p : W) : ThreeStageLowSpineComplement T) : BlockUnion T) =
              innerOpenPoint T v j (annulusMark p hp)) ∧
      (∀ w : Vertex T 2, (T.children 1 w).1 = v →
        ∃ c : @PartialDiffeomorph ℝ _ Ambient _ _ (EuclideanSpace ℝ (Fin 4)) _ _ Ambient _
            (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient) (𝓡∂ 4) Ambient _ _ W _ A ∞,
          c.source = seamSrc (seamDelta T w) seamEps ∧
          ∀ (q : Ambient) (hq : q ∈ seamSrc (seamDelta T w) seamEps),
            (((c.toPartialEquiv q : W) : ThreeStageLowSpineComplement T) : BlockUnion T) = seamChart T w ⟨q, hq⟩) ∧
      (∀ i : Option (Label (T.kinkCount 1 v)), (wSrc T v i).Nonempty →
        ∃ c : @PartialDiffeomorph ℝ _ Ambient _ _ (EuclideanSpace ℝ (Fin 4)) _ _ Ambient _
            (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient) (𝓡∂ 4) Ambient _ _ W _ A ∞,
          c.source = wSrc T v i ∧
          ∀ (p : Ambient) (hp : p ∈ wSrc T v i),
            (((c.toPartialEquiv p : W) : ThreeStageLowSpineComplement T) : BlockUnion T) =
              blockIn T 1 v (blockMap (T.sign 1 v) i ⟨p, wSrc_sub T v i hp⟩).val) ∧
      (∀ w : Vertex T 2, (T.children 1 w).1 = v → ∀ i : Option (Label (T.kinkCount 2 w)),
        ∃ c : @PartialDiffeomorph ℝ _ Ambient _ _ (EuclideanSpace ℝ (Fin 4)) _ _ Ambient _
            (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient) (𝓡∂ 4) Ambient _ _ W _ A ∞,
          c.source = blockSrc i ∧
          ∀ (p : Ambient) (hp : p ∈ blockSrc i),
            (((c.toPartialEquiv p : W) : ThreeStageLowSpineComplement T) : BlockUnion T) =
              blockIn T 2 w (blockMap (T.sign 2 w) i ⟨p, hp⟩).val) ∧
      ∀ w : Vertex T 2, (T.children 1 w).1 = v → ∀ (τ₀ : ℝ) (ζ₀ : ℂ), τ₀ ∈ Ioo (0 : ℝ) (1 / 2) →
        ‖ζ₀‖ < seamDelta T w →
        ∃ ε : ℝ, 0 < ε ∧ ∃ V : Set (ℝ × ℂ), IsOpen V ∧ (τ₀, ζ₀) ∈ V ∧
          V ⊆ Ioo (0 : ℝ) (1 / 2) ×ˢ ball (0 : ℂ) (seamDelta T w) ∧
          ∃ c : @PartialDiffeomorph ℝ _ Ambient _ _ (EuclideanSpace ℝ (Fin 4)) _ _ Ambient _
              (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient) (𝓡∂ 4) Ambient _ _ W _ A ∞,
            c.source = crossSrc V ε ∧
            (∀ (q : Ambient) (_hq : q ∈ crossSrc V ε), q.1.im = 0 →
              ∃ a : FiniteKinkPorts.OuterTorus (T.kinkCount 2 w),
                a.1 = (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm ((q.1.re : ℝ) : loopCircle) ∧
                (a.2 : ℂ) = (normalRadius / seamDelta T w) • q.2 ∧
                (((c.toPartialEquiv q : W) : ThreeStageLowSpineComplement T) : BlockUnion T) =
                  blockIn T 2 w (FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) a) ∧
                (((c.toPartialEquiv q : W) : ThreeStageLowSpineComplement T) : BlockUnion T) =
                  blockIn T 1 (T.children 1 w).1 (CoreFramedTubeBridge.explicitAttachMap
                    (T.sign 1 (T.children 1 w).1) (fun _ => T.kinkCount 2 w) (T.children 1 w).2 a)) ∧
            (∀ (q : Ambient) (_hq : q ∈ crossSrc V ε), 0 < q.1.im →
              ∃ h : childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q ∈
                  FiniteNormalGerms.outsideSource (T.kinkCount 2 w),
                (((c.toPartialEquiv q : W) : ThreeStageLowSpineComplement T) : BlockUnion T) =
                  blockIn T 2 w (FiniteNormalGerms.outsideChart (T.sign 2 w) ⟨_, h⟩)) ∧
            (∀ (q : Ambient) (_hq : q ∈ crossSrc V ε), q.1.im ≤ 0 →
              ∃ h : crossParent (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) q ∈
                  KinkyPlumbing.closedCrossSet normalRadius portRadius,
                (((c.toPartialEquiv q : W) : ThreeStageLowSpineComplement T) : BlockUnion T) =
                  blockIn T 1 (T.children 1 w).1
                    (FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1) (T.children 1 w).2
                      ((KinkyPlumbing.closedPlumbingHomeomorph (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
                        (by norm_num : normalRadius ≤ portRadius)).symm ⟨_, h⟩))) ∧
            ∀ (q : Ambient) (_hq : q ∈ crossSrc V ε), q.1.im < 0 →
              ∃ h : crossParent (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) q ∈
                  GlobalPlumbingInteriorCharts.localSource,
                (((c.toPartialEquiv q : W) : ThreeStageLowSpineComplement T) : BlockUnion T) =
                  blockIn T 1 (T.children 1 w).1
                    (FiniteNormalGerms.localChart (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 ⟨_, h⟩)

end Poincare4D.ThreeStageSmoothAtlas

#print Poincare4D.ThreeStageSmoothAtlas.localArcCollarInjTarget
#print Poincare4D.ThreeStageSmoothAtlas.localArcSeamSet
#print Poincare4D.ThreeStageSmoothAtlas.localArcAtlasTarget
