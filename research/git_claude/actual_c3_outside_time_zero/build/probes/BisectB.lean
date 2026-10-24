import OutsideSeamTarget

/-! # First target proof: the exact original two-sided readout in the SAME outside seam chart

The chart value is `fVal (fMap outsideSeamIndex ⟨Q x, _⟩) = seamChart T w ⟨Q x, _⟩` (rfl).
- **Child side `d ≥ 0`** (`seamChart_child`). `childCoord (τ + i d, 0) = ((R - d) • eArg τ, 0)`. Since `|d| < 1/16`,
  this point is in the ORIGINAL outer piece (`child_base_mem`), where the ORIGINAL core is
  `outsideInclusion ((R - d) • eArg τ, normalZero)` (`core_on_outerPiece`).
- **Parent side `d ≤ 0`** (`seamChart_parent`): this is the new positive-time computation.
  - `outsideArcFormula_holds` at `nn = normalZero` gives the ORIGINAL attach point
    `explicitAttachMap (ζ, 0) = outsideInclusion o`, with `o = parentCoord (τ, 0)`.
  - The ORIGINAL SDR on outside points is `homotopyFun_outside` (rfl) followed by `normalContraction t`, which scales the
    normal by `(1 - t)`.
  - At `t = -d/normalRadius` the normal radius is `(1 - t) · normalRadius = normalRadius + d`, which is exactly
    `parentCoord (τ + i d, 0)`.
- The time `t` lies in `[0, 1/8) ⊆ I` and `t ≤ t₁`. No kink-sign restriction is used. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualC3OutsideTimeZero
open Set Metric Function Topology unitInterval
open GlobalSelfPlumbing (normalRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ThreeStageSmoothAtlas (eArg seamSrc seamDelta seamEps parentCoord childCoord)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily FIndex fSrc fMap fVal)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)

/-- The chart value is the seam chart. -/
theorem fMap_seam (T : LevelTree) (w : Vertex T 2) {x : ℝ × ℝ} (hm : seamQ x ∈ fSrc T (T.children 1 w).1 (outsideSeamIndex T w)) :
    fVal T (T.children 1 w).1 (fMap T (T.children 1 w).1 (outsideSeamIndex T w) ⟨seamQ x, hm⟩) =
      ThreeStageSmoothAtlas.seamChart T w ⟨seamQ x, hm⟩ := rfl

end Poincare4D.ActualC3OutsideTimeZero
