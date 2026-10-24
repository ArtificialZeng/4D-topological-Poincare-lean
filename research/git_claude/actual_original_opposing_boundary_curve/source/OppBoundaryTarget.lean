import OrigTorusIncTarget

/-! # CL-RESUME-ORIGINAL-OPPOSING-BOUNDARY-CURVE: frozen raw target

The consumer is Codex-4's `fixedCurveCapAvoidanceTarget_holds`. It takes finitely many fixed curves `c i : ℝ → X`, each
`ContMDiff 𝓘(ℝ, ℝ) JFour ∞`, over compact real intervals. This target writes the boundary of the ORIGINAL source disk
under ANY globally smooth `g : ℂ → ieSet T v` as ONE such curve on `Icc 0 (2π)`. From the ORIGINAL unique torus incidence
of `g` restricted to the disk, it follows that the whole boundary image avoids the ORIGINAL whole marked torus.

The data:
- `R = (1 + t₁) * outerRadius (kinkCount 2 w)` (`boundaryRadius`), so `OriginalExpandedDisk T w = closedBall 0 R`;
- `γ t = g ((R : ℂ) * Complex.exp (t * I))` (`boundaryCurve`).

To prove:
1. `R > 0`, and the retained point `‖↑(originalDiskGluing T w (originalHit T w))‖ < R` (ORIGINAL geometry: interior).
2. For every `g` with `ContMDiff IPlane JFour ∞ g`:
   - `γ` is `ContMDiff 𝓘(ℝ, ℝ) JFour ∞` on all of `ℝ`;
   - `γ '' Icc 0 (2π) = g '' sphere 0 R`;
   - `g '' sphere 0 R` is compact and closed;
   - if `g` restricted to the disk has the ORIGINAL full `OriginalSingleTorusIncidence` (root-produced), then
     `g '' sphere 0 R` is disjoint from `ieMarkedChart '' unitTorus`.

There is no supplied image equality, curve, cap or avoidance hypothesis. NOT claimed: that the boundary of `g` is
embedded, a boundary-fixed regularisation, Whitney/DET, the theorem. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalOpposingBoundaryCurve
open Set Metric Function Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualTruncatedThirdCoreIncidence (t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualPhaseLiftCompression ActualThirdCoreTrack
open ManifoldRelativeImmersion (IPlane JFour)
open ActualOriginalC3TransverseAssembly (OriginalExpandedDisk originalDiskGluing originalHit)
open ActualOriginalTorusCompactIncidence (unitTorus)

/-- The ORIGINAL source boundary radius. -/
def boundaryRadius (T : LevelTree) (w : Vertex T 2) : ℝ := (1 + t₁) * FiniteKinkPorts.outerRadius (T.kinkCount 2 w)

/-- The boundary curve of `g`: the ORIGINAL source boundary, parametrised by angle. -/
def boundaryCurve (T : LevelTree) (w : Vertex T 2) {X : Type} (g : ℂ → X) (t : ℝ) : X :=
  g ((boundaryRadius T w : ℂ) * Complex.exp ((t : ℂ) * Complex.I))

/-- **The frozen raw target.** -/
def opposingBoundaryCurveTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    (OriginalExpandedDisk T w : Set ℂ) = closedBall 0 (boundaryRadius T w) ∧
    0 < boundaryRadius T w ∧
    ‖(originalDiskGluing T w (originalHit T w) : ℂ)‖ < boundaryRadius T w ∧
    ∀ g : ℂ → ieSet T (T.children 1 w).1, ContMDiff IPlane JFour ∞ g →
      ContMDiff 𝓘(ℝ, ℝ) JFour ∞ (boundaryCurve T w g) ∧
      boundaryCurve T w g '' Icc 0 (2 * Real.pi) = g '' sphere (0 : ℂ) (boundaryRadius T w) ∧
      IsCompact (g '' sphere (0 : ℂ) (boundaryRadius T w)) ∧
      IsClosed (g '' sphere (0 : ℂ) (boundaryRadius T w)) ∧
      (OriginalSingleTorusIncidence (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2)
          (crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)).1
          (-(crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)).2)
          (fun y : OriginalExpandedDisk T w => g (y : ℂ)) (originalDiskGluing T w (originalHit T w)) →
        Disjoint (g '' sphere (0 : ℂ) (boundaryRadius T w))
          ((ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2).toPartialEquiv '' unitTorus))

/-- The frozen literal raw consumer. -/
theorem opposingBoundaryCurveExactRaw (h : opposingBoundaryCurveTarget) : opposingBoundaryCurveTarget := h

end Poincare4D.ActualOriginalOpposingBoundaryCurve
#print axioms Poincare4D.ActualOriginalOpposingBoundaryCurve.opposingBoundaryCurveExactRaw
