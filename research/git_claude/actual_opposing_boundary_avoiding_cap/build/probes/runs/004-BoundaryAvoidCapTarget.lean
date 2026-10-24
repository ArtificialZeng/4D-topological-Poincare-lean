import OppBoundaryTarget
import FixedCurveCapTarget

/-! # CL-RESUME-OPPOSING-BOUNDARY-AVOIDING-CAP: frozen raw target

ONE new cap `β` replaces the actual preceding cap `d` on the unit disk `S = closedBall 0 1`. It is chosen to avoid the
WHOLE original opposing boundary `g '' sphere 0 R`, where `R = (1 + t₁) * outerRadius (kinkCount 2 w)` and
`OriginalExpandedDisk T w = closedBall 0 R`.

Inputs, all actual outputs of preceding producers:
- the ORIGINAL `T`, `hT`, `w` and the native `lChartedSpace` / `lIsManifold` instances on `ieSet T (children 1 w).1`;
- ANY globally smooth `g`;
- ANY cap `d` that is globally smooth, with injective `mfderiv` and native interior values on `S`, and
  `NativeSelfTransverse d S` and `selfTriples d S = ∅`;
- a collar margin `ε > 0` such that, for all `z` with `|‖z‖ - 1| < ε` and all `y ∈ OriginalExpandedDisk T w`,
  `d z ≠ g y`.

There is no cap-boundary avoidance input and no finite-hit input.

Output: `0 < a < min ε 1` and ONE `β` with:
- the same regularity as `d` (smooth, rank, interior, self-transverse, no self-triples);
- `RelativeReplacement d β (ball 0 (1 - a/2))`;
- on the genuine annulus `|‖z‖ - 1| < a/2`, `β = d`, and `β` still avoids ALL of `g(K)`;
- the wider closed outer band `1 - a ≤ ‖z‖ ≤ 1` avoids `g(K)`;
- `Disjoint (β '' S) (g '' sphere 0 R)`.

NOT claimed:
- that the old finite-hit ledger survives; later perturbation must re-establish finite hits;
- cross preparation, Whitney/DET, the theorem. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOpposingBoundaryAvoidingCap
open Set Metric Function Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualTruncatedThirdCoreIncidence (t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane JFour RelativeReplacement)
open ActualImmersionSelfPairs (NativeSelfTransverse)
open ActualFiniteTripleExclusion (selfTriples)
open ActualOriginalC3TransverseAssembly (OriginalExpandedDisk)

/-- **The frozen raw target.** -/
def opposingBoundaryAvoidingCapTarget : Prop :=
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T → ∀ (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ (g d : ℂ → ieSet T (T.children 1 w).1),
      ContMDiff IPlane JFour ∞ g → ContMDiff IPlane JFour ∞ d →
      (∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (mfderiv IPlane JFour d z)) →
      (∀ z ∈ closedBall (0 : ℂ) 1, JFour.IsInteriorPoint (d z)) →
      NativeSelfTransverse d (closedBall 0 1) → selfTriples d (closedBall 0 1) = ∅ →
      ∀ ε : ℝ, 0 < ε →
      (∀ z : ℂ, |‖z‖ - 1| < ε → ∀ y : OriginalExpandedDisk T w, d z ≠ g (y : ℂ)) →
      ∃ a : ℝ, 0 < a ∧ a < ε ∧ a < 1 ∧
      ∃ β : ℂ → ieSet T (T.children 1 w).1,
        ContMDiff IPlane JFour ∞ β ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (mfderiv IPlane JFour β z)) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, JFour.IsInteriorPoint (β z)) ∧
        NativeSelfTransverse β (closedBall 0 1) ∧ selfTriples β (closedBall 0 1) = ∅ ∧
        RelativeReplacement d β (ball 0 (1 - a / 2)) ∧
        (∀ z : ℂ, |‖z‖ - 1| < a / 2 → β z = d z ∧ ∀ y : OriginalExpandedDisk T w, β z ≠ g (y : ℂ)) ∧
        (∀ z : ℂ, 1 - a ≤ ‖z‖ → ‖z‖ ≤ 1 → ∀ y : OriginalExpandedDisk T w, β z ≠ g (y : ℂ)) ∧
        Disjoint (β '' closedBall 0 1)
          (g '' sphere (0 : ℂ) ((1 + t₁) * FiniteKinkPorts.outerRadius (T.kinkCount 2 w)))

/-- The frozen literal raw consumer. -/
theorem opposingBoundaryAvoidingCapExactRaw (h : opposingBoundaryAvoidingCapTarget) :
    opposingBoundaryAvoidingCapTarget := h

end Poincare4D.ActualOpposingBoundaryAvoidingCap
#print axioms Poincare4D.ActualOpposingBoundaryAvoidingCap.opposingBoundaryAvoidingCapExactRaw
