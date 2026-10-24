import TruncatedC3Incidence
import ThirdCoreRadialMain

/-! # CL-ACTUAL-C3-LOCAL-SOURCE-CHART: frozen target

Freedman 1982 pp. 385 and 388: the original extended C3 track, at the retained torus hit.

For every original tree `T`, no-terminal premise and depth-two `w`, a genuine `OpenPartialHomeomorph`
`χ : ℝ × ℝ → TruncatedC3Source T w t₁` (with `t₁ = 1/4`, the source of proof `5f3988c1a`) around `(1/8, 7/36)`.
- Its forward map is the ORIGINAL track source parametrization `(t, r) ↦ Sum.inr (t, radialSource m s r)`, with the
  actual subtype proofs supplied existentially.
- `(1/8, 7/36)` is in the source and maps to the exact original hit `Sum.inr (1/8, crossingSource m s)`.
- Every source point obeys `0 < t < 1/4` and `1/8 < r < 1/4`.
- Consumer: the ACTUAL `truncC3Map` gives `fVal (truncC3Map (χ x)) = thirdCoreTrack T w t (radialSource m s r)`.

Unchanged: the compact `Sum` source (seam duplication kept), `radialSource`, `crossingSource` and `truncC3Map`.

NOT claimed: native differentiability or transversality, or that the whole `Sum` is a manifold. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3LocalSourceChart
open Set Metric Function Topology unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas.Incoming (fVal)
open ActualTruncatedThirdCoreIncidence (ThirdCircle TruncatedC3Source truncC3Map t₁)

/-- **The frozen target.** -/
def c3LocalSourceChartTarget : Prop :=
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    ∃ χ : OpenPartialHomeomorph (ℝ × ℝ) (TruncatedC3Source T w t₁),
      ((1 / 8 : ℝ), (7 / 36 : ℝ)) ∈ χ.source ∧
      χ ((1 / 8 : ℝ), (7 / 36 : ℝ)) =
        Sum.inr ⟨(⟨1 / 8, by norm_num, by norm_num⟩,
          ActualThirdCoreTrack.crossingSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)),
          by norm_num [t₁]⟩ ∧
      (∀ x ∈ χ.source, 0 < x.1 ∧ x.1 < 1 / 4 ∧ 1 / 8 < x.2 ∧ x.2 < 1 / 4 ∧
        ∃ (h0 : x.1 ∈ I) (h1 : ((⟨x.1, h0⟩ : I) : ℝ) ≤ t₁),
          χ x = Sum.inr ⟨(⟨x.1, h0⟩, ActualThirdCoreTrack.radialSource (T.kinkCount 2 w)
            (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) x.2), h1⟩) ∧
      (∀ x ∈ χ.source, ∃ h0 : x.1 ∈ I,
        fVal T (T.children 1 w).1 (truncC3Map T w (χ x)) =
          ActualThirdCoreTrack.thirdCoreTrack T w ⟨x.1, h0⟩
            (ActualThirdCoreTrack.radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) x.2))

theorem c3LocalSourceChartExactRaw (h : c3LocalSourceChartTarget) : c3LocalSourceChartTarget := h

end Poincare4D.ActualC3LocalSourceChart

#print axioms Poincare4D.ActualC3LocalSourceChart.c3LocalSourceChartTarget
