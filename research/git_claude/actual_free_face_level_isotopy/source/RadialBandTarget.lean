import TubeCorrectionTarget

/-!
# CL-ACTUAL-FREE-FACE-LEVEL-ISOTOPY: frozen raw target L4 (same-chart radial band flow)

The final raw consumer stays the unchanged `Poincare4D.ActualTubeCorrection.fullTubeCorrectionTarget`. That statement
CHOOSES its band transport `B` existentially. This target freezes the first genuinely dynamic, unconditional leaf of
the route to it: a band transport of the SAME original `g` whose actual flow is the literal radial flow in the SAME
original chart `χ` of `D₂ = indexTwoChart F p hk2`.

The corridor point at height `h` is `χ (recombine n (√(‖n‖² + 2(h − c)) • y))`. It lies on the original level
`c + (‖pos‖² − ‖neg‖²)/2 = h`. The required flow keeps the negative coordinate `n` and the positive direction `y`, and
moves only the positive radius. No flow, field, radial law, matching or isotopy is an input.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualFreeFaceLevelIsotopy
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ProperMorseHandleAttachment ProperMorseHandleCharts
open ActualSmoothMorseNormalProducts ActualTubeCorrection

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- The literal same-chart radial corridor point at height `h`, with negative coordinate `n` and positive direction `y`. -/
def radialBandPoint {c : ℝ} (D₂ : MorseChart 5 2 two_le_five c fiveModel g)
    (n : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin (5-2))) (h : ℝ) : CappedCylinder (U:Set P) :=
  D₂.χ (recombine two_le_five n (Real.sqrt (‖n‖^2 + 2*(h - c)) • y))

/-- **L4, the same-chart radial band flow.**
- **Inputs.** ORIGINAL data `A₀`, the actual joint family `F`, an interior critical point `p` with `k(p) = 2` and its
  actual chart `D₂ = indexTwoChart F p hk2`. A regular band `[lo, hi]` with `c < lo < h₀ ≤ s = c + r(D₂)²/2 < hi`, and
  a radius `0 < κ < r(D₂)`.
- **Output.** A genuine band transport `B` of the SAME `g` on `[lo, hi]`. Its actual flow sends every corridor point
  (`‖n‖ ≤ κ`, `‖y‖ = 1`, heights `h, h − τ ∈ [h₀, s]`) to the corridor point at height `h − τ`, with the SAME `n` and
  `y`. -/
def radialBandTarget : Prop :=
  ∀ (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hk2 : F.interior.k p.val = 2) (lo hi h₀ κ : ℝ)
    (hreg : ∀ x, g x ∈ Icc lo hi → ¬IsCriticalPointAt nativeModel g x)
    (hB : ∀ x : P, f₀ x ∈ Icc lo hi → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT : ∀ x : U, f₁ x ∈ Icc lo hi → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x),
    c < lo → lo < h₀ → h₀ ≤ c + (handleRadius (indexTwoChart F p hk2))^2/2 →
    c + (handleRadius (indexTwoChart F p hk2))^2/2 < hi → 0 < κ → κ < handleRadius (indexTwoChart F p hk2) →
    ∃ B : SmoothTransportFamily U g A₀.smooth lo hi (originalRegularBand A₀ hreg hB hT),
      ∀ (n : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin (5-2))), ‖n‖ ≤ κ → ‖y‖ = 1 →
        ∀ h τ : ℝ, h ∈ Icc h₀ (c + (handleRadius (indexTwoChart F p hk2))^2/2) →
          h - τ ∈ Icc h₀ (c + (handleRadius (indexTwoChart F p hk2))^2/2) →
          B.dynamics.flow (radialBandPoint (indexTwoChart F p hk2) n y h) τ =
            radialBandPoint (indexTwoChart F p hk2) n y (h - τ)

end Poincare4D.ActualFreeFaceLevelIsotopy

#print Poincare4D.ActualFreeFaceLevelIsotopy.radialBandTarget
