import H3NativeUpperChart

noncomputable section
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.ActualNativeWhitneyOriginalPairCollar (originalPairCornerMap)
open Poincare4D.ActualNativeWhitneyOriginalPairCollarJets
open Poincare4D.ActualNativeWhitneyCompleteEdgeStrip (EdgeRegularOn)
open Poincare4D.ActualNativeWhitneyCollarPaste (nativeCornerPatch nativeEdgePatch)
open Poincare4D.ActualNativeWhitneyLensSeamCoordinates (seamCornerHomeo)
open Poincare4D.WholeWhitneyCollar (Plane upper)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalCorner
open Poincare4D.H3.OriginalMiddleEdge
open Poincare4D.H3.OriginalNativeLens

namespace Poincare4D.H3.OriginalNativeUpper

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
  {C : BPairCertificate B first second χd χa ud vd ua va}
  {G₀ : ActualGerms C false} {G₁ : ActualGerms C true}
  {N₀ : ActualCorner C false G₀} {N₁ : ActualCorner C true G₁}

def originalRealSquare {rev : Bool} {G : ActualGerms C rev} (N : ActualCorner C rev G) :
    Plane → T.N i 7 :=
  letI := (T.Nsmooth i 7).charts
  fun p => N.model.chart ((p.1 : ℂ), (p.2 : ℂ))

/-- A single upper strip for the same corner pair and original ascending
tube, with the pure end windows and the physical upper inward jet. -/
def UpperEdgeJet (Q : CornerPair N₀ N₁) (F : OriginalTubes Q.rooms) : Prop :=
  letI := (T.Nsmooth i 7).charts
  letI := (T.Nsmooth i 7).manifold
  let H₀ := originalPairCornerMap (descSheet B k) (sheetRead (B.a j) χa)
    (descPath C) (ascCurve C) false Q.left.data.chart
  let H₁ := originalPairCornerMap (descSheet B k) (sheetRead (B.a j) χa)
    (descPath C) (ascCurve C) true Q.right.data.chart
  ∃ (r : ℝ) (strip : Plane → T.N i 7) (ν : ℝ → ℂ),
    0 < r ∧ EdgeRegularOn strip (sheetRead (B.a j) χa ∘ ascCurve C) (Q.η/2) (1-Q.η/2) r ∧
    OriginalPairEdgeJetRead F.ascending.chart (sheetRead (B.a j) χa '' closedBall 0 Q.rooms.ra)
      true H₀ H₁ strip (ascCurve C) ν Q.η r ∧
    (∀ t ∈ Ioo (originalJetLower Q.η) (originalJetUpper Q.η),
      let read := fun p : Plane => F.ascending.chart.symm (strip (upperLensChart.symm p))
      read (upper t) = (C.ascending.curve (1-t),0) ∧
      (fderiv ℝ read (upper t) (0,-1)).2 = ν t ∧ ν t ≠ 0) ∧
    ∀ w, 0 < w → w ≤ r → w ≤ Q.η/8 →
      EqOn (originalRealSquare N₀ ∘ (seamCornerHomeo false).symm) (strip ∘ upperLensChart.symm)
        (nativeCornerPatch false Q.η ∩ nativeEdgePatch true Q.η w) ∧
      EqOn (originalRealSquare N₁ ∘ (seamCornerHomeo true).symm) (strip ∘ upperLensChart.symm)
        (nativeCornerPatch true Q.η ∩ nativeEdgePatch true Q.η w)

end Poincare4D.H3.OriginalNativeUpper
