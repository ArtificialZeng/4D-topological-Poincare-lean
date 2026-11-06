import NativeWhitneyCollarPasteTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyCornerEdgeEqOn
open WholeWhitneyCollar PrescribedLocalCornerPatch
open ManifoldRelativeImmersion (JFour)
open ActualNativeWhitneyLensSeamCoordinates
open ActualNativeWhitneySmoothInwardGerm (nativeStripCoords)
open ActualNativeWhitneyCollarPaste

/-- The same physical corner patch, read in coordinates of the selected original edge. -/
def nativeCornerEdgeRead {X : Type} (H : Plane → X) (rev diskSide : Bool) : Plane → X :=
  H ∘ (seamCornerHomeo rev).symm ∘ seamEdgeChart diskSide

/-- Actual edge-coordinate membership and equality on the physical corner/edge intersection. -/
def nativeWhitneyCornerEdgeEqOnTarget : Prop :=
  ∀ (rev diskSide : Bool) (η δ : ℝ),
    0 < η → η ≤ 1/8 → 0 < δ → δ ≤ η/8 →
    (∀ p ∈ nativeEdgeStrip η δ, seamEdgeChart diskSide p ∈ nativeCornerPatch rev η →
      seamTime rev p.1 ∈ Ioo (η/2) (2*η) ∧ 0 < seamScale rev p.1 ∧
      p ∈ seamRoom rev diskSide η ∧
      (seamCornerHomeo rev).symm (seamEdgeChart diskSide p) =
        nativeStripCoords diskSide (seamToStrip rev p)) ∧
    ∀ (X : Type) (H P : Plane → X),
      (∀ p ∈ nativeEdgeStrip η δ, seamTime rev p.1 ∈ Ioo (η/2) (2*η) →
        p ∈ seamRoom rev diskSide η →
        P p = H (nativeStripCoords diskSide (seamToStrip rev p))) →
      EqOn (H ∘ (seamCornerHomeo rev).symm) (P ∘ seamEdgeChart diskSide)
        (nativeCornerPatch rev η ∩ nativeEdgePatch diskSide η δ)

/-- The same original corner, pulled back to the edge coordinates with its exact original axis.
Every compact interval of positive original corner times has a full open rectangle of uniform width. -/
def nativeWhitneyCornerEdgePullbackTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (rev diskSide : Bool) (ε : ℝ) (H : Plane → X) (A : ℝ → X) (a b : ℝ),
    0 < ε → ε ≤ 1/8 → a ≤ b →
    let W : Set Plane := ball (0 : ℝ) ε ×ˢ ball (0 : ℝ) ε
    ContMDiffOn planeModel JFour ∞ H W →
    (∀ z ∈ W, Injective (mfderiv planeModel JFour H z) ∧ JFour.IsInteriorPoint (H z)) →
    (∀ t ∈ Ioo (-ε) ε, H (if diskSide then (0,t) else (t,0)) = A (seamTime rev t)) →
    (∀ t ∈ Icc a b, seamTime rev t ∈ Ioo 0 ε) →
    let U := seamRoom rev diskSide ε
    let P := nativeCornerEdgeRead H rev diskSide
    IsOpen U ∧
    (∃ l u r : ℝ, l < a ∧ b < u ∧ 0 < r ∧ Ioo l u ×ˢ Ioo (-r) r ⊆ U) ∧
    ContMDiffOn planeModel JFour ∞ P U ∧
    (∀ p ∈ U, Injective (mfderiv planeModel JFour P p) ∧ JFour.IsInteriorPoint (P p)) ∧
    (∀ t, (t,0) ∈ U → P (t,0) = A t)

end Poincare4D.ActualNativeWhitneyCornerEdgeEqOn
#print axioms Poincare4D.ActualNativeWhitneyCornerEdgeEqOn.nativeWhitneyCornerEdgeEqOnTarget
#print axioms Poincare4D.ActualNativeWhitneyCornerEdgeEqOn.nativeWhitneyCornerEdgePullbackTarget
