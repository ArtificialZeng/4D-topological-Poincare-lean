import NativeWhitneyLensSeamCoordinatesTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyLensSeamCoordinates
open WholeWhitneyCollar
open ActualNativeWhitneySmoothInwardGerm (nativeStripCoords)

theorem nativeWhitneyLensSeamCoordinates_literal :
    nativeWhitneyLensSeamCoordinatesTarget ↔
  ((∀ diskSide : Bool, ContDiff ℝ ∞ (seamEdgeChart diskSide) ∧
    Involutive (seamEdgeChart diskSide) ∧
    ∀ t, seamEdgeChart diskSide (t,0) = (if diskSide then upper t else diam t)) ∧
  ∀ rev : Bool,
    (∃ Φ : PartialDiffeomorph planeModel planeModel Plane Plane ∞,
      Φ.source = {p | 0 < seamScale rev p.1} ∧
      Φ.target = {q | q.1 < 1} ∧
      (Φ : Plane → Plane) = seamToStrip rev ∧
      (Φ.symm : Plane → Plane) = seamFromStrip rev) ∧
    (∀ t, seamToStrip rev (t,0) = (seamTime rev t,0)) ∧
    (∀ t, 0 < seamScale rev t →
      HasDerivAt (fun s => (seamToStrip rev (t,s)).2) (seamScale rev t)⁻¹ 0 ∧
      0 < (seamScale rev t)⁻¹) ∧
    ∀ (diskSide : Bool) (ε : ℝ), ε ≤ 1/8 →
      let W : Set Plane := ball (0 : ℝ) ε ×ˢ ball (0 : ℝ) ε
      let U := seamRoom rev diskSide ε
      IsOpen U ∧
      (∀ p, p ∈ U ↔ 0 < seamScale rev p.1 ∧
        seamEdgeChart diskSide p ∈ seamCornerSource rev '' W) ∧
      (∀ p ∈ U, seamCornerSource rev
        (nativeStripCoords diskSide (seamToStrip rev p)) = seamEdgeChart diskSide p) ∧
      (∀ p ∈ U, (seamCornerHomeo rev).symm (seamEdgeChart diskSide p) =
        nativeStripCoords diskSide (seamToStrip rev p)) ∧
      ∀ t, (t,0) ∈ U →
        (seamCornerHomeo rev).symm (seamEdgeChart diskSide (t,0)) =
          (if diskSide then (0,seamTime rev t) else (seamTime rev t,0))) := Iff.rfl

end Poincare4D.ActualNativeWhitneyLensSeamCoordinates
#print axioms Poincare4D.ActualNativeWhitneyLensSeamCoordinates.nativeWhitneyLensSeamCoordinates_literal
