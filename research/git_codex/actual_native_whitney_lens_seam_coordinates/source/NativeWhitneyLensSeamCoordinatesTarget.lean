import NativeWhitneySmoothInwardGermTarget
import CornerSourceCoordinates

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyLensSeamCoordinates
open WholeWhitneyCollar
open ActualNativeWhitneySmoothInwardGerm (nativeStripCoords)

/-- Physical lens coordinates from the whole-edge time and inward height. -/
def seamEdgeChart (diskSide : Bool) (p : Plane) : Plane :=
  if diskSide then (p.1,p.1 * (1 - p.1) - p.2) else p

/-- The original corner time is reversed at vertex one. -/
def seamTime (rev : Bool) (t : ℝ) : ℝ := if rev then 1 - t else t

def seamScale (rev : Bool) (t : ℝ) : ℝ := 1 - seamTime rev t

def seamToStrip (rev : Bool) (p : Plane) : Plane :=
  (seamTime rev p.1, p.2 / seamScale rev p.1)

def seamFromStrip (rev : Bool) (q : Plane) : Plane :=
  (seamTime rev q.1, (1 - q.1) * q.2)

def seamCornerSource (rev : Bool) : Plane → Plane :=
  if rev then cornerSourceOne else cornerSourceZero

def seamCornerHomeo (rev : Bool) : Plane ≃ₜ Plane :=
  if rev then sourceCornerHomeoOne else sourceCornerHomeoZero

def seamRoom (rev diskSide : Bool) (ε : ℝ) : Set Plane :=
  {p | 0 < seamScale rev p.1 ∧
    nativeStripCoords diskSide (seamToStrip rev p) ∈
      ball (0 : ℝ) ε ×ˢ ball (0 : ℝ) ε}

/-- The exact change of coordinates between the global polynomial lens and
the original end strip. No geometric whole-tube input is used. -/
def nativeWhitneyLensSeamCoordinatesTarget : Prop :=
  (∀ diskSide : Bool, ContDiff ℝ ∞ (seamEdgeChart diskSide) ∧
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
          (if diskSide then (0,seamTime rev t) else (seamTime rev t,0))

end Poincare4D.ActualNativeWhitneyLensSeamCoordinates
#print axioms Poincare4D.ActualNativeWhitneyLensSeamCoordinates.nativeWhitneyLensSeamCoordinatesTarget
