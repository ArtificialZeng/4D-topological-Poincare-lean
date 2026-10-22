import PatchGeometry

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff Classical

namespace Poincare4D.ActualIntegerFrequencyTwistPatch
open ActualBoundaryTwistStrip EndpointFlatTwistStrip

/-- Same original flat longitudinal clock, with one literal integer frequency. -/
def angle_m (m : ℤ) (u : ℝ) : ℝ := 2 * Real.pi * (m : ℝ) * flatTime u

/-- Same original four coordinate formula and SAME cutoff amplitude. -/
def multiPatch (m : ℤ) (q : Plane) : Four :=
  let s := Real.sin (angle_m m q.1)
  let c := Real.cos (angle_m m q.1)
  let p := ClosedBoundaryTwistPatch.amplitude q.2
  ![q.1, p*s, q.2+p*(c-1), -p*s/2+q.2*p*(1-c)]

def multiSheetReading (m : ℤ) (q : Plane) : Plane :=
  ((multiPatch m q) 2, (multiPatch m q) 3)

/-- Actual new sheet hits, excluding the whole old bottom edge. -/
def addedSource (m : ℤ) : Set Plane :=
  {q | q ∈ ClosedBoundaryTwistPatch.rectangle ∧ 0 < q.2 ∧ multiPatch m q ∈ sheet}

/-- CP1: faithful whole-map geometry. No desired geometry certificate is an input. -/
def integerFrequencyGeometryTarget : Prop :=
  (multiPatch 0 = ClosedBoundaryTwistPatch.straightBaseline) ∧
  (multiPatch 1 = ClosedBoundaryTwistPatch.completePatch) ∧
  ∀ m : ℤ,
    ContDiff ℝ ∞ (multiPatch m) ∧
    (∀ q, Injective (fderiv ℝ (multiPatch m) q)) ∧
    InjOn (multiPatch m) {q | 0 ≤ q.2} ∧
    EqOn (multiPatch m) ClosedBoundaryTwistPatch.straightBaseline
      {q | q.1 < 1/4 ∨ 3/4 < q.1 ∨ 1 < q.2} ∧
    (∀ q, 0 ≤ q.2 → multiPatch m q ≠ ClosedBoundaryTwistPatch.straightBaseline q →
      q ∈ ClosedBoundaryTwistPatch.supportContainer) ∧
    (∀ u, multiPatch m (u,0) = ![u,0,0,0]) ∧
    (∀ u a, fderiv ℝ (multiPatch m) (u,0) (a,0) = ![a,0,0,0]) ∧
    (∀ u, fderiv ℝ (multiPatch m) (u,0) (0,1) =
      ![0,Real.sin (angle_m m u),Real.cos (angle_m m u),-Real.sin (angle_m m u)/2]) ∧
    IsEmbedding (fun q : ClosedBoundaryTwistPatch.rectangle => multiPatch m q)

/-- CP2: exact whole-rectangle incidence, finite added set and every actual crossing. -/
def integerFrequencyIncidenceTarget : Prop :=
  ∀ m : ℤ,
    (∀ u v, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 2 →
      (multiPatch m (u,v) ∈ sheet ↔
        v = 0 ∨ (v = 1/2 ∧ Real.sin (angle_m m u) = 1))) ∧
    (addedSource m).Finite ∧
    (addedSource m =
      {q | q ∈ ClosedBoundaryTwistPatch.rectangle ∧
        q.2 = 1/2 ∧ Real.sin (angle_m m q.1) = 1}) ∧
    (∀ q ∈ addedSource m,
      m ≠ 0 ∧ 1/4 < q.1 ∧ q.1 < 3/4 ∧ 0 < deriv flatTime q.1 ∧
      multiPatch m q = ![q.1,1/2,0,0] ∧
      (∀ a b, fderiv ℝ (multiSheetReading m) q (a,b) =
        (-Real.pi*(m:ℝ)*deriv flatTime q.1*a,
          Real.pi*(m:ℝ)*deriv flatTime q.1*a/2+b/2)) ∧
      Bijective (fderiv ℝ (multiSheetReading m) q))

/-- One frequency in ONE original room; no winding or normal-framing assertion. -/
def integerFrequencyPatchTarget : Prop :=
  integerFrequencyGeometryTarget ∧ integerFrequencyIncidenceTarget

end Poincare4D.ActualIntegerFrequencyTwistPatch
