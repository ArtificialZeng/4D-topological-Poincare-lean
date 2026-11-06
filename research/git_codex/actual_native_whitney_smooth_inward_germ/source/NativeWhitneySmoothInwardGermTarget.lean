import NativeWhitneyCornerTubeInwardJetTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneySmoothInwardGerm
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel TubeModel middleTubeOverlap)

/-- The two literal original strip coordinates, with the inward variable second. -/
def nativeStripCoords (diskSide : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  if diskSide then (p.2,p.1 - p.2) else (p.1 - p.2,p.2)

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

def nativeStripRoom (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (H : ℝ × ℝ → X) (ε : ℝ) (diskSide : Bool) : Set (ℝ × ℝ) :=
  {q | nativeStripCoords diskSide q ∈ ball (0 : ℝ) ε ×ˢ ball (0 : ℝ) ε ∧
    H (nativeStripCoords diskSide q) ∈ Φ.target}

def nativeStripNormalRead (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (H : ℝ × ℝ → X) (diskSide : Bool) (q : ℝ × ℝ) : ℂ :=
  (Φ.symm (H (nativeStripCoords diskSide q))).2

def nativeStripAxis (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (H : ℝ × ℝ → X) (ε : ℝ) (diskSide : Bool) : Set ℝ :=
  (fun t => (t,0)) ⁻¹' nativeStripRoom Φ H ε diskSide

def nativeStripInwardField (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (H : ℝ × ℝ → X) (diskSide : Bool) (t : ℝ) : ℂ :=
  fderiv ℝ (nativeStripNormalRead Φ H diskSide) (t,0) (0,1)

def nativeSmoothInwardGermProperty
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (H : ℝ × ℝ → X) (ε : ℝ) (diskSide : Bool) : Prop :=
  IsOpen (nativeStripRoom Φ H ε diskSide) ∧
  IsOpen (nativeStripAxis Φ H ε diskSide) ∧
  ContDiffOn ℝ ∞ (nativeStripNormalRead Φ H diskSide) (nativeStripRoom Φ H ε diskSide) ∧
  ContDiffOn ℝ ∞ (nativeStripInwardField Φ H diskSide) (nativeStripAxis Φ H ε diskSide) ∧
  ∀ t ∈ nativeStripAxis Φ H ε diskSide,
    nativeStripInwardField Φ H diskSide t =
      fderiv ℝ (fun s => nativeStripNormalRead Φ H diskSide (t,s)) 0 (1 : ℝ)

end

def nativeWhitneySmoothInwardGermTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (H : ℝ × ℝ → X) (ε : ℝ) (diskSide : Bool),
    ContMDiffOn 𝓘(ℝ,ℝ × ℝ) JFour ∞ H (ball (0 : ℝ) ε ×ˢ ball (0 : ℝ) ε) →
    nativeSmoothInwardGermProperty Φ H ε diskSide

def nativeWhitneyOriginalSmoothInwardGermTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ)
    (rev : Bool) (c : PartialDiffeomorph JFour CornerModel X (E2 × E2) ∞) (ε : ℝ),
    0 < ε →
    let interval := ball (0 : ℝ) ε
    let time : ℝ → ℝ := fun t => if rev then 1 - t else t
    let α : ℝ → E2 := fun t => (c (S (Γ (time t)))).2
    let β : ℝ → E2 := fun t => (c (g (Δ (time t)))).1
    let H : ℝ × ℝ → X := fun p => c.symm (β p.2, α p.1)
    (∀ x ∈ c.source, (x ∈ range S ↔ (c x).1 = 0) ∧
      (x ∈ g '' closedBall (0 : ℂ) R ↔ (c x).2 = 0)) →
    (∀ t ∈ interval, H (t,0) = S (Γ (time t)) ∧ H (0,t) = g (Δ (time t))) →
    ContMDiffOn 𝓘(ℝ,ℝ × ℝ) JFour ∞ H (interval ×ˢ interval) →
    (∀ p ∈ interval ×ˢ interval, H p ∈ c.source ∧ c (H p) = (β p.2,α p.1)) →
    fderiv ℝ α 0 (1 : ℝ) ≠ 0 → fderiv ℝ β 0 (1 : ℝ) ≠ 0 →
    ∀ Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞,
      nativeSmoothInwardGermProperty Φ H ε false ∧
      nativeSmoothInwardGermProperty Φ H ε true ∧
      (∀ (d : ℂ → X) (W : Set ℂ) (z : ℂ) (t : ℝ),
        t ∈ nativeStripAxis Φ H ε false → middleTubeOverlap (range S) d W z Φ →
        d z = S (Γ (time t)) → nativeStripInwardField Φ H false t ≠ 0) ∧
      (∀ (d : ℂ → X) (W : Set ℂ) (z : ℂ) (t : ℝ),
        t ∈ nativeStripAxis Φ H ε true → middleTubeOverlap (g '' closedBall (0 : ℂ) R) d W z Φ →
        d z = g (Δ (time t)) → nativeStripInwardField Φ H true t ≠ 0)

end Poincare4D.ActualNativeWhitneySmoothInwardGerm
#print axioms Poincare4D.ActualNativeWhitneySmoothInwardGerm.nativeWhitneySmoothInwardGermTarget
#print axioms Poincare4D.ActualNativeWhitneySmoothInwardGerm.nativeWhitneyOriginalSmoothInwardGermTarget
