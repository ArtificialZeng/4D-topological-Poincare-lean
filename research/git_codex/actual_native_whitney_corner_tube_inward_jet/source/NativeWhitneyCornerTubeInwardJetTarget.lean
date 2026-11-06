import NativeWhitneyMiddleTubeChartTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyCornerTubeInwardJet
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualSmoothMorseNormalProducts (E2)

abbrev CornerModel := 𝓘(ℝ,E2 × E2)
abbrev TubeModel := IPlane.prod IPlane
abbrev RealLineModel := 𝓘(ℝ,ℝ)

/-- Exact facts at one point of an actual middle tube. The kernel condition
is the second-coordinate equivalence of NativeWhitneyMiddleTubeChartTarget. -/
def middleTubeOverlap {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (sheet : Set X) (d : ℂ → X) (W : Set ℂ) (z : ℂ)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞) : Prop :=
  IsOpen W ∧ ContMDiff IPlane JFour ∞ d ∧ MapsTo d W sheet ∧ z ∈ W ∧
  d z ∈ Φ.target ∧
  ∀ v : TangentSpace JFour (d z),
    (mfderiv JFour TubeModel Φ.symm (d z) v).2 = 0 ↔
      v ∈ LinearMap.range (mfderiv IPlane JFour d z).toLinearMap

/-- Native and real readings of the same normal derivative, on the literal curve. -/
def nonzeroTubeInwardJet {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞) (A : ℝ → X) : Prop :=
  ContMDiffAt RealLineModel TubeModel ∞ (Φ.symm ∘ A) 0 ∧
  (mfderiv RealLineModel TubeModel (Φ.symm ∘ A) 0 (1 : ℝ)).2 ≠ 0 ∧
  fderiv ℝ (fun t => (Φ.symm (A t)).2) 0 (1 : ℝ) ≠ 0

/-- A projected corner read detects a nonzero native middle-tube normal jet. -/
def nativeWhitneyProjectedInwardJetTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (sheet : Set X) (d : ℂ → X) (W : Set ℂ) (z : ℂ)
    (c : PartialDiffeomorph JFour CornerModel X (E2 × E2) ∞)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (π : (E2 × E2) →L[ℝ] E2),
    middleTubeOverlap sheet d W z Φ → d z ∈ c.source →
    (∀ x ∈ c.source, x ∈ sheet → π (c x) = 0) →
    ∀ A : ℝ → X, ContMDiffAt RealLineModel JFour ∞ A 0 → A 0 = d z →
    fderiv ℝ (fun t => π (c (A t))) 0 (1 : ℝ) ≠ 0 →
    nonzeroTubeInwardJet Φ A

/-- Both literal strip directions, for either exact original parameter orientation. -/
def nativeWhitneyCornerTubeInwardJetTarget : Prop :=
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
    (∀ (d : ℂ → X) (W : Set ℂ) (z : ℂ)
      (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞) (t : ℝ),
      t ∈ interval → middleTubeOverlap (range S) d W z Φ →
      d z = S (Γ (time t)) → nonzeroTubeInwardJet Φ (fun σ => H (t - σ, σ))) ∧
    (∀ (d : ℂ → X) (W : Set ℂ) (z : ℂ)
      (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞) (t : ℝ),
      t ∈ interval → middleTubeOverlap (g '' closedBall (0 : ℂ) R) d W z Φ →
      d z = g (Δ (time t)) → nonzeroTubeInwardJet Φ (fun σ => H (σ, t - σ)))


end Poincare4D.ActualNativeWhitneyCornerTubeInwardJet
#print axioms Poincare4D.ActualNativeWhitneyCornerTubeInwardJet.nativeWhitneyProjectedInwardJetTarget
#print axioms Poincare4D.ActualNativeWhitneyCornerTubeInwardJet.nativeWhitneyCornerTubeInwardJetTarget
