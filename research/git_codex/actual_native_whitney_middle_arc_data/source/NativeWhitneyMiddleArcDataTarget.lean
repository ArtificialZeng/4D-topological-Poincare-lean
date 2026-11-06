import NativeWhitneyMiddleEdgeRoomsTarget
import NativeWhitneyCornerTubeInwardJetTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyMiddleArcData
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel middleTubeOverlap)
open ActualNativeWhitneyMiddleEdgeRooms (middleEdgeRoomsProperty sphereDoubleImages)
open ActualImmersionSelfPairs (doublePointImages)

/-- Exact data on one unchanged physical middle edge in the actual selected chart. -/
def nativeMiddleArcChartProperty {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (W : Set ℂ) (U sheet : Set X) (ρ l u : ℝ) (d : ℂ → X)
    (γ : ℝ → ℂ) (A : ℝ → X) : Prop :=
  0 < ρ ∧ IsOpen W ∧ Φ.source = W ×ˢ ball (0 : ℂ) ρ ∧ Φ.target ⊆ U ∧
  (∀ z ∈ Φ.source, Φ z ∈ sheet ↔ z.2 = 0) ∧
  ContDiffOn ℝ ∞ γ (Ioo l u) ∧ InjOn γ (Ioo l u) ∧
  (∀ t ∈ Ioo l u, fderiv ℝ γ t (1 : ℝ) ≠ 0) ∧
  ∀ t ∈ Ioo l u, γ t ∈ W ∧ Φ (γ t,0) = A t ∧ Φ.symm (A t) = (γ t,0) ∧
    d (γ t) = A t ∧ middleTubeOverlap sheet d W (γ t) Φ

def nativeWhitneyMiddleArcDataTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R δ : ℝ)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ),
    0 < R → 0 < δ → δ < 1 / 2 →
    ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    (∀ z, Injective (mfderiv SphereModel JFour S z)) →
    (∀ z, JFour.IsInteriorPoint (S z)) →
    (∀ z ∈ closedBall (0 : ℂ) R, Injective (mfderiv IPlane JFour g z)) →
    (∀ z ∈ closedBall (0 : ℂ) R, JFour.IsInteriorPoint (g z)) →
    Continuous Γ → Continuous Δ → Injective Γ → Injective Δ →
    ContMDiff 𝓘(ℝ,ℝ) JFour ∞ (S ∘ Γ) → ContMDiff 𝓘(ℝ,ℝ) JFour ∞ (g ∘ Δ) →
    (∀ t ∈ Icc (0 : ℝ) 1, Δ t ∈ ball (0 : ℂ) R) →
    (∀ t ∈ Icc (0 : ℝ) 1,
      mfderiv 𝓘(ℝ,ℝ) JFour (S ∘ Γ) t (1 : ℝ) ≠ 0 ∧
      mfderiv 𝓘(ℝ,ℝ) JFour (g ∘ Δ) t (1 : ℝ) ≠ 0) →
    middleEdgeRoomsProperty S g R δ Γ Δ →
    let K := Icc δ (1 - δ)
    ∃ U V : Set X,
      IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      (S ∘ Γ) '' K ⊆ U ∧ (g ∘ Δ) '' K ⊆ V ∧
      Disjoint U (g '' closedBall (0 : ℂ) R ∪ sphereDoubleImages S) ∧
      Disjoint V (range S ∪ doublePointImages g (closedBall (0 : ℂ) R) ∪
        g '' sphere (0 : ℂ) R) ∧
      IsClosedEmbedding (U.restrictPreimage S) ∧
      IsClosedEmbedding (V.restrictPreimage (fun y : closedBall (0 : ℂ) R => g y.val)) ∧
      ∃ (e : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞)
        (ΦS ΦD : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
        (WS WD : Set ℂ) (ρS ρD l u : ℝ),
        e.source = {Γ 0}ᶜ ∧ e.target = univ ∧
        l < δ ∧ 1 - δ < u ∧ Ioo l u ⊆ Ioo (0 : ℝ) 1 ∧
        nativeMiddleArcChartProperty ΦS WS U (range S) ρS l u
          (S ∘ e.symm) (e ∘ Γ) (S ∘ Γ) ∧
        nativeMiddleArcChartProperty ΦD WD V (g '' closedBall (0 : ℂ) R) ρD l u
          g Δ (g ∘ Δ) ∧
        Disjoint ΦS.target ΦD.target

end Poincare4D.ActualNativeWhitneyMiddleArcData
#print axioms Poincare4D.ActualNativeWhitneyMiddleArcData.nativeWhitneyMiddleArcDataTarget
