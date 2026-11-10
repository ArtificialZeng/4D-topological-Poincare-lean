import ReviewInduction
import OriginalAccumulatedCapFingerStepLiteral
import OriginalAccumulatedCapFingerIterationTarget

noncomputable section
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology
namespace Poincare4D.CapStepReview
open ActualOriginalAccumulatedCapFingerStep
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open DifferentialGeometry.Topology (CellBoundary)

def mixed {X : Type} (R : ℝ) (s : CapFingerState X) : Set (ℂ × ℂ) :=
  {q | q.1 ∈ interior complexLens ∧ q.2 ∈ closedBall (0 : ℂ) R ∧ s.β q.1 = s.f q.2}

-- This is the exact output-to-next-input implication, without constructing a finger.
theorem reentry {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (Fw : (ℂ → X) → Prop) (g β₀ d : ℂ → X) (R : ℝ)
    (S : CellBoundary 3 → X) (Qt : Set X) (s s' : CapFingerState X)
    (p y e c : ℂ)
    (h : capFingerStateRead X Fw g β₀ d R S Qt s' ∧
      capFingerStepRead X g R S Qt s s' p y e c ∧
      (mixed R s').ncard + 1 = (mixed R s).ncard) :
    capFingerStateRead X Fw g β₀ d R S Qt s' := h.1

theorem finite_and_ledger {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (Fw : (ℂ → X) → Prop) (g β₀ d : ℂ → X) (R : ℝ)
    (S : CellBoundary 3 → X) (Qt : Set X) (s : CapFingerState X)
    (hh : capFingerHistoryRead X g β₀ R S)
    (hs : capFingerStateRead X Fw g β₀ d R S Qt s) :
    let M₀ := {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧
      q.2 ∈ closedBall (0 : ℂ) R ∧ β₀ q.1 = g q.2}
    (mixed R s).Finite ∧ s.Removed ⊆ M₀ ∧ mixed R s = M₀ \ s.Removed := by
  rcases hs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hsub,_,hledger,_⟩
  have hfin := hh.2.2.1
  refine ⟨?_,hsub,hledger⟩
  change {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧
    q.2 ∈ closedBall (0 : ℂ) R ∧ s.β q.1 = s.f q.2}.Finite
  rw [hledger]
  exact hfin.subset Set.sdiff_subset

theorem literal_exact : originalAccumulatedCapFingerStepTarget ↔
    originalAccumulatedCapFingerStepFullLiteralTarget := Iff.rfl

def initialState {X : Type} (g β₀ : ℂ → X) (O : Set ℂ) : CapFingerState X :=
  ⟨β₀,g,O,∅,∅,∅,∅⟩

-- Relative consistency/initialization reduction, not existence of baseline geometry.
theorem initial_state {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (Fw : (ℂ → X) → Prop) (g β₀ d : ℂ → X) (R : ℝ)
    (S : CellBoundary 3 → X) (Qt : Set X) (O : Set ℂ)
    (hFw : Fw g) (hO : IsOpen O) (hOC : IsCompact (closure O))
    (hOI : closure O ⊆ interior complexLens) (hOff : EqOn β₀ d (closure O)ᶜ)
    (hSm : ContMDiff IPlane JFour ∞ β₀)
    (hRank : ∀ z ∈ complexLens, Injective (mfderiv IPlane JFour β₀ z))
    (hInt : ∀ z ∈ complexLens, JFour.IsInteriorPoint (β₀ z)) :
    capFingerStateRead X Fw g β₀ d R S Qt (initialState g β₀ O) := by
  simp [initialState,capFingerStateRead,hFw,hO,hOC,hOI,hOff,hSm]
  exact ⟨hRank,hInt⟩

theorem strict_decrease {X : Type} (R : ℝ) (s s' : CapFingerState X)
    (h : (mixed R s').ncard + 1 = (mixed R s).ncard) :
    (mixed R s').ncard < (mixed R s).ncard := by omega

#print axioms initial_state
#print axioms strict_decrease
#print axioms reentry
#print axioms finite_and_ledger
#print axioms literal_exact
end Poincare4D.CapStepReview
