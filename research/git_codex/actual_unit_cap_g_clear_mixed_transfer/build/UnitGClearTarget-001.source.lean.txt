import UnitBoundaryPolarMain
import UnitCapInsertionMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapGClearMixedTransfer
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Construct an actual smaller clear room from the original compact opposing
image. No existing arbitrary E/L is modified to force avoidance. -/
def unitGClearRoomTarget : Prop :=
  ∀ (cap g : ℂ → X) (C : Set ℂ),
    IsCompact C → ContinuousOn g C →
    ∀ (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
      (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X),
      0<a → IsOpen U → cap (theta0 : ℂ)∈U →
      cap (theta0 : ℂ)∉g '' C →
      ((theta0 : ℂ),beta)∈c.source →
      (∀ z : ℂ,|‖z‖-1|<a → cap z=c (z,beta)) →
      ∃ O : Set X,IsOpen O ∧ O⊆U ∧ cap (theta0 : ℂ)∈O ∧
        Disjoint O (g '' C) ∧ Nonempty (PolarRoom cap c theta0 beta a O)

/-- SAME supplied L in a genuinely clear room: true mixed source relation
and actual equality germs, without a modified-incidence success input. -/
def unitGClearMixedTransferTarget : Prop :=
  ∀ (cap g : ℂ → X) (C : Set ℂ)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (O : Set X)
    (E : PolarRoom cap c theta0 beta a O) (m : ℤ) (caller : ℝ)
    (L : UnitCapIntegerInsertionData E m caller),
    Disjoint O (g '' C) →
      (∀ x∈closedBall (0 : ℂ) 1,∀ y∈C,
        L.capNew x=g y ↔ cap x=g y) ∧
      (∀ x∈closedBall (0 : ℂ) 1,
        (cap x∈g '' C ∨ L.capNew x∈g '' C) → L.capNew=ᶠ[𝓝 x] cap)
end Poincare4D.ActualUnitCapGClearMixedTransfer
#print axioms Poincare4D.ActualUnitCapGClearMixedTransfer.unitGClearRoomTarget
#print axioms Poincare4D.ActualUnitCapGClearMixedTransfer.unitGClearMixedTransferTarget
