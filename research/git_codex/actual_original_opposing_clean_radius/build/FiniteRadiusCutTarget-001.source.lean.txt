import OriginalOpposingTripleForget
import Mathlib.Order.Interval.Set.Infinite

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalOpposingCleanRadius
open Set Function Filter Metric Topology

/-- Actual new source circle is clean against the WHOLE old source set.
The old source and every original field remain unchanged. -/
def CutBoundaryClean {X : Type} (g : ℂ → X) (r : ℝ) (K : Set ℂ) : Prop :=
  ∀ x∈sphere (0:ℂ) r, ∀ y∈K, g x=g y → x=y

/-- Finite mixed source norms must be retained below the new cut; finitely
many self-source norms must be avoided. No successful radius is an input. -/
def finiteRadiusSelectionTarget : Prop :=
  ∀ (b R : ℝ) (A B : Set ℝ), b<R → A.Finite → B.Finite →
    (∀ x∈A,x<R) → ∃ r∈Ioo b R, (∀ x∈A,x<r) ∧ r∉B

end Poincare4D.ActualOriginalOpposingCleanRadius
#print axioms Poincare4D.ActualOriginalOpposingCleanRadius.finiteRadiusSelectionTarget
