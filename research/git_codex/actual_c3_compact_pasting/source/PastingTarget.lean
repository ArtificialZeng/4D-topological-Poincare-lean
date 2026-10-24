import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval

/-! Exact gluing obligation. Closed K suffices; the actual consumer supplies a
compact supported set. No separation assumption is imposed on the target. -/
noncomputable section
set_option autoImplicit false
universe u v
namespace Poincare4D.ActualC3CompactPasting
open Set Topology unitInterval

def compactPastingTarget : Prop :=
  ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (U K : Set X) (h : I × U → Y),
    Continuous f → IsOpen U → IsClosed K → K ⊆ U → Continuous h →
    (∀ x : U, h (0,x) = f x) →
    (∀ (s : I) (x : U), (x:X) ∉ K → h (s,x) = f x) →
    ∃ G : I × X → Y, Continuous G ∧
      (∀ (s : I) (x : U), G (s,(x:X)) = h (s,x)) ∧
      (∀ (s : I) (x : X), x ∉ K → G (s,x) = f x) ∧
      (∀ x : X, G (0,x) = f x)

/-- Both the local domain and the closed support can be nonempty. -/
theorem geometric_input_witness :
    IsOpen (univ : Set ℝ) ∧ IsClosed (Icc (-1:ℝ) 1) ∧
    Icc (-1:ℝ) 1 ⊆ (univ : Set ℝ) ∧ (0:ℝ) ∈ Icc (-1:ℝ) 1 :=
  ⟨isOpen_univ, isClosed_Icc, subset_univ _, ⟨by norm_num, by norm_num⟩⟩

end Poincare4D.ActualC3CompactPasting
#print Poincare4D.ActualC3CompactPasting.compactPastingTarget
