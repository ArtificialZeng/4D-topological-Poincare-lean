import CapPairingIncidence
import PairedSourceLedgerMain
import Mathlib.Data.Fintype.EquivFin

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCapFiniteEnumeration
open Set Function Topology DifferentialGeometry.Topology
open ActualCompressionCapPairing

/-- Enumerate the complete actual sphere-source hit set in exact reflected pairs.
Finite lower source hits are explicit geometry; no input enumeration is assumed. -/
def capFiniteEnumerationTarget : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (S : CellBoundary 3 → X) (F : Y → X) (ε : ℝ) (p0 : CellBoundary 3),
    0 < ε → ε < 1/4 → p0 ∉ lowerCore ε ∪ upperCore ε →
    (∀ q, q ∈ lowerCore ε ∪ upperCore ε → S (capReflect q) = S q) →
    (∀ q, q ∉ lowerCore ε ∪ upperCore ε → (S q ∈ range F ↔ q = p0)) →
    {q | q ∈ lowerCore ε ∧ S q ∈ range F}.Finite →
    ∃ (n : ℕ) (e : Fin n ⊕ Fin n → CellBoundary 3),
      Injective e ∧
      (∀ i, e (Sum.inl i) ∈ lowerCore ε) ∧
      (∀ i, e (Sum.inr i) = capReflect (e (Sum.inl i))) ∧
      (∀ i, S (e (Sum.inr i)) = S (e (Sum.inl i))) ∧
      p0 ∉ range e ∧ S ⁻¹' (range F) = insert p0 (range e)

/-- The actual cap coordinate is injective on the lower hemisphere, and hence
finite hits of the same disk map imply finite actual lower-cap source hits. -/
def capDiskFinitenessTarget : Prop :=
  InjOn CompressionSphere.capCoord {q : CellBoundary 3 | CompressionSphere.sh q ≤ -1/2} ∧
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (S : CellBoundary 3 → X) (F : Y → X) (d : ℂ → X) (ε : ℝ),
    (∀ q ∈ lowerCore ε, S q = d (CompressionSphere.capCoord q)) →
    {z : ℂ | ‖z‖ ≤ 1-ε/2 ∧ d z ∈ range F}.Finite →
    {q | q ∈ lowerCore ε ∧ S q ∈ range F}.Finite

/-- Literal bridge from finite same-disk source hits to the exact original
sphere-source ledger. Neither finite lower hits nor an enumeration is input. -/
def capDiskEnumerationTarget : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (S : CellBoundary 3 → X) (F : Y → X) (d : ℂ → X) (ε : ℝ) (p0 : CellBoundary 3),
    0 < ε → ε < 1/4 → p0 ∉ lowerCore ε ∪ upperCore ε →
    (∀ q, q ∈ lowerCore ε ∪ upperCore ε → S (capReflect q) = S q) →
    (∀ q, q ∉ lowerCore ε ∪ upperCore ε → (S q ∈ range F ↔ q = p0)) →
    (∀ q ∈ lowerCore ε, S q = d (CompressionSphere.capCoord q)) →
    {z : ℂ | ‖z‖ ≤ 1-ε/2 ∧ d z ∈ range F}.Finite →
    ∃ (n : ℕ) (e : Fin n ⊕ Fin n → CellBoundary 3),
      Injective e ∧
      (∀ i, e (Sum.inl i) ∈ lowerCore ε) ∧
      (∀ i, e (Sum.inr i) = capReflect (e (Sum.inl i))) ∧
      (∀ i, S (e (Sum.inr i)) = S (e (Sum.inl i))) ∧
      p0 ∉ range e ∧ S ⁻¹' (range F) = insert p0 (range e)

end Poincare4D.ActualCapFiniteEnumeration
#print Poincare4D.ActualCapFiniteEnumeration.capFiniteEnumerationTarget
#print Poincare4D.ActualCapFiniteEnumeration.capDiskFinitenessTarget
#print Poincare4D.ActualCapFiniteEnumeration.capDiskEnumerationTarget
