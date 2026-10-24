import CapEnumerationCore
import CapLedgerConsumerTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCapFiniteEnumeration
open Set Function Topology DifferentialGeometry.Topology
open ActualCompressionCapPairing
open CoreReembedding.FiniteWhitneyCancellation CoreReembedding.SingularWhitneyMove
open CoreReembedding.GeometricDualMeridian
open ActualFiniteProtectedSourceNeighborhoods

/-- Actual consumer: internally derived sphere-source enumeration supplies the
existing paired-source ledger. Remaining geometric patch data stay explicit. -/
theorem capDiskLedgerConsumerTarget_holds : capDiskLedgerConsumerTarget := by
  intro X Y _ _ Smap F d ε p0 hε hεsmall hp0 hS hnoncap hcap hfinite
  obtain ⟨n,e,he,hl,hr,hs,hp,henum⟩ := capDiskEnumerationTarget_holds
    X Y Smap F d ε p0 hε hεsmall hp0 hS hnoncap hcap hfinite
  refine ⟨n,e,he,hl,hr,hs,hp,henum,?_⟩
  exact ActualPairedSourceIntersectionLedger.pairedSourceIntersectionLedgerTarget_holds
    (range F) Smap e he p0 hp henum

/-- Literal raw source-enumeration consumer; only disk-hit finiteness is input. -/
theorem capDiskEnumeration_raw :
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
      p0 ∉ range e ∧ S ⁻¹' (range F) = insert p0 (range e) := capDiskEnumerationTarget_holds

/-- Literal downstream source-ledger consumer; all original patch obligations
remain visible and the sphere, opposing map and retained point remain fixed. -/
theorem capDiskLedgerConsumer_raw :
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (Smap : C(CellBoundary 3,X)) (F : Y → X) (d : ℂ → X) (ε : ℝ) (p0 : CellBoundary 3),
    0 < ε → ε < 1/4 → p0 ∉ lowerCore ε ∪ upperCore ε →
    (∀ q, q ∈ lowerCore ε ∪ upperCore ε → Smap (capReflect q) = Smap q) →
    (∀ q, q ∉ lowerCore ε ∪ upperCore ε → (Smap q ∈ range F ↔ q = p0)) →
    (∀ q ∈ lowerCore ε, Smap q = d (CompressionSphere.capCoord q)) →
    {z : ℂ | ‖z‖ ≤ 1-ε/2 ∧ d z ∈ range F}.Finite →
    ∃ (n : ℕ) (e : Fin n ⊕ Fin n → CellBoundary 3),
      Injective e ∧
      (∀ i, e (Sum.inl i) ∈ lowerCore ε) ∧
      (∀ i, e (Sum.inr i) = capReflect (e (Sum.inl i))) ∧
      (∀ i, Smap (e (Sum.inr i)) = Smap (e (Sum.inl i))) ∧
      p0 ∉ range e ∧ Smap ⁻¹' (range F) = insert p0 (range e) ∧
  ∀ (γ : (Fin n) → ℝ → (CellBoundary 3))
    (_hzero : ∀ i, γ i 0 = e (Sum.inl i)) (_hone : ∀ i, γ i 1 = e (Sum.inr i))
    (b : (Fin n) → OpenPartialHomeomorph (CellBoundary 3) ℂ)
    (_hclock : ∀ i t, t ∈ Icc (-1:ℝ) 1 →
      (t:ℂ) ∈ (b i).target ∧ (b i).symm (t:ℂ) = γ i ((t+1)/2))
    (patchData : (Fin n) → BoundaryData (range F) Smap)
    (_hpatch : ∀ i (y : Patch (patchData i).η),
      (patchData i).patch y = (b i).symm (⟨y.val 0,y.val 2⟩:ℂ))
    (_hdisj : Pairwise (fun i j => Disjoint (range (patchData i).patch) (range (patchData j).patch)))
    (A : Set (CellBoundary 3)) (_hpA : p0 ∈ A)
    (_hprotected : ∀ x ∈ A, ∀ i, x ∉ range (patchData i).patch),
    (∀ i, sourceArc (b i) ⊆ range (patchData i).patch) ∧
    (∀ i, e (Sum.inl i) ∈ range (patchData i).patch ∧ e (Sum.inr i) ∈ range (patchData i).patch) ∧
    (∀ x, ((∀ i, x ∉ range (patchData i).patch) ∧ Smap x ∈ (range F)) ↔ x = p0) ∧
    ∃ (g : C((CellBoundary 3),X)) (H : Smap.HomotopyRel g A) (G : C(ℝ × (CellBoundary 3),X)),
      (∀ t x, G (t,x) = H (projIcc 0 1 zero_le_one t,x)) ∧
      (∀ t x, t ≤ 0 → G (t,x) = Smap x) ∧
      (∀ t x, 1 ≤ t → G (t,x) = g x) ∧
      (∀ t x, x ∈ A → G (t,x) = Smap x) ∧
      (∀ x, g x ∈ (range F) ↔ x = p0) ∧
      (∀ x, G (1,x) ∈ (range F) ↔ x = p0) ∧
      ∀ (a : ℝ) (ha : 0 < a) (σ : C(Disk a,(CellBoundary 3)))
        (_hσ : Injective σ) (_hcenter : σ (diskCenter ha) = p0)
        (_hσA : range σ ⊆ A)
        (c : OpenPartialHomeomorph (ℂ × ℂ) X),
        (∀ w, Smap (σ w) = c (0,(w:ℂ))) →
        (∀ t w, G (t,σ w) = c (0,(w:ℂ))) ∧
        (∀ w, g (σ w) = c (0,(w:ℂ))) := capDiskLedgerConsumerTarget_holds

end Poincare4D.ActualCapFiniteEnumeration
#print axioms Poincare4D.ActualCapFiniteEnumeration.capDiskLedgerConsumerTarget_holds
#print axioms Poincare4D.ActualCapFiniteEnumeration.capDiskEnumeration_raw
#print axioms Poincare4D.ActualCapFiniteEnumeration.capDiskLedgerConsumer_raw
