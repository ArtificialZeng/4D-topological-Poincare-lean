import SphereMixedProtectedLiteral
import CompactFiniteProtectedCore
import SphereLocalInjectionCore
import SphereMixedUniqueFiberCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSphereMixedProtectedNeighborhoods
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)

/-- All local injectivity and unique-fibre inputs to the compact protection
lemma are discharged from the actual native immersion and full mixed ledger. -/
theorem actual_sphere_mixed_protected : sphereMixedProtectedTarget := by
  intro X ι _ _ _ _ _ S hS hRank g hg R hgRank hgInterior E hPhysical O hO hpO
  let p : ι → CellBoundary 3 := fun i => (E i).val.1
  let q : ι → ℂ := fun i => (E i).val.2
  have hUnique := actual_sphere_mixed_unique_fiber X ι S g R E hPhysical
  have hLocalS : ∀ i, ∃ U : Set (CellBoundary 3), IsOpen U ∧ p i ∈ U ∧
      InjOn S ((univ : Set (CellBoundary 3)) ∩ U) := by
    intro i
    obtain ⟨U, hU, hpU, hInj⟩ := actual_sphere_local_injection X S hS (p i) (hRank (p i))
    exact ⟨U, hU, hpU, hInj.mono inter_subset_right⟩
  obtain ⟨NS, hNS, hpNS, hNSO, _hSepS, hInjS⟩ :=
    actual_compact_finite_protected (CellBoundary 3) X ι S hS.continuous univ
      isCompact_univ p (fun _ => mem_univ _) hPhysical
      (fun i x _ hx => (hUnique i).1 x hx) hLocalS O hO hpO
  have hPhysicalG : Injective (fun i => g (q i)) := by
    intro i j hij
    apply hPhysical
    change S (E i).val.1 = S (E j).val.1
    rw [(E i).property, (E j).property]
    exact hij
  have hFiberG : ∀ i y, y ∈ closedBall (0:ℂ) R → g y = g (q i) → y = q i := by
    intro i y hy heq
    exact congrArg Subtype.val ((hUnique i).2 ⟨y, hy⟩ heq)
  have hLocalG : ∀ i, ∃ U : Set ℂ, IsOpen U ∧ q i ∈ U ∧
      InjOn g (closedBall (0:ℂ) R ∩ U) := by
    intro i
    obtain ⟨U, hU, hqU, hInj⟩ :=
      ActualImmersionSelfPairs.exists_open_injOn_of_native_rank g hg (q i)
        (hgRank (q i) (E i).val.2.property) (hgInterior (q i) (E i).val.2.property)
    exact ⟨U, hU, hqU, hInj.mono inter_subset_right⟩
  have hqNS : ∀ i, g (q i) ∈ NS i := by
    intro i
    change g ((E i).val.2:ℂ) ∈ NS i
    rw [← (E i).property]
    exact hpNS i
  obtain ⟨N, hN, hqN, hNNS, hSep, hInjG⟩ :=
    actual_compact_finite_protected ℂ X ι g hg.continuous (closedBall (0:ℂ) R)
      (isCompact_closedBall (0:ℂ) R) q (fun i => (E i).val.2.property) hPhysicalG
      hFiberG hLocalG NS hNS hqNS
  have hUnion : (⋃ i, N i) ⊆ ⋃ i, NS i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, hNNS i hi⟩
  refine ⟨N, hN, ?_, fun i => (hNNS i).trans (hNSO i), hSep, ?_, hInjG⟩
  · intro i
    rw [(E i).property]
    exact hqN i
  · intro x hx y hy hxy
    exact hInjS ⟨mem_univ x, hUnion hx⟩ ⟨mem_univ y, hUnion hy⟩ hxy

theorem actual_sphere_mixed_protected_literal : sphereMixedProtectedLiteralTarget :=
  sphereMixedProtected_exact.mp actual_sphere_mixed_protected

end Poincare4D.ActualSphereMixedProtectedNeighborhoods
#print axioms Poincare4D.ActualSphereMixedProtectedNeighborhoods.actual_sphere_mixed_protected
#print axioms Poincare4D.ActualSphereMixedProtectedNeighborhoods.actual_sphere_mixed_protected_literal
