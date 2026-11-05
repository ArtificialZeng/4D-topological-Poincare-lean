import SphereMixedUniqueFiberLiteral

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSphereMixedProtectedNeighborhoods
open Set Function Metric
open DifferentialGeometry.Topology (CellBoundary)
open ActualExpandedSphereResidualLedger (expandedSphereHits)

/-- The complete source-pair equivalence, not merely an enumeration of images,
lets the opposite foot be held fixed to exclude all other source preimages. -/
theorem actual_sphere_mixed_unique_fiber : sphereMixedUniqueFiberTarget := by
  intro X ι S g R E hPhysical i
  constructor
  · intro p hp
    let z : expandedSphereHits S g R := ⟨(p, (E i).val.2), hp.trans (E i).property⟩
    obtain ⟨j, hj⟩ := E.surjective z
    have hij : j = i := hPhysical (by
      change S (E j).val.1 = S (E i).val.1
      rw [hj]
      exact hp)
    subst j
    exact (congrArg (fun a : expandedSphereHits S g R => a.val.1) hj).symm
  · intro y hy
    let z : expandedSphereHits S g R :=
      ⟨((E i).val.1, y), (E i).property.trans hy.symm⟩
    obtain ⟨j, hj⟩ := E.surjective z
    have hij : j = i := hPhysical (by
      change S (E j).val.1 = S (E i).val.1
      rw [hj])
    subst j
    exact (congrArg (fun a : expandedSphereHits S g R => a.val.2) hj).symm

theorem actual_sphere_mixed_unique_fiber_literal : sphereMixedUniqueFiberLiteralTarget :=
  sphereMixedUniqueFiber_exact.mp actual_sphere_mixed_unique_fiber

end Poincare4D.ActualSphereMixedProtectedNeighborhoods
#print axioms Poincare4D.ActualSphereMixedProtectedNeighborhoods.actual_sphere_mixed_unique_fiber
#print axioms Poincare4D.ActualSphereMixedProtectedNeighborhoods.actual_sphere_mixed_unique_fiber_literal
