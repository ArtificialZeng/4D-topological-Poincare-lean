import SphereProtectedWindowsLiteral

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSelectedSphereRelativeSelfCleaning
open Set Function Topology

theorem actual_sphere_protected_windows : sphereProtectedWindowsTarget := by
  intro A X ι _ _ _ _ _ S hS N hN hInj p hp iUnit
  have hG : IsOpen (S ⁻¹' N) := hN.preimage hS
  have hRange : IsCompact (range p) := (finite_range p).isCompact
  obtain ⟨V, hV, hpV, hKN⟩ := hRange.exists_isOpen_closure_subset
    (hG.mem_nhdsSet.mpr (by rintro x ⟨i, rfl⟩; exact hp i))
  have hUnit : p iUnit ∈ V := hpV (mem_range_self iUnit)
  obtain ⟨W, hW, hUnitW, hPV⟩ :=
    (isCompact_singleton : IsCompact ({p iUnit} : Set A)).exists_isOpen_closure_subset
      (hV.mem_nhdsSet.mpr (singleton_subset_iff.mpr hUnit))
  have hUnique : ∀ x ∈ closure V, ∀ y, S x = S y → x = y := by
    intro x hx y hxy
    have hxG := hKN hx
    have hyG : y ∈ S ⁻¹' N := by
      change S y ∈ N
      rw [← hxy]
      exact hxG
    exact hInj hxG hyG hxy
  refine ⟨V, closure V, closure W, hV, isClosed_closure.isCompact,
    isClosed_closure.isCompact, (fun i => hpV (mem_range_self i)), rfl, hKN, ?_, hPV,
    hUnique, ?_⟩
  · exact (interior_maximal subset_closure hW) (hUnitW (mem_singleton _))
  · apply disjoint_left.mpr
    intro q hqV hqP
    obtain ⟨x, hxV, hxq⟩ := hqV
    obtain ⟨y, hyP, hyq⟩ := hqP
    have hyV := hPV hyP
    have hyx := hUnique y (subset_closure hyV) x (hyq.trans hxq.symm)
    exact hxV (hyx ▸ hyV)

theorem actual_sphere_protected_windows_literal : sphereProtectedWindowsLiteralTarget :=
  sphereProtectedWindows_exact.mp actual_sphere_protected_windows

end Poincare4D.ActualSelectedSphereRelativeSelfCleaning
#print axioms Poincare4D.ActualSelectedSphereRelativeSelfCleaning.actual_sphere_protected_windows
#print axioms Poincare4D.ActualSelectedSphereRelativeSelfCleaning.actual_sphere_protected_windows_literal
