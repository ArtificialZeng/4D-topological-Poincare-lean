import CapBoundaryTrace

noncomputable section
set_option autoImplicit false

namespace Poincare4D.CorrectedCapBoundary

open GlobalSelfPlumbing (Plane normalRadius)
open CassonDesignRealization.ArbitraryFinite (CompactHandle)
open CassonDesignRealization.ArbitraryTree (cap)

theorem cap_boundary (n : Nat) (sign : Fin n → Bool) (k : Fin n) (q : Nat) (x : CompactHandle q) :
    (‖((cap sign k q x).1 : Plane)‖ = FiniteKinkPorts.outerRadius n ∨
      ‖((cap sign k q x).2 : Plane)‖ = normalRadius) ↔ ‖(x.2 : Plane)‖ = normalRadius := by
  have h := Poincare4D.ActualBoundaryTrace.cap_mem_boundary_iff sign k q x
  have hrange : x ∈ Set.range (Poincare4D.ActualSignedRamifiedDesignBridge.cofaceParam q) ↔
      ‖(x.2 : Plane)‖ = normalRadius := by
    constructor
    · rintro ⟨a, rfl⟩
      exact Poincare4D.ActualMultiChildFramed.cofaceParam_normal q a
    · exact Poincare4D.ActualBoundaryTrace.mem_range_cofaceParam_of_normal x
  simpa [Poincare4D.ActualSignedRamifiedDesignBridge.boundarySet] using h.trans hrange

end Poincare4D.CorrectedCapBoundary
