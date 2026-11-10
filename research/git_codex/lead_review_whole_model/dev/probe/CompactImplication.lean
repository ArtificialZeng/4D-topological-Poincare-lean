import IdealCompactAssemblyTarget

set_option autoImplicit false
namespace Poincare4D.IdealWholeModel.Review
open Poincare4D.IdealDesign

-- Requested comparison only, not a proof of either frozen target.
theorem assembly_implies_compact : idealAssemblyTarget → idealCompactAssemblyTarget := by
  intro ha hs P hP hn ρ ε κ W θ hρ hF hS Q _ π hπ X₂ _ α₂ hα₂ Y _ α₃ hα₃
  exact ha P hP hn ρ ε κ W θ hρ hF hS π hπ α₂ hα₂ α₃ hα₃
    (hs P hP hn ρ ε κ W θ hρ hF hS π hπ α₂ hα₂)

#print axioms assembly_implies_compact
end Poincare4D.IdealWholeModel.Review
