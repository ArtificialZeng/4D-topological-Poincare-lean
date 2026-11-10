import IdealCompactAssemblyTarget
import IdealAssembly

set_option autoImplicit false
namespace Poincare4D.IdealWholeModel
open Poincare4D.IdealDesign

theorem idealCompactAssembly_holds : idealCompactAssemblyTarget := by
  intro hs P hP hn ρ ε κ W θ hρ hF hS Q _ π hπ X₂ _ α₂ hα₂ Y _ α₃ hα₃
  exact idealAssembly_holds P hP hn ρ ε κ W θ hρ hF hS π hπ α₂ hα₂ α₃ hα₃
    (hs P hP hn ρ ε κ W θ hρ hF hS π hπ α₂ hα₂)

end Poincare4D.IdealWholeModel
