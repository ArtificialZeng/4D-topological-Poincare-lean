import H2FStatementsR3
import B2CProductSeedR2

set_option autoImplicit false
open Set
namespace Poincare4D.H2F
open B2S

/-- VACUOUS as a source of B3 geometry. This native cylinder has an empty
side, whereas the actual rounded input requires a side resident. -/
theorem isEmpty_rounded_productInput_for_B3_R3 : IsEmpty (RoundedInput productTriadR2) :=
  ⟨fun A => by simpa [productTriadR2] using A.side_nonempty⟩

end Poincare4D.H2F
