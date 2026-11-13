import RevPCPlug
import RevPCProfile
import RevPCCore
/-! Reviewer audit: axioms of the review checks, and the plug/profile statements at their types. -/
open Poincare4D
#print axioms RevPC.seamCollar_of_plug
#print axioms RevPC.exists_profile
#print axioms RevPC.modelR_not_inj
#print axioms RevPC.modelRorig_differs
#print axioms RevPC.collarRealR_core
#print axioms RevPC.jPolarR_core
example : ∀ δ ε : ℝ, 0 < ε → ∃ lam : ℝ → ℝ, ParentCollarLead.IsProfile lam δ (1 / 4) ε := RevPC.exists_profile
