import IdealHandleTargets

/-!
LEAD-CX-OB-ANNULAR: proposed application-specific replacement for the one MSP
use in the ideal handle reduction. Statements only, pending independent review.
No approximation or restriction theorem is asserted by this module.
-/
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set
open Poincare4D.IdealDesign
open Poincare4D.IdealWholeModel
open Poincare4D.BingShrinking.Whitehead (Ambient)

/-- Source-majorant approximation of the fixed ideal Ambient quotient on its
annular domain, relative to the exterior of the fixed spatial core. Step 3
remains explicit. There is no general manifold/open-set restriction premise. -/
def annularMajorantTarget : Prop :=
  idealStepThreeTarget →
  ∀ (P : List Bool → Set (List Step))
    (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    AdmissibleDesign P θ →
    ∀ {Z : Type} [MetricSpace Z] (qa : Ambient → Z),
      IsAmbientMinusQuotient P θ qa →
      MajorantNearHomeomorphismRel
        (imageRestriction qa annularDomain)
        (Subtype.val ⁻¹' coreUᶜ)

end Poincare4D.IdealHandleModel
