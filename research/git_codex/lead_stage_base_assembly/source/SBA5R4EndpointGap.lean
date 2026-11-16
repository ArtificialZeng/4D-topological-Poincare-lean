import SBA5R4LocalStrict
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SBA5.R4
open ParentCollarLead SmoothStageLead
open GlobalSelfPlumbing (Ambient)

def LocalEndpointTargetR4 : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (P : ParentCollarR2 sign k N),
    ParentJunctionCertified P → ∀ (τ : ℝ) (e : SBase.Chart sign), R2.A1Shape sign e →
    ∀ q : Ambient, q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε →
    q.1.im = 0 → (q.1.re = P.η₀ ∨ q.1.re = 1/2-P.η₀) →
    P.G q ∈ (rawParentChart P τ).source → P.G q ∈ e.source → HasCommonBoundaryChart P τ e (P.G q)
end Poincare4D.SBA5.R4
