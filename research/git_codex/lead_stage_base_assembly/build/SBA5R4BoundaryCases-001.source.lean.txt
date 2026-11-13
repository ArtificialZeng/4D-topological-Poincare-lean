import SBA5R4CanonicalBridge
import SBA5R4PhaseNormal
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SBA5.R4
open ParentCollarLead ThreeStageSmoothAtlas SmoothStageLead
open GlobalSelfPlumbing (Ambient)

def HasCommonBoundaryChart {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}
    (P : ParentCollarR2 sign k N) (τ : ℝ) (e : SBase.Chart sign) (x : SBase.Block sign) : Prop :=
  ∃ c : SBase.Chart sign, x ∈ c.source ∧ Compat (rawParentChart P τ) c ∧ Compat c e

def BoundaryLocalCaseTargetR4 : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (P : ParentCollarR2 sign k N),
    ParentJunctionCertified P → ∀ (τ : ℝ) (e : SBase.Chart sign), R2.A1Shape sign e →
    ∀ q : Ambient, q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε →
    q.1.im = 0 → P.η₀ ≤ q.1.re → q.1.re ≤ 1/2-P.η₀ →
    P.G q ∈ (rawParentChart P τ).source → P.G q ∈ e.source → HasCommonBoundaryChart P τ e (P.G q)

def BoundaryOutsideCaseTargetR4 : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (P : ParentCollarR2 sign k N),
    ParentJunctionCertified P → ∀ (τ : ℝ) (e : SBase.Chart sign), R2.A1Shape sign e →
    ∀ q : Ambient, q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε →
    q.1.im = 0 → (1/2 : ℝ) ≤ q.1.re → q.1.re ≤ 1 →
    P.G q ∈ (rawParentChart P τ).source → P.G q ∈ e.source → HasCommonBoundaryChart P τ e (P.G q)

def BoundaryConeCaseTargetR4 : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (P : ParentCollarR2 sign k N),
    ParentJunctionCertified P → ∀ (τ : ℝ) (e : SBase.Chart sign), R2.A1Shape sign e →
    ∀ (q : Ambient) (j : Bool), q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε →
    q.1.im = 0 → 0 ≤ jSide j * (q.1.re-jTau j) → jSide j * (q.1.re-jTau j) < P.η₀ →
    P.G q ∈ (rawParentChart P τ).source → P.G q ∈ e.source → HasCommonBoundaryChart P τ e (P.G q)
end Poincare4D.SBA5.R4
