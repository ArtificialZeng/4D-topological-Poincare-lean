import PCA2Width
import PCA2Formula

/-! A total periodic candidate. The fallback branches make no membership or collar claim.
They must be excluded on the parent domain before this can yield ParentCollarR2. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead
namespace PCA2
attribute [local instance] Classical.propDecidable
open Set ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius)
open DifferentialGeometry.Topology (loopCircle)

/-- Phase reduction leaves depth and the normal disk coordinate unchanged. -/
def phaseReduce (q : ℂ × ℂ) : ℂ × ℂ := (⟨Int.fract q.1.re, q.1.im⟩, q.2)

theorem phaseReduce_periodic (q : ℂ × ℂ) : phaseReduce (q.1 + 1, q.2) = phaseReduce q := by
  simp [phaseReduce, Int.fract_add_one]

/-- The actual attaching torus point on the closed disk. -/
def coreTorus {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (q : ℂ × ℂ)
    (hζ : ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k) : FiniteKinkPorts.OuterTorus N :=
  ((FiniteOuterCoordinates.circleCoordinate N).symm ((q.1.re : ℝ) : loopCircle),
    ⟨(normalRadius / ExplicitFiniteGeneratorTubes.radius sign k) • q.2, by
      have hδ := ExplicitFiniteGeneratorTubes.radius_pos sign k
      have hr : 0 < normalRadius := by norm_num [normalRadius]
      have hn : ‖(normalRadius / ExplicitFiniteGeneratorTubes.radius sign k) • q.2‖ ≤ normalRadius := by
        calc
          ‖(normalRadius / ExplicitFiniteGeneratorTubes.radius sign k) • q.2‖ =
              (normalRadius / ExplicitFiniteGeneratorTubes.radius sign k) * ‖q.2‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hδ)]
          _ ≤ (normalRadius / ExplicitFiniteGeneratorTubes.radius sign k) *
              ExplicitFiniteGeneratorTubes.radius sign k :=
            mul_le_mul_of_nonneg_left hζ (div_pos hr hδ).le
          _ = normalRadius := div_mul_cancel₀ _ hδ.ne'
      exact Metric.mem_closedBall_zero_iff.mpr hn⟩)

/-- A concrete point, used only to totalize the candidate outside proved domains. -/
def fallback {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ) : FiniteKinkPlumbing.Space sign :=
  CoreFramedTubeBridge.explicitAttachMap sign (fun _ => N) k
    (coreTorus sign k N (0, 0) (by simpa using (ExplicitFiniteGeneratorTubes.radius_pos sign k).le))

def localCandidate {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ)
    (lam : ℝ → ℝ) (q : ℂ × ℂ) : FiniteKinkPlumbing.Space sign :=
  if h : collarRealR (sign k) lam (toCollar q) ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius then
    FiniteKinkPlumbing.localInclusion sign k
      ((KinkyPlumbing.closedPlumbingHomeomorph (sign k) (by norm_num : normalRadius ≤ portRadius)).symm ⟨_, h⟩)
  else fallback sign k N

def coneCandidate {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ)
    (lam : ℝ → ℝ) (η : ℝ) (j : Bool) (q : ℂ × ℂ) : FiniteKinkPlumbing.Space sign :=
  if h : jDisk (sign k) (FiniteKinkPorts.center (k, j)) (jPolarR2 (sign k) j lam η q) ∈
      cReg ((k, j) : FiniteKinkPorts.Label n) then
    cdisk sign (k, j) ⟨_, h⟩
  else fallback sign k N

def outsideCandidate {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ)
    (q : ℂ × ℂ) : FiniteKinkPlumbing.Space sign :=
  if h : ∃ o : FiniteKinkPorts.Outside n, ((o.1 : ℂ), (o.2 : ℂ)) = parentCoord sign k q then
    FiniteKinkPlumbing.outsideInclusion sign (Classical.choose h)
  else fallback sign k N

/-- A raw piecewise candidate on a fundamental phase interval. -/
def rawCandidate {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ)
    (lam : ℝ → ℝ) (η : ℝ) (q : ℂ × ℂ) : FiniteKinkPlumbing.Space sign :=
  if hc : q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k then
    CoreFramedTubeBridge.explicitAttachMap sign (fun _ => N) k (coreTorus sign k N q hc.2)
  else if q.1.re < η then coneCandidate sign k N lam η false q
  else if q.1.re ≤ 1 / 2 - η then localCandidate sign k N lam q
  else if q.1.re < 1 / 2 then coneCandidate sign k N lam η true q
  else outsideCandidate sign k N q

/-- Periodic total candidate; no global injectivity, embedding or smoothness theorem is asserted. -/
def candidateG {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ)
    (lam : ℝ → ℝ) (η : ℝ) (q : ℂ × ℂ) : FiniteKinkPlumbing.Space sign :=
  rawCandidate sign k N lam η (phaseReduce q)

theorem candidate_periodic {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ)
    (lam : ℝ → ℝ) (η : ℝ) (q : ℂ × ℂ) :
    candidateG sign k N lam η (q.1 + 1, q.2) = candidateG sign k N lam η q := by
  unfold candidateG
  rw [phaseReduce_periodic]

/-- The total candidate already has the exact required attaching trace. -/
theorem candidate_trace {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ)
    (lam : ℝ → ℝ) (η : ℝ) (q : ℂ × ℂ) (h0 : q.1.im = 0)
    (hζ : ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k) :
    ∃ a : FiniteKinkPorts.OuterTorus N,
      a.1 = (FiniteOuterCoordinates.circleCoordinate N).symm ((q.1.re : ℝ) : loopCircle) ∧
      (a.2 : ℂ) = (normalRadius / ExplicitFiniteGeneratorTubes.radius sign k) • q.2 ∧
      candidateG sign k N lam η q = CoreFramedTubeBridge.explicitAttachMap sign (fun _ => N) k a := by
  refine ⟨coreTorus sign k N (phaseReduce q) hζ, ?_, rfl, ?_⟩
  · simp only [coreTorus, phaseReduce, AddCircle.coe_fract]
  · unfold candidateG rawCandidate
    rw [dif_pos ⟨h0, hζ⟩]

end PCA2
end Poincare4D.ParentCollarLead
