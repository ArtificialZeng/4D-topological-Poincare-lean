import ClosedSeamHalfspaceTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualClosedSeamHalfspaceNext
open Set Metric Topology Function
open scoped ContDiff
open GlobalSelfPlumbing (Plane normalRadius portRadius Ambient Torus LocalPatch localPorts)
open ActualFiniteOutsideSheetPS (E H raw)

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : closedSeamHalfspaceTarget) :
    -- root's sheet map `physical 0 false` is literally the seam pair (reused, not re-derived)
    (∀ (c : ℝ) (x : E), seamPair c x = ActualFiniteOutsideSheetPS.physical 0 false c x) ∧
    -- (1) D is open in H; the literal chart into the closed-normal seam source is an open embedding
    IsOpen domain ∧
    (∀ c : ℝ, IsOpenEmbedding (chartPoint c) ∧
      ∀ d : domain, ((chartPoint c d : ActualClosedNormalSeamNext.ClosedSource) : Ambient) = seamPair c (raw d.val)) ∧
    -- (2) every finite sign/label/phase: open embedding into the SAME quotient, boundary iff h = 0
    (∀ (n : ℕ) (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) (c : ℝ),
      IsOpenEmbedding (halfspaceChart sign a c) ∧
      ∀ d : domain, halfspaceChart sign a c d ∈ FiniteKinkBoundary.boundarySet sign ↔ d.val.1.val = 0) ∧
    -- (3) EVERY original port with rim normal is hit at height = angle = 0, with its original z and w
    (∀ (n : ℕ) (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) (p : Torus),
      ‖(p.2 : ℂ)‖ = normalRadius → ∃ (c : ℝ) (d : domain),
        d.val.1.val = 0 ∧ d.val.2.1 = 0 ∧ zOf d.val = (p.1 : ℂ) ∧ wOf c d.val = (p.2 : ℂ) ∧
        halfspaceChart sign a c d = FiniteKinkPlumbing.localInclusion sign a.1 (localPorts (sign a.1) (a.2, p)) ∧
        halfspaceChart sign a c d = FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkPorts.outsidePort ⟨a, p⟩)) ∧
    -- (4) exact physical readouts on the whole closed low/high pieces; smooth global branches, injective
    --     derivative at EVERY chart point (h = 0 included)
    (∀ (n : ℕ) (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) (c : ℝ),
      (∀ d : domain, ‖zOf d.val‖ ≤ portRadius → ∃ q : LocalPatch (sign a.1),
        halfspaceChart sign a c d = FiniteKinkPlumbing.localInclusion sign a.1 q ∧
        KinkyPlumbing.closedRealization (sign a.1) (by norm_num : normalRadius ≤ portRadius) q =
          lowPhysical sign a c (raw d.val)) ∧
      (∀ d : domain, portRadius ≤ ‖zOf d.val‖ → ∃ r : FiniteKinkPorts.Outside n,
        halfspaceChart sign a c d = FiniteKinkPlumbing.outsideInclusion sign r ∧
        ((r.1 : ℂ), (r.2 : ℂ)) = highPhysical a c (raw d.val)) ∧
      ContDiff ℝ ∞ (lowPhysical sign a c) ∧ ContDiff ℝ ∞ (highPhysical a c) ∧
      (∀ d : domain, Injective (fderiv ℝ (lowPhysical sign a c) (raw d.val)) ∧
        Injective (fderiv ℝ (highPhysical a c) (raw d.val)))) := h

end Poincare4D.ActualClosedSeamHalfspaceNext

#print axioms Poincare4D.ActualClosedSeamHalfspaceNext.exactRaw
