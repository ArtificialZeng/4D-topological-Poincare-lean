"""Generate the FROZEN Target/Raw of CL-ACTUAL-CLOSED-SEAM-HALFSPACE-PS (integration f9c177a64).

The contract's objects are root's `ActualFiniteOutsideSheetPS.E`, `H` and `raw` (`6bbdd0c86`). For `p : H`:
`h = p.1.val`, `θ = p.2.1`, `z = Complex.equivRealProdCLM.symm p.2.2` and `w = (normalRadius − h) • Circle.exp (c + θ)`.
The domain is `D = {h < r/2, θ ∈ (−π,π), R − width < ‖z‖ < R + width}` with the canonical
`GlobalPlumbingSeam.width = 1/32`, and heights are NONNEGATIVE, including 0. `D` is a boundary chart domain INSIDE my
full closed-normal seam source (`977e69632`); that source is not replaced or shrunk.

Frozen consumers:
- `chartPoint c : D → ClosedSource` has ambient coordinates `(z,w)` (`seamPair`); `seamPair = root physical 0 false`.
- `halfspaceChart = finiteClosedSeamMap ∘ chartPoint`.
- `lowPhysical` and `highPhysical` are the contract's literal global physical branches.

`chartPoint_mem` is the only well-definedness lemma: `‖w‖ = r − h ≤ r`."""
import os
here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, '..', 'source')
HDR = '''noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualClosedSeamHalfspaceNext
open Set Metric Topology Function
open scoped ContDiff
open GlobalSelfPlumbing (Plane normalRadius portRadius Ambient Torus LocalPatch localPorts)
open ActualFiniteOutsideSheetPS (E H raw)
'''
DEFS = '''/-- The contract's boundary chart domain: height in `[0, r/2)`, angle in `(−π, π)`, base in the seam band. -/
def domain : Set H :=
  {p | p.1.val < normalRadius / 2 ∧ p.2.1 ∈ Ioo (-Real.pi) Real.pi ∧
    portRadius - GlobalPlumbingSeam.width < ‖Complex.equivRealProdCLM.symm p.2.2‖ ∧
    ‖Complex.equivRealProdCLM.symm p.2.2‖ < portRadius + GlobalPlumbingSeam.width}

/-- Base coordinate `z`. -/
def zOf (p : H) : ℂ := Complex.equivRealProdCLM.symm p.2.2

/-- Normal coordinate `w = (r − h) • exp(c + θ)`. -/
def wOf (c : ℝ) (p : H) : ℂ := (normalRadius - p.1.val) • (Circle.exp (c + p.2.1) : ℂ)

/-- The literal global seam pair `(z,w)` on all of `E`. -/
def seamPair (c : ℝ) (x : E) : ℂ × ℂ :=
  (Complex.equivRealProdCLM.symm x.2.2, (normalRadius - x.1) • (Circle.exp (c + x.2.1) : ℂ))

/-- Well-definedness: `‖w‖ = r − h ≤ r`, so the chart point lies in the FULL closed-normal seam source. -/
theorem chartPoint_mem (c : ℝ) (d : domain) :
    ((zOf d.val, wOf c d.val) : Ambient) ∈ ActualClosedNormalSeamNext.closedSource := by
  refine ⟨d.2.2.2.1, d.2.2.2.2, ?_⟩
  have h0 : 0 ≤ d.val.1.val := d.val.1.property
  have h1 : d.val.1.val < normalRadius / 2 := d.2.1
  change ‖(normalRadius - d.val.1.val) • (Circle.exp (c + d.val.2.1) : ℂ)‖ ≤ normalRadius
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num [normalRadius] at *; linarith)]
  linarith

/-- The literal chart into my closed-normal seam source, with ambient coordinates `(z,w)`. -/
def chartPoint (c : ℝ) (d : domain) : ActualClosedNormalSeamNext.ClosedSource :=
  ⟨(zOf d.val, wOf c d.val), chartPoint_mem c d⟩

/-- The half-space boundary chart into the SAME finite quotient. -/
def halfspaceChart {n : ℕ} (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) (c : ℝ) :
    domain → FiniteKinkPlumbing.Space sign :=
  fun d => ActualClosedNormalSeamNext.finiteClosedSeamMap sign a (chartPoint c d)

/-- Low physical branch: the exact local `closedRealization` formula, globally on `E`. -/
def lowPhysical {n : ℕ} (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) (c : ℝ) (x : E) : ℂ × ℂ :=
  if a.2 then KinkyPlumbing.signedSwap (sign a.1) (seamPair c x) else seamPair c x

/-- High physical branch: the exact translated-outside formula `(center a + z, w)`, globally on `E`. -/
def highPhysical {n : ℕ} (a : FiniteKinkPorts.Label n) (c : ℝ) (x : E) : ℂ × ℂ :=
  (FiniteKinkPorts.center a + (seamPair c x).1, (seamPair c x).2)
'''
BODY = '''    -- root's sheet map `physical 0 false` is literally the seam pair (reused, not re-derived)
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
        Injective (fderiv ℝ (highPhysical a c) (raw d.val))))'''
target = ('import ClosedNormalSeamTarget\nimport OutsideSheetTarget\n\n' + HDR + '\n' + DEFS + '''
/-- **UNPROVED specification (CL-ACTUAL-CLOSED-SEAM-HALFSPACE-PS).** Standard half-space boundary charts on the
original closed ports with normal norm `r`, inside my FULL closed-normal seam:
- `D` is open in `H`, and the literal chart `(z,w)` into the seam source is an open embedding;
- composed with the finite seam map it is an open embedding into the SAME `FiniteKinkPlumbing.Space`, with boundary
  iff `h = 0`;
- EVERY original rim port is hit at height = angle = 0, with its original `z` and `w`;
- the exact low/high physical readouts hold on the whole closed pieces, and their global branches are C∞ with
  injective derivative at every chart point.

NOT claimed: global differentiability of the quotient, Stage PS transitions, framing, DET. -/
def closedSeamHalfspaceTarget : Prop :=
''' + BODY + '''

end Poincare4D.ActualClosedSeamHalfspaceNext

#print axioms Poincare4D.ActualClosedSeamHalfspaceNext.closedSeamHalfspaceTarget
''')
open(os.path.join(out, 'ClosedSeamHalfspaceTarget.lean'), 'w').write(target)
raw = ('import ClosedSeamHalfspaceTarget\n\n' + HDR + '''
/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : closedSeamHalfspaceTarget) :
''' + BODY + ''' := h

end Poincare4D.ActualClosedSeamHalfspaceNext

#print axioms Poincare4D.ActualClosedSeamHalfspaceNext.exactRaw
''')
open(os.path.join(out, 'ClosedSeamHalfspaceRaw.lean'), 'w').write(raw)
print('ok')
