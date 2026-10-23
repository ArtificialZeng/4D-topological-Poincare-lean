"""Generate the FROZEN Target/Raw of CL-ACTUAL-CLOSED-NORMAL-SEAM (integration ac13fb95e).

The source is the contract's `S = {R - 1/32 < ‖z‖ < R + 1/32, ‖w‖ ≤ r}`, using the canonical `GlobalPlumbingSeam.width =
1/32`. It includes the WHOLE closed normal disk. `closedSeamMap` is the canonical low tube inclusion for `‖z‖ ≤ R` and
`outsideInclusion (center b + z, w)` for `‖z‖ ≥ R`, exactly the formulas of `GlobalPlumbingSeam.seamMap` without the
strict normal bound. The finite map is the literal piecewise one: low `localInclusion sign a.1 (tubeMap …)` and high
`outsideInclusion sign (translatedOutside a.1 …)`. Its common-quotient transport is a frozen clause.

The well-definedness lemmas (`highBase_mem`, `highBase_mem_corridor`, `not_low_mem_high`) are the strict file's own
arguments; they use only the BASE bound, never the normal one."""
import os
here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, '..', 'source')
HDR = '''noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualClosedNormalSeamNext
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
'''
DEFS = '''/-- The actual NON-strict seam source: the port annulus band times the WHOLE closed normal disk. -/
def closedSource : Set Ambient :=
  {p | portRadius - GlobalPlumbingSeam.width < ‖p.1‖ ∧ ‖p.1‖ < portRadius + GlobalPlumbingSeam.width ∧
    ‖p.2‖ ≤ normalRadius}

abbrev ClosedSource := closedSource

def lowPiece : Set ClosedSource := {p | ‖(p : Ambient).1‖ ≤ portRadius}
def highPiece : Set ClosedSource := {p | portRadius ≤ ‖(p : Ambient).1‖}

/-- The low piece is literally a point of the canonical closed tube. -/
def lowTube (p : lowPiece) : GlobalPlumbingSeam.Tube := ⟨(p.1 : Ambient), p.2, p.1.2.2.2⟩

/-- Well-definedness (base bound only): the high base point lies in the original outside base. -/
theorem highBase_mem (b : Bool) (p : highPiece) :
    GlobalSelfPlumbing.center b + (p.1 : Ambient).1 ∈ outsideBase := by
  have hupper := p.1.2.2.1
  have hlower : portRadius ≤ ‖(p.1 : Ambient).1‖ := p.2
  have ho : ‖GlobalSelfPlumbing.center b + (p.1 : Ambient).1‖ ≤ 3 := by
    have h := norm_add_le (GlobalSelfPlumbing.center b) (p.1 : Ambient).1
    rw [norm_center] at h
    norm_num [portRadius, GlobalPlumbingSeam.width] at hupper
    linarith
  refine ⟨mem_closedBall_zero_iff.mpr ho, ?_⟩
  have hd (c : Bool) : portRadius ≤
      dist (GlobalSelfPlumbing.center b + (p.1 : Ambient).1) (GlobalSelfPlumbing.center c) := by
    by_cases hc : c = b
    · subst c
      simpa [dist_eq_norm] using hlower
    · have h := dist_triangle (GlobalSelfPlumbing.center b)
        (GlobalSelfPlumbing.center b + (p.1 : Ambient).1) (GlobalSelfPlumbing.center c)
      rw [dist_center_of_ne (Ne.symm hc)] at h
      have he : dist (GlobalSelfPlumbing.center b) (GlobalSelfPlumbing.center b + (p.1 : Ambient).1) =
          ‖(p.1 : Ambient).1‖ := by simp [dist_eq_norm]
      rw [he] at h
      norm_num [portRadius, GlobalPlumbingSeam.width] at *
      linarith
  rintro (h | h)
  · exact (not_lt_of_ge (hd false)) (by simpa [GlobalSelfPlumbing.center] using h)
  · exact (not_lt_of_ge (hd true)) (by simpa [GlobalSelfPlumbing.center] using h)

/-- The literal high outside representative `(center b + z, w)`, with the WHOLE closed normal disk. -/
def highOutside (b : Bool) (p : highPiece) : Outside :=
  (⟨GlobalSelfPlumbing.center b + (p.1 : Ambient).1, highBase_mem b p⟩,
    ⟨(p.1 : Ambient).2, mem_closedBall_zero_iff.mpr p.1.2.2.2⟩)

theorem not_low_mem_high {p : ClosedSource} (hp : p ∉ lowPiece) : p ∈ highPiece := by
  change ¬ ‖(p : Ambient).1‖ ≤ portRadius at hp
  exact (lt_of_not_ge hp).le

/-- The actual closed-normal seam map `F` into the SAME single-kink quotient. -/
def closedSeamMap (negative b : Bool) (p : ClosedSource) : Space negative := by
  classical
  exact if h : p ∈ lowPiece then localInclusion negative (GlobalPlumbingSeam.tubeMap negative b (lowTube ⟨p, h⟩))
    else outsideInclusion negative (highOutside b ⟨p, not_low_mem_high h⟩)

/-- Well-definedness (base bound only): the high base point lies in the canonical generator corridor. -/
theorem highBase_mem_corridor (b : Bool) (p : highPiece) :
    ((highOutside b p).1 : Plane) ∈ TwoKinkGeneratorTubes.corridor := by
  have hz := p.1.2.2.1
  have hn := norm_add_le (GlobalSelfPlumbing.center b) (p.1 : Ambient).1
  rw [norm_center] at hn
  norm_num [portRadius, GlobalPlumbingSeam.width] at hz
  constructor
  · change |(GlobalSelfPlumbing.center b + (p.1 : Ambient).1).re| < 11 / 8
    exact (Complex.abs_re_le_norm _).trans_lt (by linarith)
  · change |(GlobalSelfPlumbing.center b + (p.1 : Ambient).1).im| < 1 / 2
    have hi := Complex.abs_im_le_norm (p.1 : Ambient).1
    cases b <;> simp only [GlobalSelfPlumbing.center, Bool.false_eq_true, ↓reduceIte,
      Complex.add_im, Complex.one_im, Complex.neg_im, neg_zero, zero_add] <;> linarith

def highCorridor (b : Bool) (p : highPiece) : TwoKinkGeneratorTubes.CorridorOutside :=
  (⟨(highOutside b p).1, highBase_mem_corridor b p⟩, (highOutside b p).2)

/-- The literal finite map for every actual sign and label: low local, high translated outside. -/
def finiteClosedSeamMap {n : ℕ} (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) (p : ClosedSource) :
    FiniteKinkPlumbing.Space sign := by
  classical
  exact if h : p ∈ lowPiece then
      FiniteKinkPlumbing.localInclusion sign a.1 (GlobalPlumbingSeam.tubeMap (sign a.1) a.2 (lowTube ⟨p, h⟩))
    else FiniteKinkPlumbing.outsideInclusion sign
      (FiniteKinkGeneratorTubes.translatedOutside a.1 (highCorridor a.2 ⟨p, not_low_mem_high h⟩))
'''
BODY = '''    -- (0) the source is the open base band intersected with the closed normal disk, and is NOT ambient-open
    (IsOpen {p : Ambient | portRadius - GlobalPlumbingSeam.width < ‖p.1‖ ∧
        ‖p.1‖ < portRadius + GlobalPlumbingSeam.width} ∧
      closedSource = {p : Ambient | portRadius - GlobalPlumbingSeam.width < ‖p.1‖ ∧
        ‖p.1‖ < portRadius + GlobalPlumbingSeam.width} ∩ {p | ‖p.2‖ ≤ normalRadius} ∧
      ¬ IsOpen closedSource) ∧
    -- (1) one original kink, both signs and both port sides
    (∀ negative b : Bool,
      Continuous (closedSeamMap negative b) ∧ Injective (closedSeamMap negative b) ∧
      IsOpenEmbedding (closedSeamMap negative b) ∧
      (∀ p : lowPiece,
        closedSeamMap negative b p.1 = localInclusion negative (GlobalPlumbingSeam.tubeMap negative b (lowTube p)) ∧
        KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
            (GlobalPlumbingSeam.tubeMap negative b (lowTube p)) =
          (if b then KinkyPlumbing.signedSwap negative (p.1 : Ambient) else (p.1 : Ambient))) ∧
      (∀ p : highPiece,
        closedSeamMap negative b p.1 = outsideInclusion negative (highOutside b p) ∧
        ((highOutside b p).1 : Plane) = GlobalSelfPlumbing.center b + (p.1 : Ambient).1 ∧
        ((highOutside b p).2 : Plane) = (p.1 : Ambient).2) ∧
      (∀ p : ClosedSource, closedSeamMap negative b p ∈ GlobalPlumbingBoundaryDefs.boundarySet negative ↔
        ‖(p : Ambient).2‖ = normalRadius) ∧
      (∀ p : Torus, ∃ s : ClosedSource, (s : Ambient) = ((p.1 : Plane), (p.2 : Plane)) ∧
        closedSeamMap negative b s = localInclusion negative (localPorts negative (b, p)) ∧
        closedSeamMap negative b s = outsideInclusion negative (outsidePort b p)) ∧
      (∀ s : GlobalPlumbingSeam.Source, ∃ h : (s : Ambient) ∈ closedSource,
        closedSeamMap negative b ⟨s, h⟩ = GlobalPlumbingSeam.seamMap negative b s) ∧
      (∀ s : GlobalPlumbingBoundarySeam.Source, ∃ h : (s : Ambient) ∈ closedSource,
        closedSeamMap negative b ⟨s, h⟩ = GlobalPlumbingBoundarySeam.seamMap negative b s ∧
        closedSeamMap negative b ⟨s, h⟩ =
          (GlobalPlumbingBoundarySeam.boundarySeamMap negative b s : Space negative))) ∧
    -- (2) every actual finite sign and label, through the SAME FiniteKinkGeneratorTubes common quotient
    (∀ (n : ℕ) (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n),
      (∃ L : ClosedSource → FiniteKinkGeneratorTubes.CommonSpace sign, IsOpenEmbedding L ∧
        (∀ p, FiniteKinkGeneratorTubes.oldMap sign (L p) = ⟨a.1, closedSeamMap (sign a.1) a.2 p⟩) ∧
        ∀ p, finiteClosedSeamMap sign a p = FiniteKinkGeneratorTubes.actualMap sign (L p)) ∧
      IsOpenEmbedding (finiteClosedSeamMap sign a) ∧
      (∀ p : lowPiece, finiteClosedSeamMap sign a p.1 =
        FiniteKinkPlumbing.localInclusion sign a.1 (GlobalPlumbingSeam.tubeMap (sign a.1) a.2 (lowTube p))) ∧
      (∀ p : highPiece,
        finiteClosedSeamMap sign a p.1 = FiniteKinkPlumbing.outsideInclusion sign
          (FiniteKinkGeneratorTubes.translatedOutside a.1 (highCorridor a.2 p)) ∧
        ((FiniteKinkGeneratorTubes.translatedOutside a.1 (highCorridor a.2 p)).1 : Plane) =
          FiniteKinkPorts.center a + (p.1 : Ambient).1 ∧
        ((FiniteKinkGeneratorTubes.translatedOutside a.1 (highCorridor a.2 p)).2 : Plane) = (p.1 : Ambient).2) ∧
      (∀ p : ClosedSource, finiteClosedSeamMap sign a p ∈ FiniteKinkBoundary.boundarySet sign ↔
        ‖(p : Ambient).2‖ = normalRadius) ∧
      (∀ p : Torus, ∃ s : ClosedSource, (s : Ambient) = ((p.1 : Plane), (p.2 : Plane)) ∧
        finiteClosedSeamMap sign a s = FiniteKinkPlumbing.localInclusion sign a.1 (localPorts (sign a.1) (a.2, p)) ∧
        finiteClosedSeamMap sign a s = FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkPorts.outsidePort ⟨a, p⟩)))'''
target = ('import Poincare4D.GlobalPlumbingBoundarySeam\nimport Poincare4D.FiniteSeamCharts\n\n' + HDR + '\n' + DEFS + '''
/-- **UNPROVED specification (CL-ACTUAL-CLOSED-NORMAL-SEAM).** The actual 4D port seam, including the WHOLE closed
normal disk, in the SAME quotient.
- **Source.** The open base band ∩ the closed normal disk; it is not ambient-open.
- **One kink.** For every sign and port side, `closedSeamMap` is a continuous injective `IsOpenEmbedding` for the
  inherited topology. It satisfies the literal low/high formulas, lies in the original boundary iff `‖w‖ = r`, agrees
  with `localInclusion (localPorts (b,p))` and `outsideInclusion (outsidePort b p)` at EVERY port, and restricts to
  the canonical strict `GlobalPlumbingSeam.seamMap` and boundary `GlobalPlumbingBoundarySeam.seamMap`.
- **Finite.** For every finite sign and label, the literal finite map is the transport through the common quotient. It
  is an `IsOpenEmbedding` with literal local / translated-outside representatives, lies in the physical boundary iff
  `‖w‖ = r`, and covers every finite closed port.

NOT claimed: the full Stage PS atlas, framing, DET, infinite Casson. -/
def closedNormalSeamTarget : Prop :=
''' + BODY + '''

end Poincare4D.ActualClosedNormalSeamNext

#print axioms Poincare4D.ActualClosedNormalSeamNext.closedNormalSeamTarget
''')
open(os.path.join(out, 'ClosedNormalSeamTarget.lean'), 'w').write(target)
raw = ('import ClosedNormalSeamTarget\n\n' + HDR + '''
/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : closedNormalSeamTarget) :
''' + BODY + ''' := h

end Poincare4D.ActualClosedNormalSeamNext

#print axioms Poincare4D.ActualClosedNormalSeamNext.exactRaw
''')
open(os.path.join(out, 'ClosedNormalSeamRaw.lean'), 'w').write(raw)
print('ok')
