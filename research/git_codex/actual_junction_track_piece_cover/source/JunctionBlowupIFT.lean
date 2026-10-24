import JunctionEndpointCoords
import Mathlib.Analysis.Calculus.ImplicitContDiff
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualJunctionTrackPieceCover
open Set Metric Function Topology Filter
open scoped ContDiff
open ThreeStageSmoothAtlas

/-- Signed-radius polar source; the angle is retained at radius zero. -/
def blowSource (j : Bool) (p : ℂ × ℂ) : ℂ × ℂ :=
  (⟨jTau j+jSide j*p.1.re*Real.cos p.1.im, -p.1.re*Real.sin p.1.im⟩,p.2)

/-- Smooth angular extension of the actual polar blend. Sector agreement with
jPolarC is proved separately; no global agreement is asserted here. -/
def blowPolar (negative j : Bool) (wgt : ℝ → ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  jLocal negative j (blowSource j p) +
    wgt p.1.im • (jOut negative j (blowSource j p)-jLocal negative j (blowSource j p))

def blowPhase (negative j : Bool) (wgt : ℝ → ℝ) (p : ℂ × ℂ) : ℂ :=
  (blowPolar negative j wgt p).2

def phaseScale (a : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm ∘L ((a • Complex.reCLM).prod Complex.imCLM)

theorem phaseScale_apply (a : ℝ) (z : ℂ) : phaseScale a z = ⟨a*z.re,z.im⟩ := rfl

theorem phaseScale_invertible (j : Bool) : (phaseScale (jSide j/2)).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := phaseScale (2*jSide j))
  · ext z
    apply Complex.ext <;> cases j <;> simp [ContinuousLinearMap.comp_apply, phaseScale_apply,jSide] <;> ring
  · ext z
    apply Complex.ext <;> cases j <;> simp [ContinuousLinearMap.comp_apply, phaseScale_apply,jSide] <;> ring

theorem blowSource_zero (j : Bool) (A : ℝ) (ζ : ℂ) :
    blowSource j (⟨0,A⟩,ζ) = ((jTau j : ℂ),ζ) := by
  apply Prod.ext
  · apply Complex.ext <;> simp [blowSource]
  · rfl

theorem blowPolar_slice (negative j : Bool) (wgt : ℝ → ℝ) (A : ℝ) (ζ : ℂ)
    (hζ : |ζ.re| < 1/16) : blowPolar negative j wgt (⟨0,A⟩,ζ) = jSlice j ζ := by
  unfold blowPolar
  rw [blowSource_zero, jLocal_slice negative j ζ (by rw [gap_val]; linarith),
    jOut_slice negative j ζ (by linarith), sub_self, smul_zero, add_zero]

theorem blowPhase_zero (negative j : Bool) (wgt : ℝ → ℝ) (A : ℝ) :
    blowPhase negative j wgt (⟨0,A⟩,0) = (Real.pi/2 : ℂ) := by
  unfold blowPhase
  rw [blowPolar_slice negative j wgt A 0 (by simp)]
  apply Complex.ext <;> simp [jSlice]

theorem contDiff_blowSource (j : Bool) : ContDiff ℝ ∞ (blowSource j) := by
  change ContDiff ℝ ∞ (fun p : ℂ × ℂ =>
    (Complex.equivRealProdCLM.symm
      (jTau j+jSide j*p.1.re*Real.cos p.1.im, -p.1.re*Real.sin p.1.im),p.2))
  exact (Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_const.add ((contDiff_const.mul contDiff_re_fst).mul contDiff_im_fst.cos)).prodMk
      (contDiff_re_fst.neg.mul contDiff_im_fst.sin))).prodMk contDiff_snd

theorem contDiffAt_blowPhase (negative j : Bool) (wgt : ℝ → ℝ) (A : ℝ)
    (hwgt : ContDiffAt ℝ ∞ wgt A) : ContDiffAt ℝ ∞ (blowPhase negative j wgt) (⟨0,A⟩,0) := by
  let p : ℂ × ℂ := (⟨0,A⟩,0)
  have hq := (contDiff_blowSource j).contDiffAt (x := p)
  have hL0 : ContDiffAt ℝ ∞ (jLocal negative j) (blowSource j p) := by
    rw [show p = (⟨0,A⟩,0) from rfl,blowSource_zero]
    exact cda_jLocal negative j (slice_mem_goodL negative j 0 (by simp))
  have hB0 : ContDiffAt ℝ ∞ (jOut negative j) (blowSource j p) := by
    rw [show p = (⟨0,A⟩,0) from rfl,blowSource_zero]
    exact cda_jOut negative j (slice_mem_goodB j 0 (by simp))
  have hL := hL0.comp p hq
  have hB := hB0.comp p hq
  have hw : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ => wgt x.1.im) p :=
    hwgt.comp p contDiff_im_fst.contDiffAt
  exact (hL.add (hw.smul (hB.sub hL))).snd

/-- The transverse derivative is diag(jSide/2,1), independently of angle and weight. -/
theorem blowPhase_partial (negative j : Bool) (wgt : ℝ → ℝ) (A : ℝ)
    (hwgt : ContDiffAt ℝ ∞ wgt A) :
    fderiv ℝ (blowPhase negative j wgt) (⟨0,A⟩,0) ∘L ContinuousLinearMap.inr ℝ ℂ ℂ =
      phaseScale (jSide j/2) := by
  let p : ℂ := ⟨0,A⟩
  let g : ℂ → ℂ × ℂ := fun ζ => (p,ζ)
  have hg : HasFDerivAt g (ContinuousLinearMap.inr ℝ ℂ ℂ) 0 := by
    convert (hasFDerivAt_const (x := (0 : ℂ)) p).prodMk (hasFDerivAt_id (0 : ℂ)) using 1
    · rfl
    · ext ζ <;> rfl
  have hf := ((contDiffAt_blowPhase negative j wgt A hwgt).differentiableAt (by simp)).hasFDerivAt
  have hc := hf.comp 0 hg
  have he : (fun ζ => blowPhase negative j wgt (p,ζ)) =ᶠ[𝓝 0]
      (fun ζ => (Real.pi/2 : ℂ) + phaseScale (jSide j/2) ζ) := by
    have hball : ∀ᶠ ζ : ℂ in 𝓝 0, ‖ζ‖ < 1/16 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ)<1/16)] with ζ hζ
      simpa only [mem_ball,dist_zero_right] using hζ
    filter_upwards [hball] with ζ hζ
    unfold blowPhase
    rw [blowPolar_slice negative j wgt A ζ ((Complex.abs_re_le_norm ζ).trans_lt hζ)]
    apply Complex.ext <;> simp [jSlice,phaseScale_apply] <;> ring
  have hl : HasFDerivAt (fun ζ : ℂ => (Real.pi/2 : ℂ)+phaseScale (jSide j/2) ζ)
      (phaseScale (jSide j/2)) 0 := (phaseScale (jSide j/2)).hasFDerivAt.const_add _
  exact hc.unique (hl.congr_of_eventuallyEq he)

/-- Actual parametric IFT at every angular direction. This is an analytic leaf;
the full target additionally needs sector agreement and original-track coverage. -/
theorem exists_blowPhase_graph (negative j : Bool) (wgt : ℝ → ℝ) (A : ℝ)
    (hwgt : ContDiffAt ℝ ∞ wgt A) :
    ∃ ψ : ℂ → ℂ, ψ ⟨0,A⟩ = 0 ∧ ContDiffAt ℝ ∞ ψ ⟨0,A⟩ ∧
      (∀ᶠ x in 𝓝 (⟨0,A⟩ : ℂ), blowPhase negative j wgt (x,ψ x) = (Real.pi/2 : ℂ)) ∧
      (∀ᶠ p : ℂ × ℂ in 𝓝 ((⟨0,A⟩ : ℂ),0),
        blowPhase negative j wgt p = (Real.pi/2 : ℂ) ↔ ψ p.1 = p.2) := by
  have hc := contDiffAt_blowPhase negative j wgt A hwgt
  have hi : (fderiv ℝ (blowPhase negative j wgt) (⟨0,A⟩,0) ∘L ContinuousLinearMap.inr ℝ ℂ ℂ).IsInvertible := by
    rw [blowPhase_partial negative j wgt A hwgt]
    exact phaseScale_invertible j
  let ψ := hc.implicitFunction (by simp) hi
  refine ⟨ψ,hc.implicitFunction_apply_self (by simp) hi,
    hc.contDiffAt_implicitFunction (by simp) hi,?_,?_⟩
  · simpa [blowPhase_zero] using hc.eventually_apply_implicitFunction (by simp) hi
  · simpa [blowPhase_zero] using hc.eventually_apply_eq_iff_implicitFunction (by simp) hi

end Poincare4D.ActualJunctionTrackPieceCover
#print axioms Poincare4D.ActualJunctionTrackPieceCover.exists_blowPhase_graph
