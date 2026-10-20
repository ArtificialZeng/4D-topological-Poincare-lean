import SplitCriticalComplement

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped ContDiff

namespace Poincare4D.ActualCriticalSurgeryComplement

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem contDiffAt_forward {h ρ L : ℝ} (hh : 0 < h)
    {p : E × F} (hp : p ∈ incomingSet h ρ L) : ContDiffAt ℝ ∞ (forward h) p := by
  have hpos := incoming_norms_pos hh hp
  have hx : p.1 ≠ 0 := norm_ne_zero_iff.mp hpos.1.ne'
  have hy : p.2 ≠ 0 := norm_ne_zero_iff.mp hpos.2.ne'
  have hd₁ : ContDiffAt ℝ ∞ (fun p : E × F => direction p.1) p :=
    ((contDiffAt_fst.norm ℝ hx).inv hpos.1.ne').smul contDiffAt_fst
  have hd₂ : ContDiffAt ℝ ∞ (fun p : E × F => direction p.2) p :=
    ((contDiffAt_snd.norm ℝ hy).inv hpos.2.ne').smul contDiffAt_snd
  have hs₁ : ContDiffAt ℝ ∞ (fun p : E × F => Real.sqrt (‖p.2‖^2+h/2)) p :=
    ((contDiffAt_snd.norm_sq ℝ).add contDiffAt_const).sqrt (by positivity)
  have hs₂ : ContDiffAt ℝ ∞ (fun p : E × F => Real.sqrt (‖p.2‖^2+3*h/2)) p :=
    ((contDiffAt_snd.norm_sq ℝ).add contDiffAt_const).sqrt (by positivity)
  exact (hs₁.smul hd₁).prodMk (hs₂.smul hd₂)

theorem contDiffAt_backward {h ρ L : ℝ} (hh : 0 < h)
    {p : E × F} (hp : p ∈ outgoingSet h ρ L) : ContDiffAt ℝ ∞ (backward h) p := by
  have hpos := outgoing_norms_pos hh hp
  have hx : p.1 ≠ 0 := norm_ne_zero_iff.mp hpos.1.ne'
  have hy : p.2 ≠ 0 := norm_ne_zero_iff.mp hpos.2.ne'
  have hd₁ : ContDiffAt ℝ ∞ (fun p : E × F => direction p.1) p :=
    ((contDiffAt_fst.norm ℝ hx).inv hpos.1.ne').smul contDiffAt_fst
  have hd₂ : ContDiffAt ℝ ∞ (fun p : E × F => direction p.2) p :=
    ((contDiffAt_snd.norm ℝ hy).inv hpos.2.ne').smul contDiffAt_snd
  have hs₁ : ContDiffAt ℝ ∞ (fun p : E × F => Real.sqrt (‖p.1‖^2+3*h/2)) p :=
    ((contDiffAt_fst.norm_sq ℝ).add contDiffAt_const).sqrt (by positivity)
  have harg : 0 < ‖p.1‖^2-h/2 := by nlinarith [hp.2.1,sq_nonneg ρ]
  have hs₂ : ContDiffAt ℝ ∞ (fun p : E × F => Real.sqrt (‖p.1‖^2-h/2)) p :=
    ((contDiffAt_fst.norm_sq ℝ).sub contDiffAt_const).sqrt harg.ne'
  exact (hs₁.smul hd₁).prodMk (hs₂.smul hd₂)

end Poincare4D.ActualCriticalSurgeryComplement
