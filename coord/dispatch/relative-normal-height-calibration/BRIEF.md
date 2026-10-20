# CX-RELATIVE-NORMAL-HEIGHT-CALIBRATION

Codex isolated scope research/git_codex/relative_normal_height_calibration/.
Exact Lean target: exists_relative_normal_height_calibration {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (c : ℝ) (hd : deriv h c ≠ 0) : ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞, (c,0) ∈ Ψ.source ∧ (∀ z ∈ Ψ.source, (Ψ z).2 = z.2 ∧ h (Ψ z).1 + (Ψ z).2 = h z.1) ∧ ∃ ε : ℝ, 0 < ε ∧ (∀ t ν : ℝ, |t-c| < ε → |ν| ≤ ε → (t,ν) ∈ Ψ.source) ∧ (∀ t : ℝ, |t-c| < ε → Ψ (t,0) = (t,0)).

Internally construct actual scalar IFT inverse, H=(h,id), genuine global smooth shear, F=H.trans shear, Ψ=H.trans F.symm. No desired local inverse, calibration, rectangle or fixed-axis input. Actual source membership and F.left_inv prove axis equality. Consumer: actual5D relative-handle collar height correction h(axis)+ν -> h(axis), fixing original ν=0 tube. No claim full relative handle trace, cancellation, DET or product.

Mathematical source: inverse function theorem plus explicit shear; application Freedman1982 pp440–441 relative-handle tracing. Reuse only directly named existing local IFT API; no broad reread or dependency rebuild. Native W collars remain different isolated author scope. Actual official435 primary compile and all-owned standard3/safety audit, frozen source and command/log evidence; root owns Git/Engine. Author ACK and actual source/primary compile received; proof not accepted before milestone semantic check.
