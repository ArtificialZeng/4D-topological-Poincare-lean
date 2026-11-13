import PCJDomain
import Mathlib.Analysis.Calculus.Deriv.Abs

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

theorem pcj_jCut_core {η X : ℝ} (hη : 0 < η) (hX : |X| ≤ η / 2) : jCut η X = 1 := by
  apply Real.smoothTransition.one_of_one_le
  change 1 ≤ 2 - 2 * |X| / η
  have hd : 2 * |X| / η ≤ 1 := (div_le_one hη).2 (by linarith)
  linarith

-- Global smoothness uses the flat core at the cusp of absolute value.
theorem pcj_contDiff_jCut {η : ℝ} (hη : 0 < η) : ContDiff ℝ ∞ (jCut η) := by
  apply contDiff_iff_contDiffAt.2
  intro X
  by_cases hX : X = 0
  · subst X
    have he : (fun _ : ℝ => (1 : ℝ)) =ᶠ[𝓝 0] jCut η := by
      have hn : {x : ℝ | |x| < η / 2} ∈ 𝓝 (0 : ℝ) := by
        apply (isOpen_lt continuous_abs continuous_const).mem_nhds
        simpa using half_pos hη
      filter_upwards [hn] with x hx
      exact (pcj_jCut_core hη hx.le).symm
    exact contDiffAt_const.congr_of_eventuallyEq he.symm
  · exact Real.smoothTransition.contDiff.contDiffAt.comp X
      (contDiffAt_const.sub ((contDiffAt_const.mul (contDiffAt_id.abs hX)).div_const η))

theorem pcj_contDiff_profile_norm {lam : ℝ → ℝ} {δ L κ : ℝ}
    (hδ : 0 < δ) (hp : IsProfile lam δ L κ) :
    ContDiff ℝ ∞ (fun ζ : ℂ => lam ‖ζ‖) := by
  apply contDiff_iff_contDiffAt.2
  intro ζ
  by_cases hz : ζ = 0
  · subst ζ
    have he : (fun _ : ℂ => (0 : ℝ)) =ᶠ[𝓝 0] (fun z => lam ‖z‖) := by
      have hn : {z : ℂ | ‖z‖ < δ} ∈ 𝓝 (0 : ℂ) := by
        apply (isOpen_lt continuous_norm continuous_const).mem_nhds
        simpa using hδ
      filter_upwards [hn] with z hz
      exact (hp.2.1 _ hz.le).symm
    exact contDiffAt_const.congr_of_eventuallyEq he.symm
  · exact hp.1.contDiffAt.comp ζ (contDiffAt_norm ℝ hz)

theorem pcj_cda_regDepth {lam : ℝ → ℝ} {δ L κ : ℝ}
    (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q := by
  have hl := ((pcj_contDiff_profile_norm hδ hp).comp contDiff_snd).contDiffAt (x := q)
  have hd := contDiff_im_fst.contDiffAt.neg (x := q)
  have hr : (-q.1.im) ^ 2 + lam ‖q.2‖ ^ 2 ≠ 0 := by
    intro he
    unfold regDepth at hW
    rw [he, Real.sqrt_zero] at hW
    exact (lt_irrefl 0 hW)
  exact ((hd.pow 2).add (hl.pow 2)).sqrt hr

theorem pcj_cda_jWeightR {lam : ℝ → ℝ} {δ L κ : ℝ}
    (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {j : Bool} {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) : ContDiffAt ℝ ∞ (jWeightR j lam) q := by
  have hw := pcj_cda_regDepth hδ hp hW
  have hx : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => 2 * jSide j * (p.1.re - jTau j)) q := by
    exact contDiffAt_const.mul (contDiff_re_fst.contDiffAt.sub contDiffAt_const)
  have hf : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ =>
      1 - Real.smoothTransition (2 * jSide j * (p.1.re - jTau j) / regDepth lam (-p.1.im) p.2)) q :=
    contDiffAt_const.sub (Real.smoothTransition.contDiff.contDiffAt.comp q (hx.div hw hW.ne'))
  apply hf.congr_of_eventuallyEq
  have hn := hw.continuousAt.eventually (Ioi_mem_nhds hW)
  filter_upwards [hn] with p hp
  simp [jWeightR, hp]

end Poincare4D.ParentCollarLead
