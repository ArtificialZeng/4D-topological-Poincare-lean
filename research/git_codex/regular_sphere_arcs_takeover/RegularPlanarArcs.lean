import ComplexFiniteArc
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Regular planar source arcs for the Whitney boundary construction

Exact CP1 target: a globally injective `ℝ → ℂ` polynomial arc with prescribed
endpoints, globally smooth with nonzero derivative everywhere, avoiding a
specified finite set on `[0,1]`.

The polynomial smoothness and derivative proofs below are reused with credit
from external DeepSeek DS096 `Probe.lean`, successful receipt Probe-006.json.
The original polynomial and finite bad-parameter construction are Codex
`ComplexFiniteArc.lean` at f3659bb4af398413e2f8069a374fea04ccf7b2a2.
-/

noncomputable section
open Set Metric
open scoped ContDiff

namespace Poincare4D.RegularSphereArcsTakeover

theorem contDiff_arc (p q : ℂ) (c : ℝ) : ContDiff ℝ ∞ (WhitneyArcHints.arc p q c) := by
  unfold WhitneyArcHints.arc WhitneyArcHints.coefficient
  have ht : ContDiff ℝ ∞ (fun s : ℝ => (s : ℂ)) :=
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).contDiff
  have hp : ContDiff ℝ ∞ (fun s : ℝ => ((c * s * (1 - s) : ℝ) : ℂ)) :=
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).contDiff.comp
      ((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id))
  have hI : ContDiff ℝ ∞ (fun s : ℝ => ((c * s * (1 - s) : ℝ) : ℂ) * Complex.I) :=
    hp.mul contDiff_const
  have hsum : ContDiff ℝ ∞ (fun s : ℝ => (s : ℂ) + ((c * s * (1 - s) : ℝ) : ℂ) * Complex.I) :=
    ht.add hI
  exact contDiff_const.add (hsum.mul contDiff_const)

theorem hasDerivAt_arc (p q : ℂ) (c t : ℝ) :
    HasDerivAt (fun s : ℝ => WhitneyArcHints.arc p q c s)
      ((1 + (c * (1 - 2 * t) : ℝ) * Complex.I) * (q - p)) t := by
  unfold WhitneyArcHints.arc WhitneyArcHints.coefficient
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    change HasDerivAt (Complex.ofRealCLM : ℝ → ℂ) 1 t
    simpa using (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).hasDerivAt (x := t)
  have hr : HasDerivAt (fun s : ℝ => c * s * (1 - s)) (c * (1 - 2 * t)) t := by
    have h := ((hasDerivAt_const (x := t) c).mul (hasDerivAt_id t)).mul
      ((hasDerivAt_const (x := t) (1 : ℝ)).sub (hasDerivAt_id t))
    convert h using 1 <;> (try ext s) <;> simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
    all_goals ring
  have h2 : HasDerivAt (fun s : ℝ => ((c * s * (1 - s) : ℝ) : ℂ))
      (((c * (1 - 2 * t) : ℝ)) : ℂ) t := by
    have h : HasDerivAt (Complex.ofRealCLM : ℝ → ℂ) 1 (c * t * (1 - t)) := by
      simpa using (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).hasDerivAt (x := c * t * (1 - t))
    have hcomp : HasDerivAt ((Complex.ofRealCLM : ℝ → ℂ) ∘ (fun s : ℝ => c * s * (1 - s)))
        ((c * (1 - 2 * t)) • (1 : ℂ)) t := h.scomp t hr
    simpa [Function.comp_def, Complex.ofRealCLM_apply, smul_eq_mul] using hcomp
  have h3 : HasDerivAt (fun s : ℝ => ((c * s * (1 - s) : ℝ) : ℂ) * Complex.I)
      ((((c * (1 - 2 * t) : ℝ)) : ℂ) * Complex.I) t := h2.mul_const Complex.I
  have h4 : HasDerivAt (fun s : ℝ => (s : ℂ) + ((c * s * (1 - s) : ℝ) : ℂ) * Complex.I)
      (1 + (((c * (1 - 2 * t) : ℝ)) : ℂ) * Complex.I) t := h1.add h3
  have h5 := h4.mul_const (q - p)
  have h6 : HasDerivAt (fun s : ℝ => p + ((s : ℂ) + ((c * s * (1 - s) : ℝ) : ℂ) * Complex.I) * (q - p))
      ((1 + (((c * (1 - 2 * t) : ℝ)) : ℂ) * Complex.I) * (q - p)) t :=
    h5.const_add p
  exact h6

/-- The real coordinate of the coefficient forces a nonzero tangent. -/
theorem deriv_arc_ne_zero {p q : ℂ} (hpq : p ≠ q) (c t : ℝ) :
    deriv (WhitneyArcHints.arc p q c) t ≠ 0 := by
  rw [(hasDerivAt_arc p q c t).deriv]
  apply mul_ne_zero _ (sub_ne_zero.mpr hpq.symm)
  intro h
  have hRe := congrArg Complex.re h
  norm_num at hRe

/-- A regular smooth planar arc on all real parameters, with finite avoidance
on the full closed interval including the endpoints. -/
theorem exists_regular_smooth_planar_arc_avoiding_finite
    (B : Set ℂ) (hB : B.Finite) {p q : ℂ}
    (hp : p ∉ B) (hq : q ∉ B) (hpq : p ≠ q) :
    ∃ γ : ℝ → ℂ,
      γ 0 = p ∧ γ 1 = q ∧ Function.Injective γ ∧
      ContDiff ℝ ∞ γ ∧ (∀ t : ℝ, deriv γ t ≠ 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ B := by
  have hqp : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  obtain ⟨c, hc⟩ := (hB.image (WhitneyArcHints.badParameter p q)).exists_notMem
  refine ⟨WhitneyArcHints.arc p q c,
    WhitneyArcHints.arc_zero p q c, WhitneyArcHints.arc_one p q c,
    WhitneyArcHints.arc_injective hqp c, contDiff_arc p q c,
    (fun t => deriv_arc_ne_zero hpq c t), ?_⟩
  intro t ht hhit
  by_cases ht0 : t = 0
  · exact hp (by simpa [ht0] using hhit)
  by_cases ht1 : t = 1
  · exact hq (by simpa [ht1] using hhit)
  apply hc
  exact ⟨WhitneyArcHints.arc p q c t, hhit,
    (WhitneyArcHints.bend_eq_bad_of_hit hqp
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩ rfl).symm⟩

end Poincare4D.RegularSphereArcsTakeover


