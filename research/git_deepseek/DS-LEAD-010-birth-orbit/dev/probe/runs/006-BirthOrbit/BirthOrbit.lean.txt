import B2SWorkerTargets
import B2SBirthHessian
import B2SBirthIndex

/-! Helper of the H2 B2 programme (`codex/research/git_codex/lead_h2_b2_spike/PROOF_DAG.md`, "Bounded helper candidates"). -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

theorem wBirthOrbit_holds : WBirthOrbit := by
  intro r hr
  have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => r * (1 - 2 / (Real.exp (6 * r * t) + 1)))
      (3 * r ^ 2 - 3 * (r * (1 - 2 / (Real.exp (6 * r * t) + 1))) ^ 2) t := by
    intro t
    have hE : HasDerivAt (fun t : ℝ => Real.exp (6 * r * t))
        (Real.exp (6 * r * t) * (6 * r)) t := by
      have hlin : HasDerivAt (fun t : ℝ => 6 * r * t) (6 * r) t := by
        simpa using (hasDerivAt_id t).const_mul (6 * r)
      have h := (Real.hasDerivAt_exp (6 * r * t)).comp t hlin
      simpa [Function.comp_def] using h
    have hpos : 0 < Real.exp (6 * r * t) + 1 := add_pos (Real.exp_pos _) zero_lt_one
    have hne : Real.exp (6 * r * t) + 1 ≠ 0 := ne_of_gt hpos
    have hdiv : HasDerivAt (fun t : ℝ => 2 / (Real.exp (6 * r * t) + 1))
        ((0 * (Real.exp (6 * r * t) + 1) - 2 * (Real.exp (6 * r * t) * (6 * r))) /
          (Real.exp (6 * r * t) + 1) ^ 2) t :=
      HasDerivAt.div (hasDerivAt_const t (2 : ℝ)) (HasDerivAt.add_const 1 hE) hne
    have hsub : HasDerivAt (fun t : ℝ => 1 - 2 / (Real.exp (6 * r * t) + 1))
        (-((0 * (Real.exp (6 * r * t) + 1) - 2 * (Real.exp (6 * r * t) * (6 * r))) /
          (Real.exp (6 * r * t) + 1) ^ 2)) t :=
      HasDerivAt.const_sub (1 : ℝ) hdiv
    have hmul : HasDerivAt (fun t : ℝ => r * (1 - 2 / (Real.exp (6 * r * t) + 1)))
        (r * (-((0 * (Real.exp (6 * r * t) + 1) - 2 * (Real.exp (6 * r * t) * (6 * r))) /
          (Real.exp (6 * r * t) + 1) ^ 2))) t :=
      HasDerivAt.const_mul r hsub
    have hEq : r * (-((0 * (Real.exp (6 * r * t) + 1) -
          2 * (Real.exp (6 * r * t) * (6 * r))) / (Real.exp (6 * r * t) + 1) ^ 2)) =
        3 * r ^ 2 - 3 * (r * (1 - 2 / (Real.exp (6 * r * t) + 1))) ^ 2 := by
      field_simp [hne]
      ring
    exact HasDerivAt.congr_deriv hmul hEq
  refine ⟨fun t => axis (r * (1 - 2 / (Real.exp (6 * r * t) + 1))), ?_, ?_, ?_⟩
  · intro t
    rw [hasDerivAt_pi]
    intro i
    by_cases hi : i = 0
    · subst i
      simpa [axis, birthVector] using hg t
    · by_cases h12 : i = 1 ∨ i = 2
      · simpa [axis, birthVector, hi, h12] using (hasDerivAt_const t (0 : ℝ))
      · simpa [axis, birthVector, hi, h12] using (hasDerivAt_const t (0 : ℝ))
  · rw [tendsto_pi_nhds]
    intro i
    by_cases hi : i = 0
    · subst i
      have hEbot : Tendsto (fun t : ℝ => Real.exp (6 * r * t)) atBot (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by positivity))
      have hdiv : Tendsto (fun t : ℝ => 2 / (Real.exp (6 * r * t) + 1))
          atBot (nhds (2 / (0 + 1))) :=
        Tendsto.div tendsto_const_nhds (hEbot.add_const 1) (by norm_num)
      have h1 : Tendsto (fun t : ℝ => 1 - 2 / (Real.exp (6 * r * t) + 1))
          atBot (nhds (1 - 2 / (0 + 1))) :=
        tendsto_const_nhds.sub hdiv
      have h2 : Tendsto (fun t : ℝ => r * (1 - 2 / (Real.exp (6 * r * t) + 1)))
          atBot (nhds (r * (1 - 2 / (0 + 1)))) :=
        h1.const_mul r
      have hlim : Tendsto (fun t : ℝ => r * (1 - 2 / (Real.exp (6 * r * t) + 1)))
          atBot (nhds (-r)) := by
        have hEq : r * (1 - 2 / (0 + 1)) = -r := by ring
        rwa [hEq] at h2
      simpa [axis] using hlim
    · simpa [axis, hi] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atBot (nhds 0))
  · rw [tendsto_pi_nhds]
    intro i
    by_cases hi : i = 0
    · subst i
      have hEtop : Tendsto (fun t : ℝ => Real.exp (6 * r * t)) atTop atTop :=
        Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
      have hden : Tendsto (fun t : ℝ => Real.exp (6 * r * t) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 hEtop
      have hdiv : Tendsto (fun t : ℝ => 2 / (Real.exp (6 * r * t) + 1)) atTop (nhds 0) :=
        Tendsto.div_atTop tendsto_const_nhds hden
      have h1 : Tendsto (fun t : ℝ => 1 - 2 / (Real.exp (6 * r * t) + 1)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub hdiv
      have h2 : Tendsto (fun t : ℝ => r * (1 - 2 / (Real.exp (6 * r * t) + 1)))
          atTop (nhds (r * (1 - 0))) :=
        h1.const_mul r
      have hlim : Tendsto (fun t : ℝ => r * (1 - 2 / (Real.exp (6 * r * t) + 1)))
          atTop (nhds r) := by
        have hEq : r * (1 - 0) = r := by ring
        rwa [hEq] at h2
      simpa [axis] using hlim
    · simpa [axis, hi] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (nhds 0))

#print axioms wBirthOrbit_holds

end Poincare4D.B2S
