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

private lemma chartHessianBilinAt_apply (g : E5 → ℝ) (y u v : E5) :
    chartHessianBilinAt g y u v = fderiv ℝ (fderiv ℝ g) y u v := rfl

private lemma chartHessianBilinAt_birth_symm (s : ℝ) (x : E5) :
    ∀ u v, chartHessianBilinAt (birth s) x u v = chartHessianBilinAt (birth s) x v u := by
  intro u v
  rw [chartHessianBilinAt_apply, chartHessianBilinAt_apply, birth_second, birth_second]
  ring

private lemma associated_chartHessianAt_birth (s : ℝ) (x : E5) :
    QuadraticMap.associated (R := ℝ) (chartHessianAt (birth s) x) =
      chartHessianBilinAt (birth s) x :=
  QuadraticMap.associated_left_inverse ℝ (chartHessianBilinAt_birth_symm s x)

private lemma chartHessianBilinAt_birth_single (s : ℝ) (x u : E5) (i : Fin 5) :
    chartHessianBilinAt (birth s) x u (Pi.single i 1) =
      (![6*x 0, -2, -2, 2, 2] : Fin 5 → ℝ) i * u i := by
  rw [chartHessianBilinAt_apply, birth_second]
  fin_cases i <;> simp

private lemma birth_separating_of_ne {s : ℝ} {x : E5} (hx : x 0 ≠ 0) :
    (QuadraticMap.associated (R := ℝ) (chartHessianAt (birth s) x)).SeparatingLeft := by
  rw [associated_chartHessianAt_birth]
  intro u hu
  funext i
  have hsingle := hu (Pi.single i 1)
  rw [chartHessianBilinAt_birth_single] at hsingle
  have hcoef : (![6*x 0, -2, -2, 2, 2] : Fin 5 → ℝ) i ≠ 0 := by
    fin_cases i <;> simp [hx]
  exact (mul_eq_zero.mp hsingle).resolve_left hcoef

theorem wBirthNondegenerate_holds : WBirthNondegenerate := by
  intro r hr
  constructor
  · have hx : (axis r) 0 ≠ 0 := by simp [axis]; linarith
    refine ⟨?_, ?_⟩
    · have hcrit : fderiv ℝ (birth (3*r^2)) (axis r) = 0 :=
        (birth_critical_exact r (axis r)).mpr (Or.inl rfl)
      simp [IsCriticalPointAt, mfderiv_eq_fderiv, hcrit]
    · simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
        id_eq] using birth_separating_of_ne (s := 3*r^2) (x := axis r) hx
  · have hx : (axis (-r)) 0 ≠ 0 := by simp [axis]; linarith
    refine ⟨?_, ?_⟩
    · have hcrit : fderiv ℝ (birth (3*r^2)) (axis (-r)) = 0 :=
        (birth_critical_exact r (axis (-r))).mpr (Or.inr rfl)
      simp [IsCriticalPointAt, mfderiv_eq_fderiv, hcrit]
    · simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
        id_eq] using birth_separating_of_ne (s := 3*r^2) (x := axis (-r)) hx

#print axioms wBirthNondegenerate_holds

end Poincare4D.B2S
