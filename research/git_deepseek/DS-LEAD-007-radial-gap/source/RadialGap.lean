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

theorem wFiniteRadialGap_holds : WFiniteRadialGap := by
  intro n p q h
  classical
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, one_pos, fun u v _ _ i => i.elim0⟩
  · obtain ⟨i0, -, hmin⟩ := Finset.exists_min_image Finset.univ
      (fun i : Fin n => |‖p i‖ - ‖q i‖|) ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    let δ : ℝ := |‖p i0‖ - ‖q i0‖|
    have hδpos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr (h i0))
    have hδle : ∀ i, δ ≤ |‖p i‖ - ‖q i‖| := fun i => hmin i (Finset.mem_univ i)
    refine ⟨δ / 2, half_pos hδpos, ?_⟩
    intro u v hu hv i heq
    have hu' : ‖u i - p i‖ < δ / 2 := by
      have hui := hu i
      rwa [dist_eq_norm] at hui
    have hv' : ‖v i - q i‖ < δ / 2 := by
      have hvi := hv i
      rwa [dist_eq_norm] at hvi
    have h1 : |‖p i‖ - ‖v i‖| < δ / 2 := by
      have hle := abs_norm_sub_norm_le (u i) (p i)
      have heq' : |‖p i‖ - ‖v i‖| = |‖u i‖ - ‖p i‖| := by rw [← heq, abs_sub_comm]
      rw [heq']
      exact lt_of_le_of_lt hle hu'
    have h2 : |‖v i‖ - ‖q i‖| < δ / 2 :=
      lt_of_le_of_lt (abs_norm_sub_norm_le (v i) (q i)) hv'
    have h3 : |‖p i‖ - ‖q i‖| < δ := by
      have hle := abs_sub_le (‖p i‖) (‖u i‖) (‖q i‖)
      have hle' : |‖p i‖ - ‖q i‖| ≤ |‖p i‖ - ‖v i‖| + |‖v i‖ - ‖q i‖| := by
        simpa [heq] using hle
      linarith
    have h4 := hδle i
    linarith

#print axioms wFiniteRadialGap_holds

end Poincare4D.B2S
