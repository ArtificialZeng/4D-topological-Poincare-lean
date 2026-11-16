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

theorem wFlatCutoff_holds : WFlatCutoff := by
  intro V hV h0
  obtain ⟨b, hbtsupp, hbcompact, hbcont, hbrange, hb0⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (hV.mem_nhds h0)
  refine ⟨fun x => Real.smoothTransition (4 * b x - 2), {x | (3 : ℝ) / 4 < b x}, tsupport b,
    ?_, ?_, ?_, hbcompact.isCompact, hbtsupp, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      (((contDiff_const : ContDiff ℝ ∞ fun _ : E5 => (4 : ℝ)).mul hbcont).sub
        (contDiff_const : ContDiff ℝ ∞ fun _ : E5 => (2 : ℝ)))
  · exact isOpen_lt continuous_const hbcont.continuous
  · show (3 : ℝ) / 4 < b 0
    rw [hb0]
    norm_num
  · intro x hx
    exact Real.smoothTransition.one_of_one_le (by
      have hx' : (3 : ℝ) / 4 < b x := hx
      linarith)
  · intro x hx
    exact Real.smoothTransition.zero_of_nonpos (by
      rw [image_eq_zero_of_notMem_tsupport hx]
      norm_num)

#print axioms wFlatCutoff_holds

end Poincare4D.B2S
