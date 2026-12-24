import Submission.P4D.Port436
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Perfect
import Mathlib.Data.Set.Finite.Basic

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual distinct fresh coordinate targets, produced inside the given open set. -/
noncomputable section
set_option autoImplicit false
namespace OriginalCenterCompression
open Set Topology

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A finite configuration is selected, not assumed, in the original open subset of E4. -/
theorem exists_fresh_coordinate_targets (W : Set E4) (hW : IsOpen W)
    (hWne : W.Nonempty) (F : Set E4) (hF : F.Finite) (n : ℕ) :
    ∃ b : Fin n → E4, Function.Injective b ∧ ∀ i, b i ∈ W \ F := by
  obtain ⟨x, hx⟩ := hWne
  have hWinf : W.Infinite := infinite_of_mem_nhds x (hW.mem_nhds hx)
  let e : ℕ ↪ ↥(W \ F) := (hWinf.sdiff hF).natEmbedding _
  refine ⟨fun i => (e i.val).val, ?_, fun i => (e i.val).property⟩
  exact Subtype.val_injective.comp (e.injective.comp Fin.val_injective)

/-- Two distinct genuine targets inside a fixed ball, both avoiding the original origin. -/
theorem two_fresh_targets_in_unit_ball :
    ∃ b : Fin 2 → E4, Function.Injective b ∧ ∀ i, ‖b i‖ < 1 ∧ b i ≠ 0 := by
  obtain ⟨b, hb, hmem⟩ := exists_fresh_coordinate_targets (Metric.ball (0 : E4) 1)
    Metric.isOpen_ball ⟨0, by simp⟩ {0} (finite_singleton 0) 2
  refine ⟨b, hb, fun i => ?_⟩
  exact ⟨by simpa [Metric.mem_ball] using (hmem i).1, by simpa using (hmem i).2⟩

end OriginalCenterCompression
