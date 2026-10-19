import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Perfect
import Mathlib.Data.Set.Finite.Basic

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
  let e : ℕ ↪ (W \ F) := (hWinf.sdiff hF).natEmbedding _
  refine ⟨fun i => (e i.val).val, ?_, fun i => (e i.val).property⟩
  exact Subtype.val_injective.comp (e.injective.comp Fin.val_injective)

end OriginalCenterCompression
