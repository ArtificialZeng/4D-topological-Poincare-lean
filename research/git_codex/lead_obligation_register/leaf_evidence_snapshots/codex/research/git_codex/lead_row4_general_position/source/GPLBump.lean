import GPLSupported
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ContDiff
namespace Poincare4D.GPL
open ActualSupportedTranslation

/-- Compact bad image separated from an arbitrary closed protected set. -/
theorem exists_relative_cutoff {A F : Set E} (hA : IsCompact A) (hF : IsClosed F)
    (hd : Disjoint A F) :
    ∃ ψ : E → ℝ, Cutoff ψ A Fᶜ ∧ Disjoint (tsupport ψ) F := by
  obtain ⟨V, hV, hAV, hVF, hVc⟩ := exists_open_between_and_isCompact_closure
    hA hF.isOpen_compl (Set.disjoint_left.mp hd)
  obtain ⟨ψ, hs, hr, he, hone⟩ := exists_contDiff_support_eq_eq_one_iff
    hV hA.isClosed hAV (n := (⊤ : ℕ∞))
  have ht : tsupport ψ = closure V := by rw [tsupport, he]
  refine ⟨ψ, ⟨hs, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show IsCompact (tsupport ψ)
    rw [ht]; exact hVc
  · intro x; exact hr (mem_range_self x)
  · intro x hx; exact (hone x).mp hx
  · rw [ht]; exact hVF
  · exact Set.disjoint_left.mpr (fun x hx hxf => hVF (ht ▸ hx) hxf)

end Poincare4D.GPL
