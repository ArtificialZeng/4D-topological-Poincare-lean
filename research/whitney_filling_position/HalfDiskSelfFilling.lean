import BoundaryGermInstallation
import CompactWhitneySelfPosition
import HalfDiskSourceGeometry

/-! A continuous half-disk filling with a smooth immersed embedded boundary
is replaced by one genuinely self-transverse immersion. The boundary germ is
constructed, and the compact-source self-position theorem is actually applied.
No external surface family or initial interior regularity is required. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.WhitneyFillingPosition

open Set Filter Metric Topology Function
open CoreReembedding CoreReembedding.WhitneyGeneralPosition
open WhitneyBoundaryConsumer WhitneyBoundaryConsumer.HalfDiskParameter
open scoped ContDiff

/-- Construct a smooth immersed self-transverse half-disk from continuous
boundary-value data, retaining a genuine open boundary germ and deriving all
non-unique fibers on the entire closed half-disk from a finite exception set. -/
theorem exists_halfDisk_self_filling
    (δ σ : ℂ → Ambient) (hδ : Continuous δ) (hσ : ContDiff ℝ ∞ σ)
    (hboundary : EqOn δ σ halfBoundary)
    (hσimm : ∀ z ∈ halfBoundary, Injective (fderiv ℝ σ z))
    (hσinj : InjOn σ halfBoundary) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℂ → Ambient, ContDiff ℝ ∞ d ∧
      (∀ z ∈ closedHalfDisk, Injective (fderiv ℝ d z)) ∧
      (∀ p : Ambient, p.1 ∈ closedHalfDisk → p.2 ∈ closedHalfDisk →
        p.1 ≠ p.2 → d p.1 = d p.2 →
        Bijective (fderiv ℝ (difference d d) p)) ∧
      (∀ z ∈ closedHalfDisk, ‖d z - δ z‖ < ε) ∧
      (∃ J : Set ℂ, IsOpen J ∧ halfBoundary ⊆ J ∧ EqOn d σ J) ∧
      ∃ E : Set ℂ, E.Finite ∧ E ⊆ closedHalfDisk ∧
        ∀ z ∈ closedHalfDisk \ E, ∀ w ∈ closedHalfDisk, d w = d z → w = z := by
  have hb : EqOn δ σ (closedHalfDisk \ openHalfDisk) :=
    closedHalfDisk_diff_openHalfDisk.symm ▸ hboundary
  obtain ⟨d₀, hd₀, hd₀imm, hd₀small, J, hJ, hΓJ, hd₀σ, _⟩ :=
    BoundaryGermInstallation.exists_immersed_filling_with_boundary_germ
      δ σ hδ hσ isCompact_closedHalfDisk isOpen_openHalfDisk hb
      (by simpa only [closedHalfDisk_diff_openHalfDisk] using hσimm)
      (half_pos hε)
  have hprotected : ∀ p : Ambient, p.1 ∈ closedHalfDisk → p.2 ∈ closedHalfDisk →
      p.1 ≠ p.2 → p.1 ∉ openHalfDisk → p.2 ∉ openHalfDisk →
      d₀ p.1 = d₀ p.2 → Bijective (fderiv ℝ (difference d₀ d₀) p) := by
    intro p hp₁ hp₂ hne hn₁ hn₂ he
    have h₁ : p.1 ∈ halfBoundary := closedHalfDisk_diff_openHalfDisk ▸ ⟨hp₁, hn₁⟩
    have h₂ : p.2 ∈ halfBoundary := closedHalfDisk_diff_openHalfDisk ▸ ⟨hp₂, hn₂⟩
    exact False.elim (hne (hσinj h₁ h₂
      ((hd₀σ (hΓJ ⟨hp₁, hn₁⟩)).symm.trans
        (he.trans (hd₀σ (hΓJ ⟨hp₂, hn₂⟩))))))
  obtain ⟨d, hd, hdimm, hdsmall, _, hdself, hE, C, hC, hCU, hfixed⟩ :=
    CoreReembedding.CompactWhitneySelfPosition.exists_relative_finite_self_position
      d₀ hd₀ isCompact_closedHalfDisk isOpen_openHalfDisk
      openHalfDisk_subset_closedHalfDisk hd₀imm hprotected (half_pos hε)
  refine ⟨d, hd, hdimm, hdself, ?_, ?_, hE⟩
  · intro z hz
    calc
      ‖d z - δ z‖ ≤ ‖d z - d₀ z‖ + ‖d₀ z - δ z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hdsmall z) (hd₀small z hz)
      _ = ε := by ring
  · refine ⟨J \ C, hJ.inter hC.isClosed.isOpen_compl, ?_, ?_⟩
    · intro z hz
      have hz' : z ∈ closedHalfDisk \ openHalfDisk :=
        closedHalfDisk_diff_openHalfDisk.symm ▸ hz
      exact ⟨hΓJ hz', fun hc ↦ hz'.2 (hCU hc)⟩
    · intro z hz
      exact (hfixed z hz.2).self_of_nhds.trans (hd₀σ hz.1)

end Poincare4D.WhitneyFillingPosition
