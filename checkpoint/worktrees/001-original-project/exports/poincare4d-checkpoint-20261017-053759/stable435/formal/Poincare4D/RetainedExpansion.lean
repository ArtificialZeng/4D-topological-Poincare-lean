import Poincare4D.CellMoves

/-!
# Retaining a concentric inner cell while expanding the outer cell

For an actual whole-space open chart, radial compression is the identity on
the specified inner ball and outside a larger compact ball. Its ambient
extension, inverted, expands the outer closed cell around any prescribed
compact subset of the chart, while retaining the inner cell pointwise.
This construction does not assume a stretching theorem for arbitrary cells.
-/

noncomputable section

open Set Metric Topology

namespace Poincare4D.RetainedExpansion

open DifferentialGeometry.Topology

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable {X : Type v} [TopologicalSpace X] [T2Space X]

/-- In an actual whole-space open chart, an ambient homeomorphism can retain
the inner concentric closed cell while expanding the outer cell around both
its old self and an arbitrary compact subset of the same chart. The support
is an actual compact subset of that chart. -/
theorem exists_retained_expansion_of_openEmbedding {ψ : E → X}
    (hψ : IsOpenEmbedding ψ) {K : Set X} (hK : IsCompact K)
    (hKψ : K ⊆ range ψ) {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    ∃ (i : X ≃ₜ X) (C : Set X),
      IsCompact C ∧ C ⊆ range ψ ∧
      (∀ x ∉ C, i x = x) ∧
      (∀ x ∈ ψ '' closedBall 0 δ, i x = x) ∧
      K ∪ (ψ '' closedBall 0 ε) ⊆ interior (i '' (ψ '' closedBall 0 ε)) := by
  let D : Set X := K ∪ (ψ '' closedBall 0 ε)
  have hD : IsCompact D := hK.union
    ((isCompact_closedBall (0 : E) ε).image hψ.continuous)
  have hDψ : D ⊆ range ψ := union_subset hKψ (image_subset_range _ _)
  have hpre : IsCompact (ψ ⁻¹' D) := hψ.isInducing.isCompact_preimage' hD hDψ
  obtain ⟨R, hεR, hR⟩ := hpre.isBounded.subset_closedBall_lt ε (0 : E)
  obtain ⟨e, heinner, hecompress, heouter⟩ :=
    exists_radial_compression_supported (E := E)
      (δ := δ) (ε := ε) (R := R) (S := R + 1)
      hδ hδε hεR (by linarith)
  obtain ⟨H, hHchart, hHouter, -⟩ :=
    exists_homeomorph_extension_of_isOpenEmbedding hψ e
      (isCompact_closedBall (0 : E) (R + 1)) (by
        intro y hy
        apply heouter
        have hnot : ¬ ‖y‖ ≤ R + 1 := by
          simpa only [mem_closedBall_zero_iff] using hy
        exact (lt_of_not_ge hnot).le)
  have hHinner : ∀ x ∈ ψ '' closedBall 0 δ, H x = x := by
    rintro x ⟨y, hy, rfl⟩
    rw [hHchart, heinner y (mem_closedBall_zero_iff.mp hy)]
  have hcompress : MapsTo H D (ψ '' ball 0 ε) := by
    intro x hx
    obtain ⟨y, rfl⟩ := hDψ hx
    rw [hHchart]
    exact mem_image_of_mem ψ (hecompress (hR hx))
  have hballInt : ψ '' ball 0 ε ⊆ interior (ψ '' closedBall 0 ε) :=
    interior_maximal (image_mono ball_subset_closedBall) (hψ.isOpenMap _ isOpen_ball)
  refine ⟨H.symm, ψ '' closedBall 0 (R + 1),
    (isCompact_closedBall (0 : E) (R + 1)).image hψ.continuous,
    image_subset_range _ _, ?_, ?_, ?_⟩
  · intro x hx
    apply H.injective
    rw [H.apply_symm_apply, hHouter x hx]
  · intro x hx
    apply H.injective
    rw [H.apply_symm_apply, hHinner x hx]
  · intro x hx
    rw [← H.symm.image_interior]
    exact ⟨H x, hballInt (hcompress hx), H.symm_apply_apply x⟩

/-- The expanded cell retains the full ambient chart and hence its exterior
collar. This is an explicit parameterization, not a recognition assertion. -/
def expandedCellChart (i : X ≃ₜ X) (ψ : E → X) : E → X := fun y => i (ψ y)

omit [NormedSpace ℝ E] [ProperSpace E] [T2Space X] in
theorem isOpenEmbedding_expandedCellChart (i : X ≃ₜ X) {ψ : E → X}
    (hψ : IsOpenEmbedding ψ) : IsOpenEmbedding (expandedCellChart i ψ) :=
  i.isOpenEmbedding.comp hψ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [T2Space X] in
theorem expandedCellChart_image (i : X ≃ₜ X) (ψ : E → X) (S : Set E) :
    expandedCellChart i ψ '' S = i '' (ψ '' S) := by
  exact (image_image i ψ S).symm

/-- A packaged concentric-cell expansion, displaying the new whole-space chart
as well as both strict interior containments and the retained inner cell. -/
theorem exists_retained_expansion_with_chart {ψ : E → X}
    (hψ : IsOpenEmbedding ψ) {K : Set X} (hK : IsCompact K)
    (hKψ : K ⊆ range ψ) {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    ∃ (i : X ≃ₜ X) (C : Set X) (φ : E → X),
      IsCompact C ∧ C ⊆ range ψ ∧
      (∀ x ∉ C, i x = x) ∧
      (∀ x ∈ ψ '' closedBall 0 δ, i x = x) ∧
      K ⊆ interior (i '' (ψ '' closedBall 0 ε)) ∧
      ψ '' closedBall 0 ε ⊆ interior (i '' (ψ '' closedBall 0 ε)) ∧
      IsOpenEmbedding φ ∧ (∀ y, φ y = i (ψ y)) ∧
      φ '' closedBall 0 ε = i '' (ψ '' closedBall 0 ε) := by
  obtain ⟨i, C, hC, hCψ, hfix, hinner, hcontain⟩ :=
    exists_retained_expansion_of_openEmbedding hψ hK hKψ hδ hδε
  exact ⟨i, C, expandedCellChart i ψ, hC, hCψ, hfix, hinner,
    fun x hx => hcontain (Or.inl hx), fun x hx => hcontain (Or.inr hx),
    isOpenEmbedding_expandedCellChart i hψ, fun _ => rfl,
    expandedCellChart_image i ψ _⟩

end Poincare4D.RetainedExpansion
