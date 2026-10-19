import Poincare4D.FiniteFlatCellCover
import Poincare4D.FlatCellTopology

/-!
An actual inner flat cell containing a prescribed compact core, with ambient
boundary avoiding the sigma-compact obstacle. Boundary avoidance concerns the
obstacle itself; no flatness of its closure is silently assumed.
-/

namespace Poincare4D.InnerFlatCell

open Set Metric Topology
open FiniteFlatCellCover FlatCellTopology

/-- Fixing the complement of a region makes its image exactly that region. -/
theorem image_eq_self_of_fixing_complement
    {X : Type*} [TopologicalSpace X] (H : X ≃ₜ X) (O : Set X)
    (hfix : ∀ x ∉ O, H x = x) : H '' O = O := by
  apply Subset.antisymm
  · rintro x ⟨y, hy, rfl⟩
    exact CellMoves.mapsTo_region_of_fixing_complement H hfix hy
  · intro x hx
    refine ⟨H.symm x, ?_, H.apply_symm_apply x⟩
    exact CellMoves.mapsTo_region_of_fixing_complement H.symm
      (CellMoves.inverse_fixes_complement H hfix) hx

/-- Boundary clearing can retain the outer cell and the entire chart range.
The inner cell is concentric in the newly constructed chart `H ∘ φ`, so the
retained radial expansion can subsequently use that very same chart. -/
theorem exists_compatible_inner_chart
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {A C : Set X} (hA : IsSigmaCompact A) (hflat : HasFlatCellNeighborhoods A)
    (hC : IsCompact C)
    {φ : EuclideanSpace ℝ (Fin 4) → X} (hφ : IsOpenEmbedding φ)
    (hCO : C ⊆ φ '' ball 0 1) :
    ∃ (ρ : ℝ) (H : X ≃ₜ X), 0 < ρ ∧ ρ < 1 ∧
      (∀ x ∈ C, H x = x) ∧ (∀ x ∉ φ '' ball 0 1, H x = x) ∧
      C ⊆ (H ∘ φ) '' ball 0 ρ ∧
      Disjoint A ((H ∘ φ) '' sphere 0 ρ) ∧
      (H ∘ φ) '' closedBall 0 1 = φ '' closedBall 0 1 ∧
      range (H ∘ φ) = range φ := by
  have hCrange : C ⊆ range φ := hCO.trans (image_subset_range _ _)
  have hpre : IsCompact (φ ⁻¹' C) :=
    hφ.isInducing.isCompact_preimage' hC hCrange
  have hpreball : φ ⁻¹' C ⊆ ball 0 1 := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := hCO hx
    exact hφ.injective heq ▸ hy
  obtain ⟨ρ, ⟨hρ, hρ1⟩, hsmall⟩ :=
    exists_pos_lt_subset_ball zero_lt_one hpre.isClosed hpreball
  have hCsmall : C ⊆ φ '' ball 0 ρ := by
    intro x hx
    obtain ⟨v, rfl⟩ := hCrange hx
    exact ⟨v, hsmall hx, rfl⟩
  let S : Set X := φ '' sphere 0 ρ
  have hSnd : IsNowhereDense S := hφ.isInducing.isNowhereDense_image
    (isClosed_sphere.isNowhereDense_iff.mpr (interior_sphere _ hρ.ne'))
  have hSO : S ⊆ φ '' ball 0 1 := by
    rintro x ⟨v, hv, rfl⟩
    exact ⟨v, mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hv).trans_lt hρ1), rfl⟩
  have hSC : Disjoint S C := by
    apply disjoint_left.mpr
    rintro x ⟨v, hv, rfl⟩ hxC
    obtain ⟨w, hw, heq⟩ := hCsmall hxC
    have hwv : w = v := hφ.injective heq
    have hwlt := mem_ball_zero_iff.mp (hwv ▸ hw)
    exact (not_lt_of_ge (mem_sphere_zero_iff_norm.mp hv).ge) hwlt
  obtain ⟨H, hfix, havoid, -, -⟩ :=
    FlatAvoidance.exists_small_avoidance_of_flat_sigmaCompact hA hflat hSnd
      ((hφ.isOpenMap _ isOpen_ball).sdiff hC.isClosed)
      (fun x hx => ⟨hSO hx, disjoint_left.mp hSC hx⟩)
      (show (0 : ℝ) < 1 by norm_num)
  have hfixC : ∀ x ∈ C, H x = x := fun x hx => hfix x (fun h => h.2 hx)
  have hfixO : ∀ x ∉ φ '' ball 0 1, H x = x :=
    fun x hx => hfix x (fun h => hx h.1)
  refine ⟨ρ, H, hρ, hρ1, hfixC, hfixO, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, hv, heq⟩ := hCsmall hx
    exact ⟨v, hv, by change H (φ v) = x; rw [heq, hfixC x hx]⟩
  · rw [image_comp]
    exact havoid.symm
  · rw [image_comp]
    apply image_eq_self_of_fixing_complement
    exact fun x hx => hfixO x (fun h => hx ((image_mono ball_subset_closedBall) h))
  · rw [range_comp]
    apply image_eq_self_of_fixing_complement
    exact fun x hx => hfixO x (fun h => hx ((image_subset_range _ _) h))

/-- A compact core strictly inside a flat cell admits an actual smaller flat
cell whose boundary misses the complete sigma-compact flat obstacle. -/
theorem exists_inner_flat_cell
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {A C : Set X} (hA : IsSigmaCompact A) (hflat : HasFlatCellNeighborhoods A)
    (hC : IsCompact C)
    {φ : EuclideanSpace ℝ (Fin 4) → X} (hφ : IsOpenEmbedding φ)
    (hCO : C ⊆ φ '' ball 0 1) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 4) → X) (U : Set X),
      IsOpenEmbedding ψ ∧ U = ψ '' closedBall 0 1 ∧ IsCompact U ∧
      U ⊆ interior (φ '' closedBall 0 1) ∧ C ⊆ interior U ∧
      Disjoint (frontier U) A := by
  obtain ⟨η, hη, hCη, hηO⟩ := exists_inward_openEmbedding hφ hC hCO
  obtain ⟨ψ, hψ, hCψ, hψO, hboundary⟩ :=
    exists_inward_flat_cell_with_clean_boundary hA hflat hC
      (hφ.isOpenMap _ isOpen_ball) hη (inter_subset_left.trans hCη) hηO
  refine ⟨ψ, ψ '' closedBall 0 1, hψ, rfl,
    (isCompact_closedBall _ _).image hψ.continuous, ?_, ?_, ?_⟩
  · rw [interior_chart_closedBall hφ]
    exact hψO
  · rw [interior_chart_closedBall hψ]
    exact fun x hx => hCψ ⟨hx, hCO hx⟩
  · rw [frontier_chart_closedBall hψ]
    exact hboundary.symm

end Poincare4D.InnerFlatCell
