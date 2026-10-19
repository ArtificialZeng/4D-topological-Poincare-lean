import Poincare4D.FlatSphereStraightening
import Poincare4D.InnerFlatCell
import Poincare4D.RetainedExpansion
import Poincare4D.PerturbationMargins
import Poincare4D.LocalReplacementAdmissibility

/-!
Actual retaining-cell and stretching geometry in the already standard S4.
Global cell straightening, an actual compatible inner chart, retained radial
expansion, and the proved supported mutual-separation perturbation are assembled
here. Neither the retaining cell nor the stretching map is assumed as input.
-/

noncomputable section

namespace Poincare4D.StretchingGeometry

open Set Metric _root_.Topology
open DifferentialGeometry.Topology
open FlatSphereStraightening InnerFlatCell RetainedExpansion
open LocalReplacementAdmissibility HomeomorphismSpace PerturbationMargins

/-- The ambient interior formula for an arbitrary positive chart radius. -/
theorem interior_chart_closedBall_radius
    {X : Type*} [TopologicalSpace X]
    {ψ : EuclideanSpace ℝ (Fin 4) → X} (hψ : IsOpenEmbedding ψ)
    {ρ : ℝ} (hρ : ρ ≠ 0) :
    interior (ψ '' closedBall 0 ρ) = ψ '' ball 0 ρ := by
  have hpre : ψ ⁻¹' interior (ψ '' closedBall 0 ρ) = ball 0 ρ := by
    rw [hψ.isOpenMap.preimage_interior_eq_interior_preimage hψ.continuous,
      preimage_image_eq _ hψ.injective, interior_closedBall _ hρ]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨v, _, rfl⟩ := interior_subset hx
    exact ⟨v, hpre ▸ hx, rfl⟩
  · rw [← interior_closedBall (0 : EuclideanSpace ℝ (Fin 4)) hρ]
    exact hψ.isOpenMap.image_interior_subset _

/-- The actual ambient frontier formula for an arbitrary nonzero chart radius. -/
theorem frontier_chart_closedBall_radius
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {ψ : EuclideanSpace ℝ (Fin 4) → X} (hψ : IsOpenEmbedding ψ)
    {ρ : ℝ} (hρ : ρ ≠ 0) :
    frontier (ψ '' closedBall 0 ρ) = ψ '' sphere 0 ρ := by
  have hclosed : IsClosed (ψ '' closedBall 0 ρ) :=
    ((isCompact_closedBall _ _).image hψ.continuous).isClosed
  have hpre : ψ ⁻¹' frontier (ψ '' closedBall 0 ρ) = sphere 0 ρ := by
    rw [hψ.isOpenMap.preimage_frontier_eq_frontier_preimage hψ.continuous,
      preimage_image_eq _ hψ.injective, frontier_closedBall _ hρ]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨v, _, rfl⟩ := hclosed.closure_eq ▸ frontier_subset_closure hx
    exact ⟨v, hpre ▸ hx, rfl⟩
  · rintro x ⟨v, hv, rfl⟩
    change v ∈ ψ ⁻¹' frontier (ψ '' closedBall 0 ρ)
    rwa [hpre]

/-- An arbitrary actual flat outer cell admits a compatible inner retaining cell
and an actual expansion around the complete singular closure. The construction
uses the given compact core, not a presumed retaining cell. -/
theorem exists_unperturbed_stretching_geometry
    {φ : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1}
    (hφ : IsOpenEmbedding φ)
    {C E : Set (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)}
    (hC : IsCompact C) (hCO : C ⊆ φ '' ball 0 1) (hE : RegularPart E) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
      (ρ : ℝ) (U : Set (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1))
      (i₀ : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 5)) 1),
      IsOpenEmbedding ψ ∧ 0 < ρ ∧ ρ < 1 ∧
      ψ '' closedBall 0 1 = φ '' closedBall 0 1 ∧
      U = ψ '' closedBall 0 ρ ∧ IsCompact U ∧
      U ⊆ interior (φ '' closedBall 0 1) ∧ C ⊆ interior U ∧
      Disjoint (frontier U) E ∧
      (∀ x ∈ U, i₀ x = x) ∧
      closure E ∪ (φ '' closedBall 0 1) ⊆
        interior (i₀ '' (φ '' closedBall 0 1)) := by
  obtain ⟨_, η, hη, _, hηcell, _, hEη⟩ :=
    exists_global_puncture_chart_of_flat_four_cell hφ hE.2.2.closure
  have hηball : η '' ball 0 1 = φ '' ball 0 1 := by
    rw [← FlatCellTopology.interior_chart_closedBall hη,
      ← FlatCellTopology.interior_chart_closedBall hφ, hηcell]
  obtain ⟨ρ, H, hρ, hρ1, _, _, hCinner, hboundary, houter, hrange⟩ :=
    exists_compatible_inner_chart hE.1 hE.2.1 hC hη
      (by rwa [hηball])
  let ψ := H ∘ η
  have hψ : IsOpenEmbedding ψ := H.isOpenEmbedding.comp hη
  have hψcell : ψ '' closedBall 0 1 = φ '' closedBall 0 1 := houter.trans hηcell
  have hEψ : closure E ⊆ range ψ := by rwa [hrange]
  let U := ψ '' closedBall 0 ρ
  have hU : IsCompact U := (isCompact_closedBall _ _).image hψ.continuous
  have hUB : U ⊆ interior (φ '' closedBall 0 1) := by
    rw [← hψcell, FlatCellTopology.interior_chart_closedBall hψ]
    rintro x ⟨v, hv, rfl⟩
    exact ⟨v, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hv).trans_lt hρ1), rfl⟩
  have hCU : C ⊆ interior U := by
    rw [show U = ψ '' closedBall 0 ρ from rfl,
      interior_chart_closedBall_radius hψ hρ.ne']
    exact hCinner
  have hfrontier : Disjoint (frontier U) E := by
    rw [show U = ψ '' closedBall 0 ρ from rfl,
      frontier_chart_closedBall_radius hψ hρ.ne']
    exact hboundary.symm
  obtain ⟨i₀, _, _, _, _, hfixU, hcontain⟩ :=
    exists_retained_expansion_of_openEmbedding hψ isClosed_closure.isCompact hEψ hρ hρ1
  refine ⟨ψ, ρ, U, i₀, hψ, hρ, hρ1, hψcell, rfl, hU, hUB, hCU,
    hfrontier, hfixU, ?_⟩
  simpa only [hψcell] using hcontain

/-- Complete actual local stretching geometry, including the mutual separation
needed by the replacement singular-part formula. The supported perturbation
preserves the compact containment and fixes the constructed retaining cell. -/
theorem exists_stretching_geometry
    {φ : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1}
    (hφ : IsOpenEmbedding φ)
    {C E Eᵣ : Set (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)}
    (hC : IsCompact C) (hCO : C ⊆ φ '' ball 0 1)
    (hE : RegularPart E) (hEᵣ : RegularPart Eᵣ) (hEᵣE : Eᵣ ⊆ E) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
      (ρ : ℝ) (U : Set (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1))
      (i : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 5)) 1),
      IsOpenEmbedding ψ ∧ 0 < ρ ∧ ρ < 1 ∧
      ψ '' closedBall 0 1 = φ '' closedBall 0 1 ∧
      U = ψ '' closedBall 0 ρ ∧ IsCompact U ∧
      U ⊆ interior (φ '' closedBall 0 1) ∧ C ⊆ interior U ∧
      Disjoint (frontier U) E ∧ Disjoint (frontier U) Eᵣ ∧
      (∀ x ∈ U, i x = x) ∧
      closure E ∪ (φ '' closedBall 0 1) ⊆
        interior (i '' (φ '' closedBall 0 1)) ∧
      MutuallySeparated (Eᵣ \ U) ((i ⁻¹' Eᵣ) \ U) := by
  obtain ⟨ψ, ρ, U, i₀, hψ, hρ, hρ1, hψcell, hUeq, hU, hUB, hCU, hfrontier,
    hfixU, hcontain⟩ := exists_unperturbed_stretching_geometry hφ hC hCO hE
  let V := Uᶜ
  let A := Eᵣ \ U
  have hA : RegularPart A := hEᵣ.sdiff_closed hU.isClosed
  let p : SupportedInversePair V := ⟨ofHomeomorph i₀, by
    intro x hx
    have hxU : x ∈ U := not_not.mp hx
    simpa only [toHomeomorph_ofHomeomorph] using hfixU x hxU⟩
  have hp : supportedToHomeomorph p = i₀ := toHomeomorph_ofHomeomorph i₀
  have hcompact : IsCompact (closure E ∪ (φ '' closedBall 0 1)) :=
    isClosed_closure.isCompact.union ((isCompact_closedBall _ _).image hφ.continuous)
  obtain ⟨i, hfix, hsep₁, hsep₂, hbig, _, _⟩ :=
    exists_close_mutual_separation_preserving_compact hA.1 hA.2.1 hA.2.2
      hU.isClosed.isOpen_compl (fun x hx => hx.2) p hcompact
      (by simpa only [hp] using hcontain) (show (0 : ℝ) < 1 by norm_num)
  have hiU : ∀ x ∈ U, i x = x := fun x hx => hfix x (not_not.mpr hx)
  have hpreU : i ⁻¹' U = U := by
    ext x
    constructor
    · intro hx
      have hix : i x = x := i.injective (hiU (i x) hx)
      exact hix ▸ hx
    · intro hx
      change i x ∈ U
      rw [hiU x hx]
      exact hx
  have hsep : MutuallySeparated A (i '' A) := ⟨hsep₁, hsep₂⟩
  have hpreA : i ⁻¹' A = (i ⁻¹' Eᵣ) \ U := by
    change i ⁻¹' (Eᵣ \ U) = _
    rw [preimage_sdiff, hpreU]
  have hpreimage : i ⁻¹' (i '' A) = A := preimage_image_eq _ i.injective
  have hfinalsep : MutuallySeparated A ((i ⁻¹' Eᵣ) \ U) := by
    have h := (hsep.preimage i.continuous).symm
    simpa only [hpreA, hpreimage] using h
  exact ⟨ψ, ρ, U, i, hψ, hρ, hρ1, hψcell, hUeq, hU, hUB, hCU,
    hfrontier, hfrontier.mono_right hEᵣE, hiU, hbig, hfinalsep⟩

end Poincare4D.StretchingGeometry
