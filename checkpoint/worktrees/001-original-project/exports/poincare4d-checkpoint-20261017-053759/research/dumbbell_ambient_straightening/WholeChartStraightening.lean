import Poincare4D.FlatSphereStraightening

/-!
A genuine whole Euclidean chart in the standard three-sphere supplies its
complementary three-cell by Brown's height-collar theorem.  The resulting
ambient homeomorphism retains every parameter of the original first cell.
Neither the complementary disk nor an ambient straightening is an input.
-/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.WholeChartStraightening
open Set Metric Topology
open DifferentialGeometry.Topology

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The complete ambient frontier of the actual unit chart cell. -/
theorem frontier_chart_closedBall {φ : E3 → S3} (hφ : IsOpenEmbedding φ) :
    frontier (φ '' closedBall 0 1) = φ '' sphere 0 1 := by
  have hc : IsClosed (φ '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image hφ.continuous).isClosed
  have hpre : φ ⁻¹' frontier (φ '' closedBall 0 1) = sphere 0 1 := by
    rw [hφ.isOpenMap.preimage_frontier_eq_frontier_preimage hφ.continuous,
      preimage_image_eq _ hφ.injective,
      frontier_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
  apply Subset.antisymm
  · intro z hz
    obtain ⟨x, _, rfl⟩ := hc.closure_eq ▸ frontier_subset_closure hz
    exact ⟨x, hpre ▸ hz, rfl⟩
  · rintro z ⟨x, hx, rfl⟩
    change x ∈ φ ⁻¹' frontier (φ '' closedBall 0 1)
    rwa [hpre]

/-- Brown's theorem constructs the actual complementary disk and its full
boundary image from the given whole chart. -/
theorem exists_complementary_disk {φ : E3 → S3} (hφ : IsOpenEmbedding φ) :
    ∃ e : Disk 3 → S3, IsClosedEmbedding e ∧
      range e = (interior (φ '' closedBall 0 1))ᶜ ∧
      e '' diskSphere 3 = φ '' sphere 0 1 := by
  obtain ⟨t, ht, Φ, hΦ, hside, hzero⟩ :=
    FlatCellHeightCollar.exists_flatCell_height_collar hφ
  obtain ⟨_, e, he, herange, heboundary⟩ :=
    exists_side_disks_of_height_collar (m := 2) (Homeomorph.refl S3) t ht Φ hΦ
  have hinterior : interior (φ '' closedBall 0 1) = {z | t z < 0} := by
    rw [← self_sdiff_frontier, frontier_chart_closedBall hφ, ← hside, ← hzero]
    ext z
    change (t z ≤ 0 ∧ ¬t z = 0) ↔ t z < 0
    constructor
    · rintro ⟨hle, hne⟩
      exact lt_of_le_of_ne hle hne
    · intro hlt
      exact ⟨hlt.le, hlt.ne⟩
  refine ⟨e, he, ?_, heboundary.trans hzero⟩
  rw [herange, hinterior]
  ext z
  change (0 ≤ t z) ↔ ¬t z < 0
  exact not_lt.symm

/-- The full first-cell parameterization is preserved by the constructed
same-sphere ambient homeomorphism. -/
theorem exists_chart_straightening {φ : E3 → S3} (hφ : IsOpenEmbedding φ) :
    ∃ H : S3 ≃ₜ S3, ∀ d : Disk 3, H (φ d.1) = lowerHemisphere 2 d := by
  obtain ⟨e₁, h₁, h₁range, h₁boundary⟩ := exists_complementary_disk hφ
  let e₀ : Disk 3 → S3 := φ ∘ Subtype.val
  have h₀ : IsClosedEmbedding e₀ :=
    (hφ.continuous.comp continuous_subtype_val).isClosedEmbedding
      (hφ.injective.comp Subtype.val_injective)
  have h₀range : range e₀ = φ '' closedBall 0 1 := by
    change range (φ ∘ Subtype.val) = _
    rw [range_comp, Subtype.range_coe]
  have h₀boundary : e₀ '' diskSphere 3 = φ '' sphere 0 1 := by
    ext z
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨d.1, hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨⟨d, sphere_subset_closedBall hd⟩, hd, rfl⟩
  have hcover : range e₀ ∪ range e₁ = univ := by
    rw [h₀range, h₁range]
    apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ interior (φ '' closedBall 0 1)
    · exact Or.inl (interior_subset hz)
    · exact Or.inr hz
  have hinter : range e₀ ∩ range e₁ = e₀ '' diskSphere 3 := by
    rw [h₀range, h₁range, h₀boundary, ← frontier_chart_closedBall hφ]
    have hc : IsClosed (φ '' closedBall 0 1) := h₀range ▸ h₀.isClosed_range
    rw [hc.frontier_eq]
    rfl
  have hboundary : e₀ '' diskSphere 3 = e₁ '' diskSphere 3 :=
    h₀boundary.trans h₁boundary.symm
  exact FlatSphereStraightening.exists_two_cell_straightening h₀ h₁ hcover hinter hboundary

/-- Exact whole-cell and whole-boundary images accompany the pointwise marking. -/
theorem exists_chart_straightening_with_images {φ : E3 → S3} (hφ : IsOpenEmbedding φ) :
    ∃ H : S3 ≃ₜ S3,
      (∀ d : Disk 3, H (φ d.1) = lowerHemisphere 2 d) ∧
      H '' (φ '' closedBall 0 1) = lowerClosedHemisphere 2 ∧
      H '' (φ '' sphere 0 1) = lowerHemisphere 2 '' diskSphere 3 := by
  obtain ⟨H, hH⟩ := exists_chart_straightening hφ
  refine ⟨H, hH, ?_, ?_⟩
  · rw [← range_lowerHemisphere_eq 2]
    ext z
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      exact ⟨⟨d, hd⟩, (hH ⟨d, hd⟩).symm⟩
    · rintro ⟨d, rfl⟩
      exact ⟨φ d.1, ⟨d.1, d.2, rfl⟩, hH d⟩
  · ext z
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      exact ⟨⟨d, sphere_subset_closedBall hd⟩, hd,
        (hH ⟨d, sphere_subset_closedBall hd⟩).symm⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨φ d.1, ⟨d.1, hd, rfl⟩, hH d⟩

end Poincare4D.WholeChartStraightening
