import ControlledProductBands
import LocalCutFrontier

/-! A literal chart-based, uniformly controlled local relative bicollar. -/

open Set Topology

namespace Poincare4D.LocalRelativeCollarPatch

variable {Y W : Type*} [TopologicalSpace Y] [TopologicalSpace W]
variable {φ : OpenPartialHomeomorph (ℝ × Y) W} {p : Y} {O : Set W}

namespace ControlledBand

variable (b : ControlledBand φ p O)

abbrev Domain := b.transverse × Ioo (-b.radius) b.radius

/-- Original source coordinates, with the transverse and normal factors in collar order. -/
def coordinates (z : b.Domain) : ℝ × Y := (z.2, z.1)

theorem coordinates_mem_source (z : b.Domain) : b.coordinates z ∈ φ.source :=
  b.closedBand_source ⟨⟨z.2.property.1.le, z.2.property.2.le⟩,
    subset_closure z.1.property⟩

/-- The actual collar is the original chart, not a newly selected ambient map. -/
def collar (z : b.Domain) : W := φ (z.2, z.1)

@[simp] theorem collar_apply (z : b.Domain) : b.collar z = φ (z.2, z.1) := rfl

theorem coordinates_isOpenEmbedding : IsOpenEmbedding b.coordinates := by
  have hprod : IsOpenEmbedding
      (Prod.map (Subtype.val : b.transverse → Y)
        (Subtype.val : Ioo (-b.radius) b.radius → ℝ)) :=
    b.transverse_open.isOpenEmbedding_subtypeVal.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal
  exact (Homeomorph.prodComm Y ℝ).isOpenEmbedding.comp hprod

/-- Openness is into the original ambient W, not merely into the A side. -/
theorem collar_isOpenEmbedding : IsOpenEmbedding b.collar := by
  let f : b.Domain → φ.source := fun z => ⟨b.coordinates z, b.coordinates_mem_source z⟩
  have hf : IsOpenEmbedding f :=
    φ.open_source.isOpenEmbedding_subtypeVal.of_comp f b.coordinates_isOpenEmbedding
  exact φ.isOpenEmbedding_restrict.comp hf

theorem collar_mem_control (z : b.Domain) : b.collar z ∈ O := by
  exact b.closedBand_control ⟨b.coordinates z,
    ⟨⟨z.2.property.1.le, z.2.property.2.le⟩, subset_closure z.1.property⟩, rfl⟩

def zero (z : b.transverse) : b.Domain :=
  (z, ⟨0, neg_lt_zero.mpr b.radius_pos, b.radius_pos⟩)

@[simp] theorem collar_zero (z : b.transverse) : b.collar (b.zero z) = φ (0, z) := rfl

/-- The closed support control includes the transverse boundary and both normal endpoints. -/
theorem closedBand_isCompact : IsCompact (Icc (-b.radius) b.radius ×ˢ closure b.transverse) :=
  isCompact_Icc.prod b.transverse_compact

theorem closure_openBand_subset :
    closure (Ioo (-b.radius) b.radius ×ˢ b.transverse) ⊆
      Icc (-b.radius) b.radius ×ˢ closure b.transverse := by
  exact closure_minimal (Set.prod_mono Ioo_subset_Icc_self subset_closure)
    (isClosed_Icc.prod isClosed_closure)

theorem closure_openBand_source :
    closure (Ioo (-b.radius) b.radius ×ˢ b.transverse) ⊆ φ.source :=
  b.closure_openBand_subset.trans b.closedBand_source

theorem closure_openBand_control :
    φ '' closure (Ioo (-b.radius) b.radius ×ˢ b.transverse) ⊆ O :=
  (image_mono b.closure_openBand_subset).trans b.closedBand_control

theorem closedBand_image_isCompact :
    IsCompact (φ '' (Icc (-b.radius) b.radius ×ˢ closure b.transverse)) :=
  b.closedBand_isCompact.image_of_continuousOn (φ.continuousOn.mono b.closedBand_source)

/-- The actual whole-domain cut, inherited from the same given chart. -/
theorem collar_mem_iff (A : Set W)
    (hcut : ∀ y ∈ φ.source, φ y ∈ A ↔ y.1 ≤ 0) (z : b.Domain) :
    b.collar z ∈ A ↔ (z.2 : ℝ) ≤ 0 :=
  hcut (b.coordinates z) (b.coordinates_mem_source z)

/-- This uses the separately proved cut-frontier theorem, without assuming any frontier chart. -/
theorem collar_mem_frontier_iff (A : Set W)
    (hcut : ∀ y ∈ φ.source, φ y ∈ A ↔ y.1 ≤ 0) (z : b.Domain) :
    b.collar z ∈ frontier A ↔ (z.2 : ℝ) = 0 :=
  LocalCutFrontierSlices.mem_frontier_iff φ A hcut (b.coordinates_mem_source z)

theorem zero_mem_frontier (A : Set W)
    (hcut : ∀ y ∈ φ.source, φ y ∈ A ↔ y.1 ≤ 0) (z : b.transverse) :
    b.collar (b.zero z) ∈ frontier A :=
  (b.collar_mem_frontier_iff A hcut (b.zero z)).mpr rfl

/-- A relative physical end is preserved for the entire open collar, including both sides. -/
theorem collar_mem_physical_iff (E : Set W) (D : Set Y)
    (hphysical : ∀ y ∈ φ.source, φ y ∈ E ↔ y.2 ∈ D) (z : b.Domain) :
    b.collar z ∈ E ↔ (z.1 : Y) ∈ D :=
  hphysical (b.coordinates z) (b.coordinates_mem_source z)

end ControlledBand

end Poincare4D.LocalRelativeCollarPatch
