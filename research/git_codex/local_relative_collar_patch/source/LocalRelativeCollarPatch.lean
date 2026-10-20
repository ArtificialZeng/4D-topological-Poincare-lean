import LocalControlledCollar
import LocalFrontierSlice

/-! The zero slice is an actual open patch of the frontier, with controlled relative collar. -/

open Set Topology

namespace Poincare4D.LocalRelativeCollarPatch

variable {Y W : Type*} [TopologicalSpace Y] [TopologicalSpace W]
variable {φ : OpenPartialHomeomorph (ℝ × Y) W} {p : Y} {O : Set W}

namespace ControlledBand

variable (b : ControlledBand φ p O) (A : Set W)
variable (hcut : ∀ y ∈ φ.source, φ y ∈ A ↔ y.1 ≤ 0)

/-- A genuine frontier-valued zero slice, using the same chart point. -/
def zeroFrontier (z : b.transverse) : frontier A :=
  ⟨b.collar (b.zero z), b.zero_mem_frontier A hcut z⟩

@[simp] theorem zeroFrontier_apply (z : b.transverse) :
    (b.zeroFrontier A hcut z : W) = φ (0, z) := rfl

/-- The zero slice is open in the actual frontier. The separate explicit slice homeomorphism
is restricted to the internally chosen transverse neighbourhood. -/
theorem zeroFrontier_isOpenEmbedding : IsOpenEmbedding (b.zeroFrontier A hcut) := by
  let j : b.transverse → LocalCutFrontierSlices.sliceSource φ :=
    fun z => ⟨z, b.coordinates_mem_source (b.zero z)⟩
  have hj : IsOpenEmbedding j :=
    (LocalCutFrontierSlices.isOpen_sliceSource φ).isOpenEmbedding_subtypeVal.of_comp j
      b.transverse_open.isOpenEmbedding_subtypeVal
  let k : LocalCutFrontierSlices.sliceTarget φ A → frontier A :=
    fun w => ⟨w, w.property.2⟩
  have hkcont : Continuous k := continuous_subtype_val.subtype_mk _
  have hkemb : IsEmbedding k :=
    IsEmbedding.of_comp hkcont continuous_subtype_val IsEmbedding.subtypeVal
  have hkrange : IsOpen (range k) := by
    have heq : range k = {w : frontier A | (w : W) ∈ φ.target} := by
      ext w
      constructor
      · rintro ⟨z, rfl⟩
        exact z.property.1
      · intro hw
        exact ⟨⟨w, hw, w.property⟩, rfl⟩
    rw [heq]
    exact LocalCutFrontierSlices.isOpen_frontierTarget φ A
  have hk : IsOpenEmbedding k := ⟨hkemb, hkrange⟩
  exact hk.comp ((LocalCutFrontierSlices.sliceHomeomorph φ A hcut).isOpenEmbedding.comp hj)

/-- The center of the chosen transverse patch remains the original zero-slice point. -/
theorem zeroFrontier_center :
    (b.zeroFrontier A hcut ⟨p, b.center_mem⟩ : W) = φ (0, p) := rfl

/-- In a Hausdorff ambient space even the ambient closure of the whole open collar image
is compact and stays in the requested open control. -/
theorem closure_range_collar_control [T2Space W] :
    IsCompact (closure (range b.collar)) ∧ closure (range b.collar) ⊆ O := by
  have hsub : range b.collar ⊆
      φ '' (Icc (-b.radius) b.radius ×ˢ closure b.transverse) := by
    rintro w ⟨z, rfl⟩
    exact ⟨b.coordinates z,
      ⟨⟨z.2.property.1.le, z.2.property.2.le⟩, subset_closure z.1.property⟩, rfl⟩
  have hcl := closure_minimal hsub b.closedBand_image_isCompact.isClosed
  exact ⟨b.closedBand_image_isCompact.of_isClosed_subset isClosed_closure hcl,
    hcl.trans b.closedBand_control⟩

end ControlledBand

/-- A local relative bicollar exists around the given zero-slice point with arbitrary open
ambient control. The positive radius and compact transverse closure are internally supplied. -/
theorem exists_local_relative_collar_patch [T2Space Y] [LocallyCompactSpace Y]
    (φ : OpenPartialHomeomorph (ℝ × Y) W) (A : Set W)
    (hcut : ∀ y ∈ φ.source, φ y ∈ A ↔ y.1 ≤ 0)
    (p : Y) (hp : (0, p) ∈ φ.source) (O : Set W) (hO : IsOpen O)
    (hpO : φ (0, p) ∈ O) :
    ∃ b : ControlledBand φ p O,
      IsOpenEmbedding b.collar ∧
      IsOpenEmbedding (b.zeroFrontier A hcut) ∧
      (∀ z : b.Domain, b.collar z ∈ O ∧
        (b.collar z ∈ A ↔ (z.2 : ℝ) ≤ 0) ∧
        (b.collar z ∈ frontier A ↔ (z.2 : ℝ) = 0)) := by
  obtain ⟨b⟩ := exists_controlledBand φ p hp O hO hpO
  exact ⟨b, b.collar_isOpenEmbedding, b.zeroFrontier_isOpenEmbedding A hcut,
    fun z => ⟨b.collar_mem_control z, b.collar_mem_iff A hcut z,
      b.collar_mem_frontier_iff A hcut z⟩⟩

/-- The relative physical-end formula is inherited on the entire actual collar, with no
additional geometric or source-safety certificate. -/
theorem exists_local_relative_collar_patch_preserving [T2Space Y] [LocallyCompactSpace Y]
    (φ : OpenPartialHomeomorph (ℝ × Y) W) (A E : Set W) (D : Set Y)
    (hcut : ∀ y ∈ φ.source, φ y ∈ A ↔ y.1 ≤ 0)
    (hphysical : ∀ y ∈ φ.source, φ y ∈ E ↔ y.2 ∈ D)
    (p : Y) (hp : (0, p) ∈ φ.source) (O : Set W) (hO : IsOpen O)
    (hpO : φ (0, p) ∈ O) :
    ∃ b : ControlledBand φ p O,
      IsOpenEmbedding b.collar ∧ IsOpenEmbedding (b.zeroFrontier A hcut) ∧
      (∀ z : b.Domain,
        (b.collar z ∈ A ↔ (z.2 : ℝ) ≤ 0) ∧
        (b.collar z ∈ frontier A ↔ (z.2 : ℝ) = 0) ∧
        (b.collar z ∈ E ↔ (z.1 : Y) ∈ D)) := by
  obtain ⟨b⟩ := exists_controlledBand φ p hp O hO hpO
  exact ⟨b, b.collar_isOpenEmbedding, b.zeroFrontier_isOpenEmbedding A hcut,
    fun z => ⟨b.collar_mem_iff A hcut z, b.collar_mem_frontier_iff A hcut z,
      b.collar_mem_physical_iff E D hphysical z⟩⟩

/-- An arbitrary actual frontier point in the chart target supplies the zero-slice center
internally; the center of the resulting frontier patch is exactly that original point. -/
theorem exists_local_relative_collar_patch_at_frontier [T2Space Y] [LocallyCompactSpace Y]
    (φ : OpenPartialHomeomorph (ℝ × Y) W) (A : Set W)
    (hcut : ∀ y ∈ φ.source, φ y ∈ A ↔ y.1 ≤ 0)
    (x : W) (hx : x ∈ φ.target) (hfront : x ∈ frontier A)
    (O : Set W) (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ b : ControlledBand φ (φ.symm x).2 O,
      (b.zeroFrontier A hcut ⟨(φ.symm x).2, b.center_mem⟩ : W) = x ∧
      IsOpenEmbedding b.collar ∧ IsOpenEmbedding (b.zeroFrontier A hcut) := by
  obtain ⟨_, hp, heq⟩ := LocalCutFrontierSlices.inverse_frontier_slice φ A hcut hx hfront
  obtain ⟨b⟩ := exists_controlledBand φ (φ.symm x).2 hp O hO (heq.symm ▸ hxO)
  exact ⟨b, heq, b.collar_isOpenEmbedding, b.zeroFrontier_isOpenEmbedding A hcut⟩

end Poincare4D.LocalRelativeCollarPatch
