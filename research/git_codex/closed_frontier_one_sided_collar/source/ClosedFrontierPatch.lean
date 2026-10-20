import LocalRelativeCollarPatch
import Mathlib.Topology.UnitInterval

/-! A genuine compact patch of the actual frontier, retaining the original zero slice. -/

noncomputable section
open Set Topology

namespace Poincare4D.ClosedFrontierOneSidedCollar

open LocalRelativeCollarPatch

variable {Y W : Type*} [TopologicalSpace Y] [TopologicalSpace W]
variable {φ : OpenPartialHomeomorph (ℝ × Y) W} {p : Y} {O A : Set W}
variable (b : ControlledBand φ p O)
variable (hcut : ∀ y ∈ φ.source, φ y ∈ A ↔ y.1 ≤ 0)

/-- The entire compact transverse closure, including its boundary, stays in the old source. -/
theorem closed_zero_source (z : closure b.transverse) : (0, (z : Y)) ∈ φ.source :=
  b.closedBand_source ⟨⟨by linarith [b.radius_pos], b.radius_pos.le⟩, z.property⟩

def zeroClosed (z : closure b.transverse) : frontier A :=
  ⟨φ (0, (z : Y)),
    (LocalCutFrontierSlices.mem_frontier_iff φ A hcut (closed_zero_source b z)).mpr rfl⟩

@[simp] theorem zeroClosed_apply (z : closure b.transverse) :
    (zeroClosed b hcut z : W) = φ (0, (z : Y)) := rfl

theorem zeroClosed_continuous : Continuous (zeroClosed b hcut) := by
  apply Continuous.subtype_mk
  exact φ.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_subtype_val) (closed_zero_source b)

theorem zeroClosed_injective : Function.Injective (zeroClosed b hcut) := by
  intro z z' heq
  have hφ := congrArg (fun w : frontier A => (w : W)) heq
  have hz := φ.injOn (closed_zero_source b z) (closed_zero_source b z') hφ
  exact Subtype.ext (congrArg Prod.snd hz)

theorem zeroClosed_isClosedEmbedding [T2Space W] : IsClosedEmbedding (zeroClosed b hcut) := by
  haveI : CompactSpace (closure b.transverse) := isCompact_iff_compactSpace.mp b.transverse_compact
  exact (zeroClosed_continuous b hcut).isClosedEmbedding (zeroClosed_injective b hcut)

/-- This is a subset of the actual frontier, not an abstract replacement for it. -/
def compactPatch : Set (frontier A) := range (zeroClosed b hcut)

def openPatch : Set (frontier A) := range (b.zeroFrontier A hcut)

theorem compactPatch_isCompact : IsCompact (compactPatch b hcut) := by
  haveI : CompactSpace (closure b.transverse) := isCompact_iff_compactSpace.mp b.transverse_compact
  exact isCompact_range (zeroClosed_continuous b hcut)

theorem openPatch_isOpen : IsOpen (openPatch b hcut) :=
  (b.zeroFrontier_isOpenEmbedding A hcut).isOpen_range

theorem openPatch_subset_compactPatch : openPatch b hcut ⊆ compactPatch b hcut := by
  rintro w ⟨z, rfl⟩
  exact ⟨⟨z, subset_closure z.property⟩, rfl⟩

def center : frontier A := b.zeroFrontier A hcut ⟨p, b.center_mem⟩

@[simp] theorem center_coe : (center b hcut : W) = φ (0, p) := rfl

theorem center_mem_openPatch : center b hcut ∈ openPatch b hcut :=
  ⟨⟨p, b.center_mem⟩, rfl⟩

theorem openPatch_nonempty : (openPatch b hcut).Nonempty :=
  ⟨center b hcut, center_mem_openPatch b hcut⟩

def patchHomeomorph [T2Space W] : closure b.transverse ≃ₜ compactPatch b hcut :=
  (zeroClosed_isClosedEmbedding b hcut).isEmbedding.toHomeomorph

/-- The actual inverse transverse coordinate of a point of the compact frontier patch. -/
def patchCoordinate [T2Space W] (w : compactPatch b hcut) : closure b.transverse :=
  (patchHomeomorph b hcut).symm w

@[simp] theorem zeroClosed_patchCoordinate [T2Space W] (w : compactPatch b hcut) :
    zeroClosed b hcut (patchCoordinate b hcut w) = (w : frontier A) := by
  exact congrArg Subtype.val ((patchHomeomorph b hcut).apply_symm_apply w)

theorem patchCoordinate_continuous [T2Space W] : Continuous (patchCoordinate b hcut) :=
  (patchHomeomorph b hcut).symm.continuous

/-- Membership in the open part is exactly membership of the true transverse coordinate in V. -/
theorem mem_openPatch_iff [T2Space W] (w : compactPatch b hcut) :
    (w : frontier A) ∈ openPatch b hcut ↔ (patchCoordinate b hcut w : Y) ∈ b.transverse := by
  constructor
  · rintro ⟨z, hz⟩
    have heq : zeroClosed b hcut ⟨z, subset_closure z.property⟩ =
        zeroClosed b hcut (patchCoordinate b hcut w) :=
      hz.trans (zeroClosed_patchCoordinate b hcut w).symm
    have hcoord := zeroClosed_injective b hcut heq
    simpa only [← hcoord] using z.property
  · intro hw
    refine ⟨⟨patchCoordinate b hcut w, hw⟩, ?_⟩
    exact zeroClosed_patchCoordinate b hcut w

end Poincare4D.ClosedFrontierOneSidedCollar
