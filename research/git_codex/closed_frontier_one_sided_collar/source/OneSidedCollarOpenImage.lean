import ClosedOneSidedCollar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The open part of the closed collar has a genuinely open image in A. -/

noncomputable section
open Set Topology

namespace Poincare4D.ClosedFrontierOneSidedCollar

open LocalRelativeCollarPatch

variable {Y W : Type*} [TopologicalSpace Y] [TopologicalSpace W] [T2Space W]
variable {φ : OpenPartialHomeomorph (ℝ × Y) W} {p : Y} {O A : Set W}
variable (b : ControlledBand φ p O)
variable (hcut : ∀ y ∈ φ.source, φ y ∈ A ↔ y.1 ≤ 0)

def openCollarPart : Set (CollarDomain b hcut) :=
  {z | (z.1 : frontier A) ∈ openPatch b hcut ∧ (z.2 : ℝ) < 1}

def openStrip : Set (ℝ × Y) := Ioo (-(b.radius / 2)) (b.radius / 2) ×ˢ b.transverse

theorem openStrip_isOpen : IsOpen (openStrip b) := isOpen_Ioo.prod b.transverse_open

theorem openStrip_source : openStrip b ⊆ φ.source := by
  rintro ⟨s, z⟩ ⟨hs, hz⟩
  apply b.closedBand_source
  exact ⟨⟨by linarith [hs.1, b.radius_pos], by linarith [hs.2, b.radius_pos]⟩,
    subset_closure hz⟩

/-- The exact image identity, with openness supplied by an actual ambient open strip.
The negative half of that strip is exactly the time range [0,1). -/
theorem openCollarPart_image :
    oneSidedCollar b hcut '' openCollarPart b hcut =
      Subtype.val ⁻¹' (φ '' openStrip b) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨collarCoordinates b hcut z, ?_, rfl⟩
    refine ⟨⟨?_, ?_⟩, (mem_openPatch_iff b hcut z.1).mp hz.1⟩
    · dsimp [collarCoordinates, normalTime]
      nlinarith [b.radius_pos, hz.2]
    · change normalTime b z.2 < b.radius / 2
      linarith [normalTime_nonpos b z.2, b.radius_pos]
  · rintro ⟨⟨s, y⟩, hsy, hφ⟩
    have hsource := openStrip_source b hsy
    have hsnonpos : s ≤ 0 := (hcut _ hsource).mp (hφ.symm ▸ w.property)
    have hhalf : 0 < b.radius / 2 := by linarith [b.radius_pos]
    have htime0 : 0 ≤ (-s) / (b.radius / 2) := div_nonneg (neg_nonneg.mpr hsnonpos) hhalf.le
    have htime1 : (-s) / (b.radius / 2) < 1 := by
      apply (div_lt_one hhalf).mpr
      linarith [hsy.1.1]
    let z : closure b.transverse := ⟨y, subset_closure hsy.2⟩
    let k : compactPatch b hcut := patchHomeomorph b hcut z
    have hkcoord : patchCoordinate b hcut k = z :=
      (patchHomeomorph b hcut).symm_apply_apply z
    let t : Icc (0 : ℝ) 1 := ⟨(-s) / (b.radius / 2), htime0, htime1.le⟩
    refine ⟨(k, t), ⟨?_, htime1⟩, ?_⟩
    · apply (mem_openPatch_iff b hcut k).mpr
      rw [hkcoord]
      exact hsy.2
    · apply Subtype.ext
      change φ (normalTime b t, (patchCoordinate b hcut k : Y)) = (w : W)
      rw [hkcoord]
      have ht : normalTime b t = s := by
        change -(b.radius / 2) * ((-s) / (b.radius / 2)) = s
        field_simp [ne_of_gt b.radius_pos]
        <;> ring
      rw [ht]
      exact hφ

/-- This is actual relative openness in A, not an inference from closed embeddedness. -/
theorem oneSidedCollar_openPart_isOpen :
    IsOpen (oneSidedCollar b hcut '' openCollarPart b hcut) := by
  rw [openCollarPart_image b hcut]
  exact (φ.isOpen_image_of_subset_source (openStrip_isOpen b) (openStrip_source b)).preimage
    continuous_subtype_val

/-- The open image includes the original frontier point, at time zero. -/
theorem center_mem_openCollarImage (hA : IsClosed A) :
    frontierInA hA (center b hcut) ∈
      oneSidedCollar b hcut '' openCollarPart b hcut := by
  let k : compactPatch b hcut :=
    ⟨center b hcut, openPatch_subset_compactPatch b hcut (center_mem_openPatch b hcut)⟩
  refine ⟨(k, ⟨0, by norm_num, by norm_num⟩), ⟨center_mem_openPatch b hcut, by norm_num⟩, ?_⟩
  exact oneSidedCollar_zero b hcut hA k

end Poincare4D.ClosedFrontierOneSidedCollar
