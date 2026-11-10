import HoleAmbientConeChart
import HolePlacedSets
import HoleStarModel

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead

/-- The open cone-coordinate image is precisely the ambient neighbourhood with
the placed disk removed. -/
theorem ambient_cone_image {H : ℝ × ℝ → ℝ} {j : ℝ} (hj : 0 < j)
    (q : List Step) (st : Step) {B : Set Bundle} (hDB : bundleDisk H ⊆ B)
    (hcap : B ⊆ {b : Bundle | bundleRadius H j b < 9/8})
    (hi : Topology.IsOpenEmbedding (B.domRestrict (placedBundle q st))) :
    ambientConeMap H j (placedBundle q st) '' bundleConeRegion H j B =
      (placedBundle q st '' B) \ placedDisk (q ++ [st]) H := by
  rw [image_ambientConeMap H j B hcap]
  ext x
  constructor
  · rintro ⟨b,⟨hb,hpos⟩,rfl⟩
    refine ⟨⟨b,hb,rfl⟩,?_⟩
    rw [bundleDisk_preimage q st H hDB hi hb,bundleDisk_eq_zero H hj]
    exact hpos.ne'
  · rintro ⟨⟨b,hb,rfl⟩,hn⟩
    have hn0 : bundleRadius H j b ≠ 0 := by
      rw [bundleDisk_preimage q st H hDB hi hb,bundleDisk_eq_zero H hj] at hn
      exact hn
    exact ⟨b,⟨hb,lt_of_le_of_ne (bundleRadius_nonneg H j b) (Ne.symm hn0)⟩,rfl⟩

/-- A homeomorphism from the actual punctured ambient neighbourhood to an open
subset of the compact-base product with positive radius. -/
theorem ambient_cone_homeomorph {H : ℝ × ℝ → ℝ} (hH : Continuous H) {j : ℝ} (hj : 0 < j)
    (q : List Step) (st : Step) {B : Set Bundle} (hB : IsOpen B) (hDB : bundleDisk H ⊆ B)
    (hcap : B ⊆ {b : Bundle | bundleRadius H j b < 9/8})
    (hi : Topology.IsOpenEmbedding (B.domRestrict (placedBundle q st))) :
    Nonempty (↥((placedBundle q st '' B) \ placedDisk (q ++ [st]) H) ≃ₜ ↥(bundleConeRegion H j B)) := by
  have he := open_ambientConeMap hH j hB hi
  have hr : range ((bundleConeRegion H j B).domRestrict (ambientConeMap H j (placedBundle q st))) =
      (placedBundle q st '' B) \ placedDisk (q ++ [st]) H := by
    rw [← ambient_cone_image hj q st hDB hcap hi]
    exact Set.range_restrict _ _
  exact ⟨(he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)).symm⟩

end Poincare4D.IdealDesign.HoleParam
