import HoleBundleStar

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead

theorem bundleHole_iff_height {H : ℝ × ℝ → ℝ} (hH : Continuous H) {j m : ℝ} (hj : 0 < j)
    (hEdge : ∀ p ∈ truncEdge 2, H p = m) (z : BundleBase H j) (r : RadiusInterval) :
    (bundleFromCoordinates H j (z,r)).val ∈ bundleHole (m-j) (m+j) ↔ r.val ≤ bundleHoleHeight H j m z := by
  obtain ⟨_,hb,hspec⟩ := bundleHoleHeight_spec hH hj hEdge
  have he : bundlePolar H j (z,r.val) = (bundleFromCoordinates H j (z,r)).val := by
    change bundleFlow H (nonnegTime (max r.val 0) _) z.val = bundleFlow H (radiusTime r) z.val
    congr 1
    exact Subtype.ext (max_eq_left r.property.1.le)
  constructor
  · intro hh
    have hN : bundleRadius H j (bundleFromCoordinates H j (z,r)).val ≤ 1 := bundleHole_radius_le_one hj hEdge hh
    rw [radius_fromCoordinates] at hN
    exact ((hspec z r.val).mp ⟨⟨r.property.1.le,hN⟩,Or.inr (he.symm ▸ hh)⟩).2
  · intro hr
    have hs := (hspec z r.val).mpr ⟨r.property.1.le,hr⟩
    have hm := hs.2.resolve_left r.property.1.ne'
    rw [he] at hm
    exact hm

theorem bundleHoleHeight_face {H : ℝ × ℝ → ℝ} (hH : Continuous H) {j m : ℝ} (hj : 0 < j)
    (hEdge : ∀ p ∈ truncEdge 2, H p = m) (z : BundleBase H j)
    (hz : z.val ∈ bundleHole (m-j) (m+j)) : bundleHoleHeight H j m z = 1 := by
  have hp : bundlePolar H j (z,1) = z.val := by
    change bundleFlow H (nonnegTime (max 1 0) _) z.val = z.val
    have ht : nonnegTime (max 1 0) (le_max_right (1 : ℝ) 0) = nonnegTime 1 zero_le_one := by
      apply Subtype.ext
      norm_num
    rw [ht]
    exact bundleFlow_one_radius H j z.val (by rw [z.property]; norm_num)
  obtain ⟨_,hb,hspec⟩ := bundleHoleHeight_spec hH hj hEdge
  apply le_antisymm (hb z).2
  exact ((hspec z 1).mp ⟨by norm_num,Or.inr (hp.symm ▸ hz)⟩).2

/-- Any sufficiently small gauge neighbourhood lies in a prescribed open
neighbourhood of the disk, uniformly in direction. -/
theorem disk_radius_proper {H : ℝ × ℝ → ℝ} (hH : Continuous H) {j : ℝ} (hj : 0 < j)
    {B : Set Bundle} (hB : IsOpen B) (hDB : bundleDisk H ⊆ B) :
    ∃ eps : ℝ, 0 < eps ∧ eps ≤ 1 ∧ ∀ b : Bundle, bundleRadius H j b < eps → b ∈ B := by
  apply exists_small_radius_in_neighbourhood hH hj hB
  rw [← bundleDisk_eq_zero H hj]
  exact hDB

end Poincare4D.IdealDesign.HoleParam
