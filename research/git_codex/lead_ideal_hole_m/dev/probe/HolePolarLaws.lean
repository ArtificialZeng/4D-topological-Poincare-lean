import HoleStarModel

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology

theorem bundlePolar_from (H : ℝ × ℝ → ℝ) (j : ℝ) (z : BundleBase H j) (r : RadiusInterval) :
    bundlePolar H j (z,r.val) = (bundleFromCoordinates H j (z,r)).val := by
  change bundleFlow H (nonnegTime (max r.val 0) _) z.val = bundleFlow H (radiusTime r) z.val
  congr 1
  exact Subtype.ext (max_eq_left r.property.1.le)

theorem bundlePolar_inj {H : ℝ × ℝ → ℝ} {j : ℝ} {z w : BundleBase H j} {r s : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) (9/8)) (hs : s ∈ Ioo (0 : ℝ) (9/8))
    (he : bundlePolar H j (z,r) = bundlePolar H j (w,s)) : z = w ∧ r = s := by
  have he' : bundleFromCoordinates H j (z,⟨r,hr⟩) = bundleFromCoordinates H j (w,⟨s,hs⟩) := by
    apply Subtype.ext
    rw [← bundlePolar_from,← bundlePolar_from]
    exact he
  have hec := congrArg (bundleToCoordinates H j) he'
  rw [to_from_bundle,to_from_bundle] at hec
  exact ⟨congrArg Prod.fst hec,congrArg (fun a : BundleBase H j × RadiusInterval => a.2.val) hec⟩

theorem bundlePolar_zero_radius (H : ℝ × ℝ → ℝ) (j : ℝ) (z : BundleBase H j) :
    bundleRadius H j (bundlePolar H j (z,0)) = 0 := radius_bundlePolar H j z le_rfl (by norm_num)

theorem bundlePolar_nonpos (H : ℝ × ℝ → ℝ) (j : ℝ) (z : BundleBase H j) {r : ℝ} (hr : r ≤ 0) :
    bundlePolar H j (z,r) = bundlePolar H j (z,0) := by
  unfold bundlePolar
  congr 1
  apply Subtype.ext
  simp [max_eq_right hr]

theorem bundlePolar_one (H : ℝ × ℝ → ℝ) (j : ℝ) (z : BundleBase H j) : bundlePolar H j (z,1) = z.val := by
  change bundleFlow H (nonnegTime (max 1 0) _) z.val = z.val
  have ht : nonnegTime (max 1 0) (le_max_right (1 : ℝ) 0) = nonnegTime 1 zero_le_one := by
    apply Subtype.ext
    norm_num
  rw [ht]
  exact bundleFlow_one_radius H j z.val (by rw [z.property]; norm_num)

end Poincare4D.IdealDesign.HoleParam
