import HolePolarLaws
import HoleAmbientConeChart

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology

def modelOpenStar (H : ℝ × ℝ → ℝ) (j : ℝ) (r : BundleBase H j → ℝ) : Set Bundle :=
  bundleDisk H ∪ {b | ∃ z : BundleBase H j, ∃ t : ℝ, 0 < t ∧ t < r z ∧ b = bundlePolar H j (z,t)}

theorem open_modelOpenStar {H : ℝ × ℝ → ℝ} (hH : Continuous H) {j : ℝ} (hj : 0 < j)
    [Nonempty (BundleBase H j)] {r : BundleBase H j → ℝ} (hr : Continuous r)
    (hrpos : ∀ z, 0 < r z) (hrcap : ∀ z, r z < 9/8) : IsOpen (modelOpenStar H j r) := by
  let : CompactSpace (BundleBase H j) := isCompact_iff_compactSpace.mp (compact_bundleBase hH hj)
  obtain ⟨z0,_,hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hr.continuousOn
  let eps : ℝ := min (r z0/2) (1/2)
  have heps : 0 < eps := lt_min (by linarith [hrpos z0]) (by norm_num)
  have hepsc : eps < 9/8 := (min_le_right _ _).trans_lt (by norm_num)
  have hepsr : ∀ z, eps < r z := by
    intro z
    have hm : r z0 ≤ r z := hmin (mem_univ z)
    have he : eps ≤ r z0/2 := min_le_left _ _
    linarith [hrpos z0]
  let C : Set (BundleBase H j × RadiusInterval) := {a | a.2.val < r a.1}
  have hC : IsOpen C := isOpen_lt (continuous_subtype_val.comp continuous_snd) (hr.comp continuous_fst)
  have hf : Topology.IsOpenEmbedding (fun a : BundleBase H j × RadiusInterval => (bundleFromCoordinates H j a).val) :=
    (open_bundleOff hH j).isOpenEmbedding_subtypeVal.comp (bundleConeHomeomorph hH j).symm.isOpenEmbedding
  have heq : modelOpenStar H j r = {b : Bundle | bundleRadius H j b < eps} ∪
      (fun a : BundleBase H j × RadiusInterval => (bundleFromCoordinates H j a).val) '' C := by
    apply Subset.antisymm
    · rintro b (hb | ⟨z,t,ht,hrz,rfl⟩)
      · left
        rw [bundleDisk_eq_zero H hj] at hb
        change bundleRadius H j b = 0 at hb
        change bundleRadius H j b < eps
        rw [hb]
        exact heps
      · right
        refine ⟨(z,⟨t,ht,hrz.trans (hrcap z)⟩),hrz,?_⟩
        exact (bundlePolar_from H j z _).symm
    · rintro b (hb | ⟨a,ha,rfl⟩)
      · by_cases hz : bundleRadius H j b = 0
        · left
          rw [bundleDisk_eq_zero H hj]
          exact hz
        · have hp : 0 < bundleRadius H j b := lt_of_le_of_ne (bundleRadius_nonneg H j b) (Ne.symm hz)
          let b' : BundleOff H j := ⟨b,hp,hb.trans hepsc⟩
          let a := bundleToCoordinates H j b'
          have he : (bundleFromCoordinates H j a).val = b := congrArg Subtype.val (from_to_bundle H j b')
          right
          refine ⟨a.1,a.2.val,a.2.property.1,?_,?_⟩
          · exact hb.trans (hepsr a.1)
          · exact he.symm.trans (bundlePolar_from H j a.1 a.2).symm
      · right
        exact ⟨a.1,a.2.val,a.2.property.1,ha,(bundlePolar_from H j a.1 a.2).symm⟩
  rw [heq]
  exact (isOpen_lt (continuous_bundleRadius hH j) continuous_const).union (hf.isOpenMap C hC)

end Poincare4D.IdealDesign.HoleParam
