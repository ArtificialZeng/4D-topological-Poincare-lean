import HoleConeAmbient

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology

def bundleConeRegion (H : ℝ × ℝ → ℝ) (j : ℝ) (B : Set Bundle) : Set (BundleBase H j × RadiusInterval) :=
  {p | (bundleFromCoordinates H j p).val ∈ B}

theorem open_bundleOff {H : ℝ × ℝ → ℝ} (hH : Continuous H) (j : ℝ) :
    IsOpen {b : Bundle | 0 < bundleRadius H j b ∧ bundleRadius H j b < 9/8} :=
  (isOpen_lt continuous_const (continuous_bundleRadius hH j)).inter
    (isOpen_lt (continuous_bundleRadius hH j) continuous_const)

theorem open_bundleConeRegion {H : ℝ × ℝ → ℝ} (hH : Continuous H) (j : ℝ)
    {B : Set Bundle} (hB : IsOpen B) : IsOpen (bundleConeRegion H j B) :=
  hB.preimage (continuous_subtype_val.comp (continuous_bundleFromCoordinates hH j))

def ambientConeMap (H : ℝ × ℝ → ℝ) (j : ℝ) (F : Bundle → Poincare4D.BingShrinking.Whitehead.Ambient)
    (p : BundleBase H j × RadiusInterval) : Poincare4D.BingShrinking.Whitehead.Ambient :=
  F (bundleFromCoordinates H j p).val

/-- The actual open bundle chart transports the model product coordinates to an
open ambient set off its zero-radius disk. -/
theorem open_ambientConeMap {H : ℝ × ℝ → ℝ} (hH : Continuous H) (j : ℝ)
    {B : Set Bundle} (hB : IsOpen B) {F : Bundle → Poincare4D.BingShrinking.Whitehead.Ambient}
    (hF : Topology.IsOpenEmbedding (B.domRestrict F)) :
    Topology.IsOpenEmbedding ((bundleConeRegion H j B).domRestrict (ambientConeMap H j F)) := by
  have hf : Topology.IsOpenEmbedding (fun p : BundleBase H j × RadiusInterval =>
      (bundleFromCoordinates H j p).val) :=
    (open_bundleOff hH j).isOpenEmbedding_subtypeVal.comp (bundleConeHomeomorph hH j).symm.isOpenEmbedding
  have hm : Set.MapsTo (fun p : BundleBase H j × RadiusInterval =>
      (bundleFromCoordinates H j p).val) (bundleConeRegion H j B) B := fun _ hp => hp
  exact hF.comp (hf.restrict hm (open_bundleConeRegion hH j hB))

theorem image_ambientConeMap (H : ℝ × ℝ → ℝ) (j : ℝ)
    (B : Set Bundle) (hcap : B ⊆ {b : Bundle | bundleRadius H j b < 9/8})
    (F : Bundle → Poincare4D.BingShrinking.Whitehead.Ambient) :
    ambientConeMap H j F '' bundleConeRegion H j B = F '' {b : Bundle | b ∈ B ∧ 0 < bundleRadius H j b} := by
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨(bundleFromCoordinates H j p).val,⟨hp,(bundleFromCoordinates H j p).property.1⟩,rfl⟩
  · rintro _ ⟨b,⟨hb,hpos⟩,rfl⟩
    let b' : BundleOff H j := ⟨b,hpos,hcap hb⟩
    refine ⟨bundleToCoordinates H j b',?_,?_⟩
    · change (bundleFromCoordinates H j (bundleToCoordinates H j b')).val ∈ B
      rw [from_to_bundle]
      exact hb
    · change F (bundleFromCoordinates H j (bundleToCoordinates H j b')).val = F b
      rw [from_to_bundle]

end Poincare4D.IdealDesign.HoleParam
