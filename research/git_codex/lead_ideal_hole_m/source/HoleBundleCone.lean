import HoleBundleFlow

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology

abbrev RadiusInterval := Set.Ioo (0 : ℝ) (9 / 8)
abbrev BundleBase (H : ℝ × ℝ → ℝ) (j : ℝ) := {b : Bundle // bundleRadius H j b = 1}
abbrev BundleOff (H : ℝ × ℝ → ℝ) (j : ℝ) := {b : Bundle // 0 < bundleRadius H j b ∧ bundleRadius H j b < 9 / 8}

def nonnegTime (t : ℝ) (ht : 0 ≤ t) : Nonneg := ⟨t, by change (0 : ℝ) ≤ t; exact ht⟩
def timeMul (s t : Nonneg) : Nonneg := nonnegTime (s.val * t.val) (mul_nonneg s.property t.property)

theorem bundleFlow_comp_radius (H : ℝ × ℝ → ℝ) (j : ℝ) (s t : Nonneg) (b : Bundle) (ht : 0 < t.val)
    (hfirst : t.val * bundleRadius H j b < 9 / 8)
    (hfinal : (s.val * t.val) * bundleRadius H j b < 9 / 8) :
    bundleFlow H s (bundleFlow H t b) = bundleFlow H (timeMul s t) b :=
  bundleFlow_comp H s t b ht (cutoff_inactive_of_radius H j t b hfirst)
    (cutoff_inactive_of_radius H j (timeMul s t) b hfinal)

theorem bundleFlow_one_radius (H : ℝ × ℝ → ℝ) (j : ℝ) (b : Bundle)
    (hb : bundleRadius H j b < 9 / 8) : bundleFlow H (nonnegTime 1 zero_le_one) b = b :=
  bundleFlow_one H b (by simpa [nonnegTime] using
    (cutoff_inactive_of_radius H j (nonnegTime 1 zero_le_one) b (by simpa [nonnegTime] using hb)))

def normalizeTime (H : ℝ × ℝ → ℝ) (j : ℝ) (b : Bundle) : Nonneg :=
  nonnegTime (bundleRadius H j b)⁻¹ (inv_nonneg.mpr (bundleRadius_nonneg H j b))

def bundleToCoordinates (H : ℝ × ℝ → ℝ) (j : ℝ) (b : BundleOff H j) : BundleBase H j × RadiusInterval :=
  (⟨bundleFlow H (normalizeTime H j b.val) b.val, by
    have ht : (normalizeTime H j b.val).val * bundleRadius H j b.val = 1 := inv_mul_cancel₀ b.property.1.ne'
    rw [bundleRadius_flow_of_radius H j _ _ (by rw [ht]; norm_num), ht]⟩,
    ⟨bundleRadius H j b.val, b.property⟩)

def radiusTime (r : RadiusInterval) : Nonneg := nonnegTime r.val r.property.1.le

def bundleFromCoordinates (H : ℝ × ℝ → ℝ) (j : ℝ) (p : BundleBase H j × RadiusInterval) : BundleOff H j :=
  ⟨bundleFlow H (radiusTime p.2) p.1.val, by
    have ht : (radiusTime p.2).val * bundleRadius H j p.1.val < 9 / 8 := by
      rw [p.1.property, mul_one]
      exact p.2.property.2
    rw [bundleRadius_flow_of_radius H j _ _ ht, p.1.property, mul_one]
    exact p.2.property⟩

theorem radius_fromCoordinates (H : ℝ × ℝ → ℝ) (j : ℝ) (p : BundleBase H j × RadiusInterval) :
    bundleRadius H j (bundleFromCoordinates H j p).val = p.2.val := by
  change bundleRadius H j (bundleFlow H (radiusTime p.2) p.1.val) = p.2.val
  rw [bundleRadius_flow_of_radius H j _ _ (by rw [p.1.property, mul_one]; exact p.2.property.2), p.1.property, mul_one]
  rfl

theorem from_to_bundle (H : ℝ × ℝ → ℝ) (j : ℝ) (b : BundleOff H j) :
    bundleFromCoordinates H j (bundleToCoordinates H j b) = b := by
  let s := radiusTime (bundleToCoordinates H j b).2
  let t := normalizeTime H j b.val
  have ht : 0 < t.val := inv_pos.mpr b.property.1
  have hmul : timeMul s t = nonnegTime 1 zero_le_one := by
    apply Subtype.ext
    exact mul_inv_cancel₀ b.property.1.ne'
  have hfirst : t.val * bundleRadius H j b.val < 9 / 8 := by
    change (bundleRadius H j b.val)⁻¹ * bundleRadius H j b.val < 9 / 8
    rw [inv_mul_cancel₀ b.property.1.ne']
    norm_num
  have hfinal : (s.val * t.val) * bundleRadius H j b.val < 9 / 8 := by
    change (bundleRadius H j b.val * (bundleRadius H j b.val)⁻¹) * bundleRadius H j b.val < 9 / 8
    rw [mul_inv_cancel₀ b.property.1.ne', one_mul]
    exact b.property.2
  apply Subtype.ext
  change bundleFlow H s (bundleFlow H t b.val) = b.val
  rw [bundleFlow_comp_radius H j s t b.val ht hfirst hfinal, hmul, bundleFlow_one_radius H j b.val b.property.2]

theorem to_from_bundle (H : ℝ × ℝ → ℝ) (j : ℝ) (p : BundleBase H j × RadiusInterval) :
    bundleToCoordinates H j (bundleFromCoordinates H j p) = p := by
  have hr := radius_fromCoordinates H j p
  let b := p.1.val
  let t := radiusTime p.2
  let s := normalizeTime H j (bundleFromCoordinates H j p).val
  have hs : s.val = p.2.val⁻¹ := by change (bundleRadius H j (bundleFromCoordinates H j p).val)⁻¹ = _; rw [hr]
  have hmul : timeMul s t = nonnegTime 1 zero_le_one := by
    apply Subtype.ext
    change s.val * p.2.val = 1
    rw [hs, inv_mul_cancel₀ p.2.property.1.ne']
  have hfirst : t.val * bundleRadius H j b < 9 / 8 := by
    change p.2.val * bundleRadius H j p.1.val < 9 / 8
    rw [p.1.property, mul_one]
    exact p.2.property.2
  have hfinal : (s.val * t.val) * bundleRadius H j b < 9 / 8 := by
    change (s.val * p.2.val) * bundleRadius H j p.1.val < 9 / 8
    rw [hs, inv_mul_cancel₀ p.2.property.1.ne', p.1.property]
    norm_num
  apply Prod.ext
  · apply Subtype.ext
    change bundleFlow H s (bundleFlow H t b) = b
    rw [bundleFlow_comp_radius H j s t b p.2.property.1 hfirst hfinal, hmul]
    exact bundleFlow_one_radius H j b (by change bundleRadius H j p.1.val < 9 / 8; rw [p.1.property]; norm_num)
  · apply Subtype.ext
    exact hr

theorem continuous_bundleToCoordinates {H : ℝ × ℝ → ℝ} (hH : Continuous H) (j : ℝ) :
    Continuous (bundleToCoordinates H j) := by
  have hr : Continuous (fun b : BundleOff H j => bundleRadius H j b.val) :=
    (continuous_bundleRadius hH j).comp continuous_subtype_val
  have hi : Continuous (fun b : BundleOff H j => (bundleRadius H j b.val)⁻¹) := hr.inv₀ (fun b => b.property.1.ne')
  have ht : Continuous (fun b : BundleOff H j => normalizeTime H j b.val) := hi.subtype_mk _
  have hm : Continuous (fun b : BundleOff H j => bundleFlow H (normalizeTime H j b.val) b.val) :=
    (continuous_bundleFlow hH).comp (ht.prodMk continuous_subtype_val)
  have hf : Continuous (fun b : BundleOff H j => (bundleToCoordinates H j b).1) := hm.subtype_mk _
  have hs : Continuous (fun b : BundleOff H j => (bundleToCoordinates H j b).2) := hr.subtype_mk _
  exact hf.prodMk hs

theorem continuous_bundleFromCoordinates {H : ℝ × ℝ → ℝ} (hH : Continuous H) (j : ℝ) :
    Continuous (bundleFromCoordinates H j) := by
  have ht : Continuous (fun p : BundleBase H j × RadiusInterval => radiusTime p.2) :=
    (continuous_subtype_val.comp continuous_snd).subtype_mk _
  have hb : Continuous (fun p : BundleBase H j × RadiusInterval => p.1.val) := continuous_subtype_val.comp continuous_fst
  have hc := (continuous_bundleFlow hH).comp (ht.prodMk hb)
  apply Continuous.subtype_mk
  exact hc

/-- Cone coordinates for the collar-and-disk model, away from its apex disk.
Compactness of the base and transport to the exact face rays are separate obligations. -/
def bundleConeHomeomorph {H : ℝ × ℝ → ℝ} (hH : Continuous H) (j : ℝ) :
    BundleOff H j ≃ₜ (BundleBase H j × RadiusInterval) where
  toFun := bundleToCoordinates H j
  invFun := bundleFromCoordinates H j
  left_inv := from_to_bundle H j
  right_inv := to_from_bundle H j
  continuous_toFun := continuous_bundleToCoordinates hH j
  continuous_invFun := continuous_bundleFromCoordinates hH j

end Poincare4D.IdealDesign.HoleParam
