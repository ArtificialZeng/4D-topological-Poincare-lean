import R11FReturnedInterior

noncomputable section

namespace Poincare4D.R11F

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval Topology

abbrev GaugeCircle (r : ℝ) := sphere (0 : ℂ) r

private def radialPoint {r : ℝ} (hr : 0 < r) (t : unitInterval) (x : GaugeCircle r) : annulus r :=
  ⟨((1 + t.val : ℝ) : ℂ) * x.val,by
    have hpos : 0 < 1 + t.val := by linarith [t.property.1]
    change r ≤ ‖((1 + t.val : ℝ) : ℂ) * x.val‖ ∧ ‖((1 + t.val : ℝ) : ℂ) * x.val‖ ≤ 2*r
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hpos.le,mem_sphere_zero_iff_norm.mp x.property]
    constructor <;> nlinarith [t.property.1,t.property.2]⟩

private theorem radialPoint_continuous {r : ℝ} (hr : 0 < r) :
    Continuous (fun z : unitInterval × GaugeCircle r => radialPoint hr z.1 z.2) :=
  ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_subtype_val.comp continuous_fst))).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

private def gaugeTime {r : ℝ} (hr : 0 < r) (z : annulus r) : unitInterval :=
  ⟨‖z.val‖ / r - 1,by
    constructor
    · have h : 1 ≤ ‖z.val‖ / r := (le_div_iff₀ hr).mpr (by simpa using z.property.1)
      linarith
    · have h : ‖z.val‖ / r ≤ 2 := (div_le_iff₀ hr).mpr z.property.2
      linarith⟩

private def gaugeDirection {r : ℝ} (hr : 0 < r) (z : annulus r) : GaugeCircle r :=
  ⟨((r / ‖z.val‖ : ℝ) : ℂ) * z.val,by
    have hz := hr.trans_le z.property.1
    rw [mem_sphere_zero_iff_norm,norm_mul,Complex.norm_real,Real.norm_of_nonneg (div_pos hr hz).le]
    field_simp⟩

private theorem gaugeTime_continuous {r : ℝ} (hr : 0 < r) : Continuous (gaugeTime hr) :=
  (((continuous_norm.comp continuous_subtype_val).div_const r).sub continuous_const).subtype_mk _

private theorem gaugeDirection_continuous {r : ℝ} (hr : 0 < r) : Continuous (gaugeDirection hr) :=
  ((Complex.continuous_ofReal.comp (continuous_const.div (continuous_norm.comp continuous_subtype_val)
    (fun z : annulus r => (hr.trans_le z.property.1).ne'))).mul continuous_subtype_val).subtype_mk _

private theorem radial_norm {r : ℝ} (hr : 0 < r) (t : unitInterval) (x : GaugeCircle r) :
    ‖(radialPoint hr t x).val‖ = (1 + t.val)*r := by
  have hpos : 0 < 1 + t.val := by linarith [t.property.1]
  change ‖((1 + t.val : ℝ) : ℂ) * x.val‖ = _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hpos.le,mem_sphere_zero_iff_norm.mp x.property]

private theorem gaugeTime_radial {r : ℝ} (hr : 0 < r) (t : unitInterval) (x : GaugeCircle r) :
    gaugeTime hr (radialPoint hr t x) = t := by
  apply Subtype.ext
  change ‖(radialPoint hr t x).val‖ / r - 1 = t.val
  rw [radial_norm,mul_div_assoc,div_self hr.ne',mul_one]
  ring

private theorem gaugeDirection_radial {r : ℝ} (hr : 0 < r) (t : unitInterval) (x : GaugeCircle r) :
    gaugeDirection hr (radialPoint hr t x) = x := by
  apply Subtype.ext
  change ((r / ‖(radialPoint hr t x).val‖ : ℝ) : ℂ) * (((1 + t.val : ℝ) : ℂ) * x.val) = x.val
  rw [radial_norm,← mul_assoc,← Complex.ofReal_mul]
  have hpos : 0 < 1 + t.val := by linarith [t.property.1]
  have he : r / ((1 + t.val)*r) * (1 + t.val) = 1 := by field_simp
  rw [he,Complex.ofReal_one,one_mul]

/-- Exact extension of the two boundary gauge loops across the intervening
annulus. The direction is synchronized by the same radial parameter. -/
def RelativeGaugeExtension {G : Type} [TopologicalSpace G] {r : ℝ} (hr : 0 < r)
    (inner outer : C(GaugeCircle r,G)) : Prop :=
  ∃ E : C(annulus r,G), (∀ z, E (radialPoint hr 0 z) = inner z) ∧
    ∀ z, E (radialPoint hr 1 z) = outer z

/-- No nullhomotopy can be inferred merely from contractibility of the filled
disk. The peripheral gauge must match the homotopy class of the inner one. -/
theorem relativeGaugeExtension_iff_homotopic {G : Type} [TopologicalSpace G] {r : ℝ} (hr : 0 < r)
    (inner outer : C(GaugeCircle r,G)) :
    RelativeGaugeExtension hr inner outer ↔ inner.Homotopic outer := by
  constructor
  · rintro ⟨E,h₀,h₁⟩
    exact ⟨{ toContinuousMap := E.comp ⟨_,radialPoint_continuous hr⟩
             map_zero_left := h₀
             map_one_left := h₁ }⟩
  · rintro ⟨H⟩
    let E := H.toContinuousMap.comp ⟨_, (gaugeTime_continuous hr).prodMk (gaugeDirection_continuous hr)⟩
    have he (t : unitInterval) (z : GaugeCircle r) : E (radialPoint hr t z) = H (t,z) := by
      change H (gaugeTime hr (radialPoint hr t z),gaugeDirection hr (radialPoint hr t z)) = _
      rw [gaugeTime_radial,gaugeDirection_radial]
    exact ⟨E,fun z => (he 0 z).trans (H.apply_zero z),fun z => (he 1 z).trans (H.apply_one z)⟩

theorem referenceConstantGauge_compatible :
    RelativeGaugeExtension (by norm_num : 0 < (1 : ℝ))
      (ContinuousMap.const (GaugeCircle 1) (1 : Circle))
      (ContinuousMap.const (GaugeCircle 1) (1 : Circle)) :=
  ⟨ContinuousMap.const _ _,fun _ => rfl,fun _ => rfl⟩

private abbrev NonzeroReal := {x : ℝ // x ≠ 0}

/-- Opposite orientation signs at the two circles cannot be joined by a
continuous nonsingular gauge. Both prescribed circles are nonempty. -/
theorem referenceReversedGauge_incompatible :
    ¬ RelativeGaugeExtension (by norm_num : 0 < (1 : ℝ))
      (ContinuousMap.const (GaugeCircle 1) (⟨1,by norm_num⟩ : NonzeroReal))
      (ContinuousMap.const (GaugeCircle 1) (⟨-1,by norm_num⟩ : NonzeroReal)) := by
  intro h
  obtain ⟨H⟩ := (relativeGaugeExtension_iff_homotopic _ _ _).mp h
  let x : GaugeCircle 1 := ⟨1,by simp [mem_sphere_zero_iff_norm]⟩
  let f : unitInterval → ℝ := fun t => (H (t,x)).val
  have hf : Continuous f := continuous_subtype_val.comp
    (H.continuous.comp (continuous_id.prodMk continuous_const))
  have hp : (1 : ℝ) ∈ range f := ⟨0,congrArg Subtype.val (H.apply_zero x)⟩
  have hm : (-1 : ℝ) ∈ range f := ⟨1,congrArg Subtype.val (H.apply_one x)⟩
  have hz : (0 : ℝ) ∈ range f :=
    (isPreconnected_range hf).ordConnected.out hm hp ⟨by norm_num,by norm_num⟩
  obtain ⟨t,ht⟩ := hz
  exact (H (t,x)).property ht

end Poincare4D.R11F
