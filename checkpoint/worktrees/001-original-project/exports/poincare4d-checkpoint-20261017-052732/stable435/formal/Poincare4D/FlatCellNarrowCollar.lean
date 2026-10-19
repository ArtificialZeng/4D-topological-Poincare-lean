import Poincare4D.FlatCellHeightCollar

/-!
# Adjustable actual height collars of collared flat cells

Scaling the constructed global height narrows its closed collar band without
changing the actual unit closed cell or its boundary. The product collar is
constructed with radius `1 + w*s`, rather than assumed to exist.
-/

noncomputable section

namespace Poincare4D.FlatCellNarrowCollar

open Set Metric Topology
open DifferentialGeometry.Topology
open FlatCellHeightCollar

universe u v

/-- Scaling the previously constructed global height leaves its zero level and
its nonpositive side unchanged. -/
def narrowFlatCellHeight {E : Type u} [NormedAddCommGroup E]
    {Z : Type v} [TopologicalSpace Z] {φ : E → Z}
    (hφ : IsOpenEmbedding φ) (w : ℝ) (z : Z) : ℝ :=
  flatCellHeight hφ z / (2 * w)

/-- The narrowed height band has exactly the requested radial width. -/
theorem heightProfile_div_mem_band_iff {w : ℝ} (hw : 0 < w) (hwHalf : w ≤ 1 / 2)
    (r : ℝ) : heightProfile r / (2 * w) ∈ Icc (-1 : ℝ) 1 ↔
      r ∈ Icc (1 - w) (1 + w) := by
  have hden : 0 < 2 * w := by positivity
  simp only [mem_Icc, le_div_iff₀ hden, div_le_iff₀ hden, heightProfile,
    le_min_iff, min_le_iff]
  constructor
  · rintro ⟨⟨-, hlo⟩, hhi | hhi⟩
    · linarith
    · constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    exact ⟨⟨by linarith, by linarith⟩, Or.inr (by linarith)⟩

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable {Z : Type v} [TopologicalSpace Z] [T2Space Z]

omit [NormedSpace ℝ E] [ProperSpace E] [T2Space Z] in
@[simp] theorem narrowFlatCellHeight_apply {φ : E → Z} (hφ : IsOpenEmbedding φ)
    (w : ℝ) (x : E) : narrowFlatCellHeight hφ w (φ x) = heightProfile ‖x‖ / (2 * w) := by
  rw [narrowFlatCellHeight, flatCellHeight_apply]

omit [NormedSpace ℝ E] in
/-- Continuity is inherited from the actual global height construction. -/
theorem continuous_narrowFlatCellHeight {φ : E → Z} (hφ : IsOpenEmbedding φ) (w : ℝ) :
    Continuous (narrowFlatCellHeight hφ w) :=
  (continuous_flatCellHeight hφ).div_const (2 * w)

omit [NormedSpace ℝ E] [ProperSpace E] [T2Space Z] in
/-- Narrowing preserves the exact given unit closed cell. -/
theorem narrowFlatCellHeight_nonpos_set {φ : E → Z} (hφ : IsOpenEmbedding φ)
    {w : ℝ} (hw : 0 < w) :
    {z | narrowFlatCellHeight hφ w z ≤ 0} = φ '' closedBall 0 1 := by
  rw [← flatCellHeight_nonpos_set hφ]
  ext z
  change flatCellHeight hφ z / (2 * w) ≤ 0 ↔ flatCellHeight hφ z ≤ 0
  rw [div_le_iff₀ (by positivity : 0 < 2 * w)]
  simp only [zero_mul]

omit [NormedSpace ℝ E] [ProperSpace E] [T2Space Z] in
/-- Narrowing preserves the actual unit-sphere boundary. -/
theorem narrowFlatCellHeight_zero_set {φ : E → Z} (hφ : IsOpenEmbedding φ)
    {w : ℝ} (hw : 0 < w) :
    {z | narrowFlatCellHeight hφ w z = 0} = φ '' sphere 0 1 := by
  rw [← flatCellHeight_zero_set hφ]
  ext z
  change flatCellHeight hφ z / (2 * w) = 0 ↔ flatCellHeight hφ z = 0
  rw [div_eq_zero_iff]
  simp only [ne_of_gt (by positivity : 0 < 2 * w), or_false]

omit [NormedSpace ℝ E] [ProperSpace E] [T2Space Z] in
/-- The narrowed closed band is precisely the actual chart annulus. -/
theorem narrowFlatCellHeight_band_set {φ : E → Z} (hφ : IsOpenEmbedding φ)
    {w : ℝ} (hw : 0 < w) (hwHalf : w ≤ 1 / 2) :
    {z | narrowFlatCellHeight hφ w z ∈ Icc (-1 : ℝ) 1} =
      φ '' {x : E | ‖x‖ ∈ Icc (1 - w) (1 + w)} := by
  ext z
  constructor
  · intro hz
    by_cases hzr : z ∈ range φ
    · obtain ⟨x, rfl⟩ := hzr
      change narrowFlatCellHeight hφ w (φ x) ∈ Icc (-1 : ℝ) 1 at hz
      rw [narrowFlatCellHeight_apply, heightProfile_div_mem_band_iff hw hwHalf] at hz
      exact ⟨x, hz, rfl⟩
    · have ht : flatCellHeight hφ z = 2 := by simp [flatCellHeight, hzr]
      change flatCellHeight hφ z / (2 * w) ∈ Icc (-1 : ℝ) 1 at hz
      rw [ht] at hz
      have hh := (div_le_iff₀ (by positivity : 0 < 2 * w)).mp hz.2
      linarith
  · rintro ⟨x, hx, rfl⟩
    change narrowFlatCellHeight hφ w (φ x) ∈ Icc (-1 : ℝ) 1
    rwa [narrowFlatCellHeight_apply, heightProfile_div_mem_band_iff hw hwHalf]

/-- Affine radius coordinates for a collar of positive width w. -/
def narrowHeightRadiusHomeomorph (w : ℝ) (hw : 0 < w) :
    SuspensionInterval ≃ₜ Icc (1 - w) (1 + w) where
  toFun s := ⟨1 + w * (s : ℝ), by
    have hs := s.property
    constructor <;> nlinarith [hs.1, hs.2]⟩
  invFun r := ⟨((r : ℝ) - 1) / w, by
    have hr := r.property
    constructor
    · rw [le_div_iff₀ hw]
      linarith [hr.1]
    · rw [div_le_iff₀ hw]
      linarith [hr.2]⟩
  left_inv s := by
    apply Subtype.ext
    dsimp
    field_simp
    ring
  right_inv r := by
    apply Subtype.ext
    dsimp
    field_simp
    ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.add (continuous_const.mul continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.sub continuous_const).div_const w

/-- The actual narrow chart annulus parameterizes the entire narrow band. -/
def narrowHeightBandChart {φ : E → Z} (hφ : IsOpenEmbedding φ)
    (w : ℝ) (hw : 0 < w) (hwHalf : w ≤ 1 / 2) :
    {x : E | ‖x‖ ∈ Icc (1 - w) (1 + w)} ≃ₜ
      {z : Z | narrowFlatCellHeight hφ w z ∈ Icc (-1 : ℝ) 1} := by
  let Q : Set E := {x | ‖x‖ ∈ Icc (1 - w) (1 + w)}
  have hQ : IsCompact Q := by
    apply (isCompact_closedBall (0 : E) (1 + w)).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm)
    exact fun x hx => mem_closedBall_zero_iff.mpr hx.2
  let : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  let f : Q → {z : Z | narrowFlatCellHeight hφ w z ∈ Icc (-1 : ℝ) 1} := fun x =>
    ⟨φ x, by
      change narrowFlatCellHeight hφ w (φ x) ∈ Icc (-1 : ℝ) 1
      rw [narrowFlatCellHeight_apply, heightProfile_div_mem_band_iff hw hwHalf]
      exact x.property⟩
  have hf : Continuous f := (hφ.continuous.comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (hφ.injective (congrArg Subtype.val hxy))
  have hsurj : Function.Surjective f := by
    intro z
    have hz : z.1 ∈ φ '' Q := by
      rw [← narrowFlatCellHeight_band_set hφ hw hwHalf]
      exact z.property
    obtain ⟨x, hx, heq⟩ := hz
    exact ⟨⟨x, hx⟩, Subtype.ext heq⟩
  exact (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hf hf.isClosedMap

omit [NormedSpace ℝ E] in
@[simp] theorem narrowHeightBandChart_apply {φ : E → Z} (hφ : IsOpenEmbedding φ)
    (w : ℝ) (hw : 0 < w) (hwHalf : w ≤ 1 / 2)
    (x : {x : E | ‖x‖ ∈ Icc (1 - w) (1 + w)}) :
    (narrowHeightBandChart hφ w hw hwHalf x : Z) = φ x := rfl

/-- A genuine spherical product collar of adjustable width. -/
def narrowFlatCellHeightCollar {φ : E → Z} (hφ : IsOpenEmbedding φ)
    (w : ℝ) (hw : 0 < w) (hwHalf : w ≤ 1 / 2) :
    (sphere (0 : E) 1 × SuspensionInterval) ≃ₜ
      {z : Z | narrowFlatCellHeight hφ w z ∈ Icc (-1 : ℝ) 1} :=
  (((Homeomorph.refl (sphere (0 : E) 1)).prodCongr
      (narrowHeightRadiusHomeomorph w hw)).trans
    (sphereProdIccHomeomorphAnnulus (1 - w) (1 + w) (by linarith))).trans
      (narrowHeightBandChart hφ w hw hwHalf)

@[simp] theorem narrowFlatCellHeightCollar_apply {φ : E → Z} (hφ : IsOpenEmbedding φ)
    (w : ℝ) (hw : 0 < w) (hwHalf : w ≤ 1 / 2)
    (p : sphere (0 : E) 1 × SuspensionInterval) :
    (narrowFlatCellHeightCollar hφ w hw hwHalf p : Z) =
      φ ((1 + w * (p.2 : ℝ)) • (p.1 : E)) := rfl

/-- The interval coordinate equals the actual narrowed global height. -/
theorem narrowFlatCellHeightCollar_height {φ : E → Z} (hφ : IsOpenEmbedding φ)
    (w : ℝ) (hw : 0 < w) (hwHalf : w ≤ 1 / 2)
    (p : sphere (0 : E) 1 × SuspensionInterval) :
    narrowFlatCellHeight hφ w (narrowFlatCellHeightCollar hφ w hw hwHalf p).1 =
      (p.2 : ℝ) := by
  rw [narrowFlatCellHeightCollar_apply, narrowFlatCellHeight_apply]
  have hs := p.2.property
  have hrpos : 0 < 1 + w * (p.2 : ℝ) := by nlinarith [hs.1]
  rw [norm_smul, Real.norm_of_nonneg hrpos.le,
    mem_sphere_zero_iff_norm.mp p.1.property, mul_one]
  rw [heightProfile, min_eq_right (by nlinarith [hs.2])]
  field_simp
  ring

/-- All actual narrow height-collar data, including the exact width-controlled
annulus needed to establish regularity of its complete closed band. -/
theorem exists_narrow_flatCell_height_collar {φ : E → Z} (hφ : IsOpenEmbedding φ)
    {w : ℝ} (hw : 0 < w) (hwHalf : w ≤ 1 / 2) :
    ∃ t : Z → ℝ, Continuous t ∧
      ∃ Φ : (sphere (0 : E) 1 × SuspensionInterval) ≃ₜ
          {z : Z | t z ∈ Icc (-1 : ℝ) 1},
        (∀ p, t (Φ p).1 = (p.2 : ℝ)) ∧
        {z | t z ≤ 0} = φ '' closedBall 0 1 ∧
        {z | t z = 0} = φ '' sphere 0 1 ∧
        {z | t z ∈ Icc (-1 : ℝ) 1} =
          φ '' {x : E | ‖x‖ ∈ Icc (1 - w) (1 + w)} :=
  ⟨narrowFlatCellHeight hφ w, continuous_narrowFlatCellHeight hφ w,
    narrowFlatCellHeightCollar hφ w hw hwHalf,
    narrowFlatCellHeightCollar_height hφ w hw hwHalf,
    narrowFlatCellHeight_nonpos_set hφ hw,
    narrowFlatCellHeight_zero_set hφ hw,
    narrowFlatCellHeight_band_set hφ hw hwHalf⟩

end Poincare4D.FlatCellNarrowCollar
