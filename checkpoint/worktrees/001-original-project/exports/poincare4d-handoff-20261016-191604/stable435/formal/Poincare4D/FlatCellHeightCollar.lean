import DifferentialGeometry.Topology.ClosedBall.AnnulusHomeomorph
import DifferentialGeometry.Topology.Sphere.SphereSuspension

/-!
# Actual height functions and height collars around collared flat cells

The chart is an open embedding of the entire Euclidean space. The height is
constructed by a radial profile inside the chart and the constant two outside.
Compact chart balls and extension by a constant supply its global continuity.
-/

noncomputable section

namespace Poincare4D.FlatCellHeightCollar

open Set Metric Topology
open DifferentialGeometry.Topology

universe u v

/-- A bounded-above radial height profile, with the unit sphere at height zero. -/
def heightProfile (r : ℝ) : ℝ := min 2 (2 * (r - 1))

@[simp] theorem heightProfile_le_zero_iff (r : ℝ) : heightProfile r ≤ 0 ↔ r ≤ 1 := by
  simp only [heightProfile, min_le_iff]
  constructor
  · rintro (h | h) <;> linarith
  · intro h
    exact Or.inr (by linarith)

@[simp] theorem heightProfile_eq_zero_iff (r : ℝ) : heightProfile r = 0 ↔ r = 1 := by
  by_cases hr : r ≤ 2
  · rw [heightProfile, min_eq_right (by linarith)]
    constructor <;> intro h <;> linarith
  · rw [heightProfile, min_eq_left (by linarith)]
    constructor <;> intro h <;> linarith

@[simp] theorem heightProfile_mem_band_iff (r : ℝ) :
    heightProfile r ∈ Icc (-1 : ℝ) 1 ↔ r ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
  simp only [heightProfile, mem_Icc, le_min_iff, min_le_iff]
  constructor
  · rintro ⟨⟨-, hlo⟩, hhi | hhi⟩
    · linarith
    · constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    exact ⟨⟨by norm_num, by linarith⟩, Or.inr (by linarith)⟩

theorem heightProfile_eq_two_of_two_le {r : ℝ} (hr : 2 ≤ r) : heightProfile r = 2 :=
  min_eq_left (by linarith)

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable {Z : Type v} [TopologicalSpace Z] [T2Space Z]

/-- The actual global radial height for an entire-space open chart. -/
def flatCellHeight {φ : E → Z} (hφ : IsOpenEmbedding φ) (z : Z) : ℝ := by
  classical
  exact if hz : z ∈ range φ then
    heightProfile ‖hφ.isEmbedding.toHomeomorph.symm ⟨z, hz⟩‖ else 2

omit [NormedSpace ℝ E] [ProperSpace E] [T2Space Z] in
@[simp] theorem flatCellHeight_apply {φ : E → Z} (hφ : IsOpenEmbedding φ) (x : E) :
    flatCellHeight hφ (φ x) = heightProfile ‖x‖ := by
  classical
  have hx : φ x ∈ range φ := mem_range_self x
  have heq : hφ.isEmbedding.toHomeomorph.symm ⟨φ x, hx⟩ = x :=
    hφ.isEmbedding.toHomeomorph.symm_apply_apply x
  simp only [flatCellHeight, dite_eq_left hx, heq]

omit [NormedSpace ℝ E] [ProperSpace E] [T2Space Z] in
theorem flatCellHeight_eq_two_of_not_mem_ball {φ : E → Z} (hφ : IsOpenEmbedding φ)
    {z : Z} (hz : z ∉ φ '' ball 0 2) : flatCellHeight hφ z = 2 := by
  classical
  by_cases hzr : z ∈ range φ
  · obtain ⟨x, rfl⟩ := hzr
    rw [flatCellHeight_apply]
    apply heightProfile_eq_two_of_two_le
    have hx : ¬ ‖x‖ < 2 := fun hx => hz ⟨x, mem_ball_zero_iff.mpr hx, rfl⟩
    exact not_lt.mp hx
  · simp only [flatCellHeight, dite_eq_right hzr]

omit [NormedSpace ℝ E] in
/-- Compact chart balls make the globally defined height continuous even at
points outside the chart image. -/
theorem continuous_flatCellHeight {φ : E → Z} (hφ : IsOpenEmbedding φ) :
    Continuous (flatCellHeight hφ) := by
  classical
  have hRange : ContinuousOn (flatCellHeight hφ) (range φ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (range φ).domRestrict (flatCellHeight hφ) = fun z : range φ =>
        heightProfile ‖hφ.isEmbedding.toHomeomorph.symm z‖ := by
      funext z
      simp only [domRestrict_apply, flatCellHeight, dite_eq_left z.property]
    rw [heq]
    exact continuous_const.min (continuous_const.mul
      ((continuous_norm.comp hφ.isEmbedding.toHomeomorph.symm.continuous).sub continuous_const))
  have hC : IsClosed (φ '' closedBall 0 2) :=
    ((isCompact_closedBall (0 : E) 2).image hφ.continuous).isClosed
  have hD : IsClosed (φ '' ball 0 2)ᶜ := (hφ.isOpenMap _ isOpen_ball).isClosed_compl
  have hCover : (φ '' closedBall 0 2) ∪ (φ '' ball 0 2)ᶜ = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ φ '' ball 0 2
    · exact Or.inl ((image_mono ball_subset_closedBall) hz)
    · exact Or.inr hz
  have hcontC := hRange.mono (image_subset_range φ (closedBall 0 2))
  have hcontD : ContinuousOn (flatCellHeight hφ) (φ '' ball 0 2)ᶜ :=
    continuousOn_const.congr (fun z hz => flatCellHeight_eq_two_of_not_mem_ball hφ hz)
  have hcont := hcontC.union_of_isClosed hcontD hC hD
  rwa [hCover, continuousOn_univ] at hcont

omit [NormedSpace ℝ E] [ProperSpace E] [T2Space Z] in
/-- The nonpositive side is precisely the given actual closed cell. -/
theorem flatCellHeight_nonpos_set {φ : E → Z} (hφ : IsOpenEmbedding φ) :
    {z | flatCellHeight hφ z ≤ 0} = φ '' closedBall 0 1 := by
  ext z
  constructor
  · intro hz
    by_cases hzr : z ∈ range φ
    · obtain ⟨x, rfl⟩ := hzr
      change flatCellHeight hφ (φ x) ≤ 0 at hz
      rw [flatCellHeight_apply, heightProfile_le_zero_iff] at hz
      exact ⟨x, mem_closedBall_zero_iff.mpr hz, rfl⟩
    · have ht : flatCellHeight hφ z = 2 := by simp [flatCellHeight, hzr]
      change flatCellHeight hφ z ≤ 0 at hz
      linarith
  · rintro ⟨x, hx, rfl⟩
    change flatCellHeight hφ (φ x) ≤ 0
    rw [flatCellHeight_apply, heightProfile_le_zero_iff]
    exact mem_closedBall_zero_iff.mp hx

omit [NormedSpace ℝ E] [ProperSpace E] [T2Space Z] in
/-- The zero level is precisely the actual parameterized boundary sphere. -/
theorem flatCellHeight_zero_set {φ : E → Z} (hφ : IsOpenEmbedding φ) :
    {z | flatCellHeight hφ z = 0} = φ '' sphere 0 1 := by
  ext z
  constructor
  · intro hz
    by_cases hzr : z ∈ range φ
    · obtain ⟨x, rfl⟩ := hzr
      change flatCellHeight hφ (φ x) = 0 at hz
      rw [flatCellHeight_apply, heightProfile_eq_zero_iff] at hz
      exact ⟨x, mem_sphere_zero_iff_norm.mpr hz, rfl⟩
    · have ht : flatCellHeight hφ z = 2 := by simp [flatCellHeight, hzr]
      change flatCellHeight hφ z = 0 at hz
      linarith
  · rintro ⟨x, hx, rfl⟩
    change flatCellHeight hφ (φ x) = 0
    rw [flatCellHeight_apply, heightProfile_eq_zero_iff]
    exact mem_sphere_zero_iff_norm.mp hx

omit [NormedSpace ℝ E] [ProperSpace E] [T2Space Z] in
/-- The full closed height band is an actual compact annulus in the chart. -/
theorem flatCellHeight_band_set {φ : E → Z} (hφ : IsOpenEmbedding φ) :
    {z | flatCellHeight hφ z ∈ Icc (-1 : ℝ) 1} =
      φ '' {x : E | ‖x‖ ∈ Icc (1 / 2 : ℝ) (3 / 2)} := by
  ext z
  constructor
  · intro hz
    by_cases hzr : z ∈ range φ
    · obtain ⟨x, rfl⟩ := hzr
      change flatCellHeight hφ (φ x) ∈ Icc (-1 : ℝ) 1 at hz
      rw [flatCellHeight_apply, heightProfile_mem_band_iff] at hz
      exact ⟨x, hz, rfl⟩
    · have ht : flatCellHeight hφ z = 2 := by simp [flatCellHeight, hzr]
      change flatCellHeight hφ z ∈ Icc (-1 : ℝ) 1 at hz
      rw [ht] at hz
      norm_num at hz
  · rintro ⟨x, hx, rfl⟩
    change flatCellHeight hφ (φ x) ∈ Icc (-1 : ℝ) 1
    rwa [flatCellHeight_apply, heightProfile_mem_band_iff]

/-- The collar-height coordinate changes affinely to its positive radius. -/
def heightRadiusHomeomorph : SuspensionInterval ≃ₜ Icc (1 / 2 : ℝ) (3 / 2) where
  toFun s := ⟨1 + (s : ℝ) / 2, by
    have hs := s.property
    constructor <;> linarith [hs.1, hs.2]⟩
  invFun r := ⟨2 * ((r : ℝ) - 1), by
    have hr := r.property
    constructor <;> linarith [hr.1, hr.2]⟩
  left_inv s := by
    apply Subtype.ext
    dsimp
    ring
  right_inv r := by
    apply Subtype.ext
    dsimp
    ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.add (continuous_subtype_val.div_const 2)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_const.mul (continuous_subtype_val.sub continuous_const)

/-- The actual chart annulus is homeomorphic to the entire closed height band.
Its surjectivity is proved from the constructed height function's level sets. -/
def heightBandChart {φ : E → Z} (hφ : IsOpenEmbedding φ) :
    {x : E | ‖x‖ ∈ Icc (1 / 2 : ℝ) (3 / 2)} ≃ₜ
      {z : Z | flatCellHeight hφ z ∈ Icc (-1 : ℝ) 1} := by
  let Q : Set E := {x | ‖x‖ ∈ Icc (1 / 2 : ℝ) (3 / 2)}
  have hQ : IsCompact Q := by
    apply (isCompact_closedBall (0 : E) (3 / 2)).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm)
    exact fun x hx => mem_closedBall_zero_iff.mpr hx.2
  let : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  let f : Q → {z : Z | flatCellHeight hφ z ∈ Icc (-1 : ℝ) 1} := fun x =>
    ⟨φ x, by
      change flatCellHeight hφ (φ x) ∈ Icc (-1 : ℝ) 1
      rw [flatCellHeight_apply, heightProfile_mem_band_iff]
      exact x.property⟩
  have hf : Continuous f := (hφ.continuous.comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (hφ.injective (congrArg Subtype.val hxy))
  have hsurj : Function.Surjective f := by
    intro z
    have hz : z.1 ∈ φ '' Q := by
      rw [← flatCellHeight_band_set hφ]
      exact z.property
    obtain ⟨x, hx, heq⟩ := hz
    exact ⟨⟨x, hx⟩, Subtype.ext heq⟩
  exact (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hf hf.isClosedMap

omit [NormedSpace ℝ E] in
@[simp] theorem heightBandChart_apply {φ : E → Z} (hφ : IsOpenEmbedding φ)
    (x : {x : E | ‖x‖ ∈ Icc (1 / 2 : ℝ) (3 / 2)}) :
    (heightBandChart hφ x : Z) = φ x := rfl

/-- An actual spherical product collar for the constructed global height. -/
def flatCellHeightCollar {φ : E → Z} (hφ : IsOpenEmbedding φ) :
    (sphere (0 : E) 1 × SuspensionInterval) ≃ₜ
      {z : Z | flatCellHeight hφ z ∈ Icc (-1 : ℝ) 1} :=
  (((Homeomorph.refl (sphere (0 : E) 1)).prodCongr heightRadiusHomeomorph).trans
    (sphereProdIccHomeomorphAnnulus (1 / 2) (3 / 2) (by norm_num))).trans
      (heightBandChart hφ)

@[simp] theorem flatCellHeightCollar_apply {φ : E → Z} (hφ : IsOpenEmbedding φ)
    (p : sphere (0 : E) 1 × SuspensionInterval) :
    (flatCellHeightCollar hφ p : Z) = φ ((1 + (p.2 : ℝ) / 2) • (p.1 : E)) := rfl

/-- The product's interval coordinate is exactly the actual global height. -/
theorem flatCellHeightCollar_height {φ : E → Z} (hφ : IsOpenEmbedding φ)
    (p : sphere (0 : E) 1 × SuspensionInterval) :
    flatCellHeight hφ (flatCellHeightCollar hφ p).1 = (p.2 : ℝ) := by
  rw [flatCellHeightCollar_apply, flatCellHeight_apply]
  have hs := p.2.property
  have hrpos : 0 < 1 + (p.2 : ℝ) / 2 := by linarith [hs.1]
  rw [norm_smul, Real.norm_of_nonneg hrpos.le,
    mem_sphere_zero_iff_norm.mp p.1.property, mul_one]
  rw [heightProfile, min_eq_right (by linarith [hs.2])]
  ring

/-- Complete actual height-collar data for a collared flat unit cell. This is a
construction theorem, not a height-collar hypothesis on the given chart. -/
theorem exists_flatCell_height_collar {φ : E → Z} (hφ : IsOpenEmbedding φ) :
    ∃ t : Z → ℝ, Continuous t ∧
      ∃ Φ : (sphere (0 : E) 1 × SuspensionInterval) ≃ₜ
          {z : Z | t z ∈ Icc (-1 : ℝ) 1},
        (∀ p, t (Φ p).1 = (p.2 : ℝ)) ∧
        {z | t z ≤ 0} = φ '' closedBall 0 1 ∧
        {z | t z = 0} = φ '' sphere 0 1 :=
  ⟨flatCellHeight hφ, continuous_flatCellHeight hφ,
    flatCellHeightCollar hφ, flatCellHeightCollar_height hφ,
    flatCellHeight_nonpos_set hφ, flatCellHeight_zero_set hφ⟩

end Poincare4D.FlatCellHeightCollar
