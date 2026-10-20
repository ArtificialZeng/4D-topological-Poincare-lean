import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Constructions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Metric Topology

namespace Poincare4D.MarkedClosedTubeNormalization

/-- The fixed three-dimensional normal model, with the supremum norm. -/
abbrev NormalModel : Type := Fin 3 → ℝ

/-- The closed normal ball of radius `r` in the fixed normal model. -/
def NormalBall (r : ℝ) : Set NormalModel := Metric.closedBall (0 : NormalModel) r

/-- The closed unit normal ball. -/
abbrev UnitNormalBall : Set NormalModel := NormalBall 1

/-- Multiplying a unit normal vector by a positive radius lies in the corresponding
closed normal ball. -/
theorem smul_mem_normalBall {r : ℝ} (hr : 0 < r) {x : NormalModel}
    (hx : x ∈ UnitNormalBall) : r • x ∈ NormalBall r := by
  rw [NormalBall, Metric.mem_closedBall, dist_eq_norm, sub_zero,
    norm_smul, Real.norm_of_nonneg hr.le]
  have hx' : ‖x‖ ≤ 1 := by
    rw [UnitNormalBall, NormalBall, Metric.mem_closedBall, dist_eq_norm,
      sub_zero] at hx
    exact hx
  exact mul_le_of_le_one_right hr.le hx'

/-- Multiplying a vector in the radius-`r` closed ball by `r⁻¹` lies in the
closed unit normal ball. -/
theorem inv_smul_mem_unitNormalBall {r : ℝ} (hr : 0 < r) {y : NormalModel}
    (hy : y ∈ NormalBall r) : r⁻¹ • y ∈ UnitNormalBall := by
  rw [UnitNormalBall, NormalBall, Metric.mem_closedBall, dist_eq_norm, sub_zero,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  have hy' : ‖y‖ ≤ r := by
    rw [NormalBall, Metric.mem_closedBall, dist_eq_norm, sub_zero] at hy
    exact hy
  calc
    r⁻¹ * ‖y‖ ≤ r⁻¹ * r :=
      mul_le_mul_of_nonneg_left hy' (inv_nonneg.mpr hr.le)
    _ = 1 := inv_mul_cancel₀ hr.ne'

/-- Scaling the closed unit normal ball onto the closed normal ball of radius `r`,
by actual multiplication of normal vectors, with actual inverse multiplication by
`r⁻¹`.  Positivity of `r` is used both for membership and for scalar cancellation. -/
def normalBallScale (r : ℝ) (hr : 0 < r) : UnitNormalBall ≃ₜ NormalBall r where
  toFun x := ⟨r • (x : NormalModel), smul_mem_normalBall hr x.property⟩
  invFun y := ⟨r⁻¹ • (y : NormalModel), inv_smul_mem_unitNormalBall hr y.property⟩
  left_inv x := by
    apply Subtype.ext
    change r⁻¹ • (r • (x : NormalModel)) = (x : NormalModel)
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  right_inv y := by
    apply Subtype.ext
    change r • (r⁻¹ • (y : NormalModel)) = (y : NormalModel)
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  continuous_toFun :=
    Continuous.subtype_mk ((continuous_const_smul r).comp continuous_subtype_val)
      (fun x => smul_mem_normalBall hr x.property)
  continuous_invFun :=
    Continuous.subtype_mk ((continuous_const_smul r⁻¹).comp continuous_subtype_val)
      (fun y => inv_smul_mem_unitNormalBall hr y.property)

/-- The tube domain over the unit time interval and the closed normal ball of
radius `r`. -/
abbrev TubeDomain (r : ℝ) : Type :=
  ↥(Set.Icc (0 : ℝ) 1) × ↥(NormalBall r)

/-- Radial scaling of the normal factor, fixing the time interval. -/
def tubeDomainScale (r : ℝ) (hr : 0 < r) : TubeDomain 1 ≃ₜ TubeDomain r :=
  (Homeomorph.refl _).prodCongr (normalBallScale r hr)

/-- The first (time) component is fixed by tube-domain scaling. -/
@[simp] theorem tubeDomainScale_fst (r : ℝ) (hr : 0 < r) (z : TubeDomain 1) :
    (tubeDomainScale r hr z).1 = z.1 :=
  rfl

/-- The normal component of tube-domain scaling is multiplication by `r`. -/
@[simp] theorem tubeDomainScale_snd_coe (r : ℝ) (hr : 0 < r) (z : TubeDomain 1) :
    ((tubeDomainScale r hr z).2 : NormalModel) = r • (z.2 : NormalModel) :=
  rfl

/-- The inverse tube-domain scaling fixes the time component. -/
@[simp] theorem tubeDomainScale_symm_fst (r : ℝ) (hr : 0 < r) (w : TubeDomain r) :
    ((tubeDomainScale r hr).symm w).1 = w.1 :=
  rfl

/-- The inverse tube-domain scaling multiplies the normal component by `r⁻¹`. -/
@[simp] theorem tubeDomainScale_symm_snd_coe (r : ℝ) (hr : 0 < r)
    (w : TubeDomain r) :
    (((tubeDomainScale r hr).symm w).2 : NormalModel) =
      r⁻¹ • (w.2 : NormalModel) :=
  rfl

/-- The time-zero axis is fixed, in the sense that the first coordinate vanishes
exactly when it did before scaling. -/
theorem tubeDomainScale_fst_eq_zero (r : ℝ) (hr : 0 < r) (z : TubeDomain 1) :
    ((tubeDomainScale r hr z).1 : ℝ) = 0 ↔ (z.1 : ℝ) = 0 := by
  rw [tubeDomainScale_fst]

/-- The zero normal vector is fixed by scaling. -/
theorem tubeDomainScale_snd_eq_zero (r : ℝ) (hr : 0 < r) (z : TubeDomain 1) :
    ((tubeDomainScale r hr z).2 : NormalModel) = 0 ↔
      (z.2 : NormalModel) = 0 := by
  rw [tubeDomainScale_snd_coe, smul_eq_zero]
  simp [hr.ne']

/-- Scaling sends a unit normal vector to one of norm exactly `r` if and only if
the original vector had unit norm. -/
theorem tubeDomainScale_snd_norm_eq_radius_iff (r : ℝ) (hr : 0 < r)
    (z : TubeDomain 1) :
    ‖((tubeDomainScale r hr z).2 : NormalModel)‖ = r ↔
      ‖(z.2 : NormalModel)‖ = 1 := by
  rw [tubeDomainScale_snd_coe, norm_smul, Real.norm_of_nonneg hr.le]
  constructor
  · intro h
    have h' : r * ‖(z.2 : NormalModel)‖ = r * 1 := by simpa using h
    exact mul_left_cancel₀ hr.ne' h'
  · intro h
    rw [h, mul_one]

/-- Tube-domain scaling preserves every time slice exactly. -/
theorem tubeDomainScale_image_timeSlice (r : ℝ) (hr : 0 < r) (b : ℝ) :
    tubeDomainScale r hr '' {z : TubeDomain 1 | (z.1 : ℝ) = b} =
      {w : TubeDomain r | (w.1 : ℝ) = b} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [hz]
  · intro hw
    refine ⟨(tubeDomainScale r hr).symm w, ?_, ?_⟩
    · simpa using hw
    · exact (tubeDomainScale r hr).apply_symm_apply w

/-- The initial time slice is preserved exactly. -/
theorem tubeDomainScale_image_timeSlice_zero (r : ℝ) (hr : 0 < r) :
    tubeDomainScale r hr '' {z : TubeDomain 1 | (z.1 : ℝ) = 0} =
      {w : TubeDomain r | (w.1 : ℝ) = 0} :=
  tubeDomainScale_image_timeSlice r hr 0

/-- The terminal time slice is preserved exactly. -/
theorem tubeDomainScale_image_timeSlice_one (r : ℝ) (hr : 0 < r) :
    tubeDomainScale r hr '' {z : TubeDomain 1 | (z.1 : ℝ) = 1} =
      {w : TubeDomain r | (w.1 : ℝ) = 1} :=
  tubeDomainScale_image_timeSlice r hr 1

/-- Tube-domain scaling sends the unit lateral boundary exactly onto the lateral
boundary of radius `r`. -/
theorem tubeDomainScale_image_lateral (r : ℝ) (hr : 0 < r) :
    tubeDomainScale r hr '' {z : TubeDomain 1 | ‖(z.2 : NormalModel)‖ = 1} =
      {w : TubeDomain r | ‖(w.2 : NormalModel)‖ = r} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    change ‖((tubeDomainScale r hr z).2 : NormalModel)‖ = r
    rw [tubeDomainScale_snd_coe, norm_smul, Real.norm_of_nonneg hr.le, hz,
      mul_one]
  · intro hw
    refine ⟨(tubeDomainScale r hr).symm w, ?_, ?_⟩
    · change ‖((((tubeDomainScale r hr).symm w).2 : NormalModel))‖ = 1
      rw [tubeDomainScale_symm_snd_coe, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      rw [hw, inv_mul_cancel₀ hr.ne']
    · exact (tubeDomainScale r hr).apply_symm_apply w

/-- Precomposition by the surjective tube-domain scaling does not change the
range of any map `H`. -/
theorem tubeDomainScale_range_comp {Y : Type*} {r : ℝ} (hr : 0 < r)
    (H : TubeDomain r → Y) :
    Set.range (H ∘ tubeDomainScale r hr) = Set.range H := by
  rw [Set.range_comp, (tubeDomainScale r hr).surjective.range_eq,
    Set.image_univ]

/-- A closed embedding of a scaled tube domain remains a closed embedding after
precomposing with the tube-domain homeomorphism. -/
theorem isClosedEmbedding_comp_tubeDomainScale {Y : Type*}
    [TopologicalSpace Y] {r : ℝ} (hr : 0 < r) (H : TubeDomain r → Y)
    (hH : IsClosedEmbedding H) :
    IsClosedEmbedding (H ∘ tubeDomainScale r hr) :=
  hH.comp (tubeDomainScale r hr).isClosedEmbedding

/-- The image of any time slice under `H` is the image of the corresponding unit
time slice under the precomposed map. -/
theorem image_comp_tubeDomainScale_timeSlice {Y : Type*} (r : ℝ)
    (hr : 0 < r) (b : ℝ) (H : TubeDomain r → Y) :
    H '' {w : TubeDomain r | (w.1 : ℝ) = b} =
      (H ∘ tubeDomainScale r hr) '' {z : TubeDomain 1 | (z.1 : ℝ) = b} := by
  rw [← tubeDomainScale_image_timeSlice r hr b]
  exact Set.image_image H (tubeDomainScale r hr) _

/-- The initial endpoint image for `H` equals the initial endpoint image for the
precomposed map. -/
theorem image_comp_tubeDomainScale_timeSlice_zero {Y : Type*} (r : ℝ)
    (hr : 0 < r) (H : TubeDomain r → Y) :
    H '' {w : TubeDomain r | (w.1 : ℝ) = 0} =
      (H ∘ tubeDomainScale r hr) '' {z : TubeDomain 1 | (z.1 : ℝ) = 0} :=
  image_comp_tubeDomainScale_timeSlice r hr 0 H

/-- The terminal endpoint image for `H` equals the terminal endpoint image for
the precomposed map. -/
theorem image_comp_tubeDomainScale_timeSlice_one {Y : Type*} (r : ℝ)
    (hr : 0 < r) (H : TubeDomain r → Y) :
    H '' {w : TubeDomain r | (w.1 : ℝ) = 1} =
      (H ∘ tubeDomainScale r hr) '' {z : TubeDomain 1 | (z.1 : ℝ) = 1} :=
  image_comp_tubeDomainScale_timeSlice r hr 1 H

/-- The lateral-boundary image for `H` equals the unit lateral-boundary image
for the precomposed map. -/
theorem image_comp_tubeDomainScale_lateral {Y : Type*} (r : ℝ)
    (hr : 0 < r) (H : TubeDomain r → Y) :
    H '' {w : TubeDomain r | ‖(w.2 : NormalModel)‖ = r} =
      (H ∘ tubeDomainScale r hr) ''
        {z : TubeDomain 1 | ‖(z.2 : NormalModel)‖ = 1} := by
  rw [← tubeDomainScale_image_lateral r hr]
  exact Set.image_image H (tubeDomainScale r hr) _

end Poincare4D.MarkedClosedTubeNormalization
