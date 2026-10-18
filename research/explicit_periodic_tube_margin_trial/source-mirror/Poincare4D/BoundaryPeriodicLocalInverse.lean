import Poincare4D.BoundaryPeriodicCore

/-! Actual three-dimensional local inverse coordinates along the interior of
the periodic local arc. The domain is a concrete open subset of R^3, and the
map is an actual open embedding obtained by composing explicit homeomorphisms
with the already constructed physical boundary chart. -/

noncomputable section

namespace Poincare4D.BoundaryPeriodicLocalInverse

open Set Metric Topology ContinuousMap unitInterval
open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs BoundaryPeriodicLocal

def longitudinalHomeomorph (negative : Bool) : ℝ ≃ₜ ℝ where
  toFun t := leftParameter negative + (rightParameter negative-leftParameter negative)*t
  invFun s := (s-leftParameter negative)/(rightParameter negative-leftParameter negative)
  left_inv t := by
    have hn := (sub_pos.mpr (left_lt_right negative)).ne'
    field_simp
    ring
  right_inv s := by
    have hn := (sub_pos.mpr (left_lt_right negative)).ne'
    field_simp
    ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def affineCoordinates (negative : Bool) : Coordinates ≃ₜ Coordinates :=
  (longitudinalHomeomorph negative).prodCongr (Homeomorph.refl (ℝ × ℝ))

@[simp] theorem affineCoordinates_apply (negative : Bool) (p : Coordinates) :
    affineCoordinates negative p =
      (leftParameter negative+(rightParameter negative-leftParameter negative)*p.1,p.2) := rfl

theorem affineCoordinates_interval (negative : Bool) (t : I) (u v : ℝ) :
    affineCoordinates negative ((t:ℝ),u,v) = (longitudinal negative t,u,v) := by
  apply Prod.ext
  · simp only [affineCoordinates_apply, longitudinal, AffineMap.lineMap_apply_ring']
    ring
  · rfl

def localDomain (negative : Bool) : Set Coordinates :=
  affineCoordinates negative ⁻¹' chartDomain negative Real.pi Real.pi

theorem isOpen_localDomain (negative : Bool) : IsOpen (localDomain negative) :=
  (isOpen_chartDomain negative Real.pi Real.pi).preimage (affineCoordinates negative).continuous

def domainCoordinates (negative : Bool) : localDomain negative ≃ₜ chartDomain negative Real.pi Real.pi :=
  ((affineCoordinates negative).image (localDomain negative)).trans
    (Homeomorph.setCongr ((affineCoordinates negative).image_preimage
      (chartDomain negative Real.pi Real.pi)))

@[simp] theorem domainCoordinates_coe (negative : Bool) (p : localDomain negative) :
    (domainCoordinates negative p : Coordinates) = affineCoordinates negative p := rfl

def localMap (negative : Bool) : localDomain negative → BoundarySpace negative :=
  boundaryChart negative Real.pi Real.pi ∘ domainCoordinates negative

/-- A real open embedding, hence an actual continuous local inverse on its
open image, with no differentiability or inverse-function assumption. -/
theorem isOpenEmbedding_localMap (negative : Bool) : IsOpenEmbedding (localMap negative) :=
  (isOpenEmbedding_boundaryChart negative Real.pi Real.pi).comp
    (domainCoordinates negative).isOpenEmbedding

def localRangeHomeomorph (negative : Bool) : localDomain negative ≃ₜ range (localMap negative) :=
  (isOpenEmbedding_localMap negative).toIsEmbedding.toHomeomorph

theorem isOpen_range_localMap (negative : Bool) : IsOpen (range (localMap negative)) :=
  (isOpenEmbedding_localMap negative).isOpen_range

theorem localMap_physical (negative : Bool) (p : localDomain negative) :
    ((LocalPlumbingBoundary.lateralHomeomorph (by norm_num : 0 < normalRadius)
      (by norm_num : normalRadius < portRadius)
        (BoundaryLocalFlowbox.angleChart Real.pi Real.pi
          (chartCoordinates negative Real.pi Real.pi (domainCoordinates negative p))) :
            LocalPlumbingBoundary.lateralSet normalRadius portRadius) : Ambient) =
      polarMap (localCoordinates negative (affineCoordinates negative p)) :=
  boundaryChart_physical negative Real.pi Real.pi (domainCoordinates negative p)

/-- Interior normalized times have strict physical radial bounds. -/
theorem core_sigma_strict (negative : Bool) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (localCoordinates negative (affineCoordinates negative (t,0,0))).1 ∈ Ioo (-gap) gap := by
  let s := leftParameter negative+(rightParameter negative-leftParameter negative)*t
  have hlt := left_lt_right negative
  have hs : s ∈ Ioo (leftParameter negative) (rightParameter negative) := by
    dsimp [s]
    constructor <;> nlinarith [ht.1,ht.2]
  change (baseHomeomorph negative (s,0)).1 ∈ Ioo (-gap) gap
  cases negative
  · change -s ∈ _
    change -gap < s ∧ s < gap at hs
    constructor <;> linarith [hs.1,hs.2]
  · change (negativeBaseMap (s,0)).1 ∈ _
    change Real.pi/2-gap < s ∧ s < 3*Real.pi/2+gap at hs
    by_cases hl : s ≤ Real.pi/2
    · simp only [negativeBaseMap, zero_div, add_zero, mul_zero,
        BoundaryLocalFlowbox.graph_left hl]
      constructor <;> linarith [hs.1,hs.2,gap_pos]
    · by_cases hr : s ≤ 3*Real.pi/2
      · simp only [negativeBaseMap, zero_div, add_zero, mul_zero,
          BoundaryLocalFlowbox.graph_middle (le_of_not_ge hl) hr]
        constructor <;> linarith [gap_pos]
      · simp only [negativeBaseMap, zero_div, add_zero, mul_zero,
          BoundaryLocalFlowbox.graph_right (le_of_not_ge hr)]
        constructor <;> linarith [hs.1,hs.2,gap_pos]

theorem zero_coordinates_second_angle (negative : Bool) (s : ℝ) :
    (localCoordinates negative (s,0,0)).2.2 =
      -epsilon negative*(baseHomeomorph negative (s,0)).2+phaseConstant negative := by
  change -epsilon negative*(baseHomeomorph negative (s,0)).2+phaseConstant negative +
    (1-weight (baseHomeomorph negative (s,0)).1)*0 = _
  ring

theorem core_second_angle_mem (negative : Bool) (s : ℝ) :
    (localCoordinates negative (s,0,0)).2.2 ∈ Icc (Real.pi/2) (3*Real.pi/2) := by
  rw [zero_coordinates_second_angle]
  cases negative
  · change -(1:ℝ)*(Real.pi/2+0/2)+Real.pi ∈ _
    constructor <;> linarith [Real.pi_pos]
  · change -(-1:ℝ)*(baseHomeomorph true (s,0)).2+0 ∈ _
    simpa only [neg_neg, one_mul, add_zero] using BoundaryPeriodicCore.base_angle_mem true s

/-- Every interior point of the zero arc lies in this concrete R^3 chart. -/
theorem core_mem_localDomain (negative : Bool) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (t,0,0) ∈ localDomain negative := by
  have hσ := core_sigma_strict negative ht
  let s := leftParameter negative+(rightParameter negative-leftParameter negative)*t
  have h₁ := BoundaryPeriodicCore.base_angle_mem negative s
  have h₂ := core_second_angle_mem negative s
  change (localCoordinates negative (s,0,0)).1 ∈ Ioo (-(portRadius-normalRadius))
      (portRadius-normalRadius) ∧
    ((localCoordinates negative (s,0,0)).2.1-Real.pi ∈ Ioo (-Real.pi) Real.pi ∧
      (localCoordinates negative (s,0,0)).2.2-Real.pi ∈ Ioo (-Real.pi) Real.pi)
  refine ⟨hσ,?_,?_⟩
  · rw [BoundaryPeriodicCore.zero_coordinates_first_angle]
    constructor <;> linarith [h₁.1,h₁.2,Real.pi_pos]
  · constructor <;> linarith [h₂.1,h₂.2,Real.pi_pos]

/-- The open map agrees with the closed physical family at every parameter
of that family lying in the concrete chart, retaining both transverse values. -/
theorem localMap_eq_closedArcPoint (negative : Bool) (t : I) (q : Transverse)
    (h : ((t:ℝ),(q.1:ℝ),q.2) ∈ localDomain negative) :
    localMap negative ⟨((t:ℝ),(q.1:ℝ),q.2),h⟩ = closedArcPoint negative t q := by
  let p : localDomain negative := ⟨((t:ℝ),(q.1:ℝ),q.2),h⟩
  have hσ : (localCoordinates negative (domainCoordinates negative p)).1 ∈ Icc (-gap) gap :=
    Ioo_subset_Icc_self (chartDomain_sigma negative Real.pi Real.pi (domainCoordinates negative p))
  have he := boundaryChart_eq_closedBoundaryPoint negative Real.pi Real.pi
    (domainCoordinates negative p) hσ
  change localMap negative p = _
  exact he.trans (by
    apply congrArg (GlobalPlumbingBoundaryLoop.localBoundaryMap negative)
    apply Subtype.ext
    change polarMap (localCoordinates negative (affineCoordinates negative ((t:ℝ),(q.1:ℝ),q.2))) = _
    rw [affineCoordinates_interval]
    rfl)

def familyCoordinates (t : I) (q : BoundaryPeriodicFamily.Transverse) : Coordinates :=
  ((t:ℝ),(q.1:ℝ),q.2)

/-- Pointwise equality with the actual family consumed by circle pasting. -/
theorem localMap_eq_localFamily (negative : Bool) (t : I)
    (q : BoundaryPeriodicFamily.Transverse) (h : familyCoordinates t q ∈ localDomain negative) :
    localMap negative ⟨familyCoordinates t q,h⟩ = BoundaryPeriodicFamily.localFamily negative (t,q) :=
  localMap_eq_closedArcPoint negative t (BoundaryPeriodicFamily.localTransverse q) h

theorem localFamily_core_mem_range (negative : Bool) (t : I) (ht : (t:ℝ) ∈ Ioo 0 1) :
    BoundaryPeriodicFamily.localFamily negative (t,BoundaryPeriodicFamily.zeroTransverse) ∈
      range (localMap negative) :=
  ⟨⟨((t:ℝ),0,0),core_mem_localDomain negative ht⟩,
    localMap_eq_localFamily negative t BoundaryPeriodicFamily.zeroTransverse
      (core_mem_localDomain negative ht)⟩

end Poincare4D.BoundaryPeriodicLocalInverse
