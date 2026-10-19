import Poincare4D.BoundaryPeriodicFamily

/-! Actual source coordinates across the two periodic-family seams. An
explicit piecewise linear real homeomorphism matches the radial and Bezier
time scales. Its restriction to an actual AddCircle chart, multiplied by
the actual transverse strip, is openly embedded in the periodic source. -/

noncomputable section

namespace Poincare4D.BoundaryPeriodicSeamSource

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing BoundaryPeriodicLocal

abbrev Spatial := (ℝ × ℝ) × ℝ

def length (negative : Bool) : ℝ := rightParameter negative-leftParameter negative

theorem length_pos (negative : Bool) : 0 < length negative := sub_pos.mpr (left_lt_right negative)

def slope (negative : Bool) : ℝ := 3*portRadius/(2*length negative)

theorem slope_pos (negative : Bool) : 0 < slope negative :=
  div_pos (by norm_num [portRadius]) (mul_pos (by norm_num) (length_pos negative))

def bend (c : ℝ) (hc : 0 < c) : ℝ ≃ₜ ℝ where
  toFun t := c * min t 0 + max t 0 / 2
  invFun s := min s 0 / c + 2 * max s 0
  left_inv t := by
    by_cases ht : t ≤ 0
    · have hct : c*t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le ht
      simp only [min_eq_left ht,max_eq_right ht,zero_div,add_zero,
        min_eq_left hct,max_eq_right hct,mul_zero,add_zero]
      field_simp
    · have ht' := (lt_of_not_ge ht).le
      have hh : 0 ≤ t/2 := div_nonneg ht' (by norm_num)
      simp only [min_eq_right ht',max_eq_left ht',mul_zero,zero_add,
        min_eq_right hh,max_eq_left hh,zero_div]
      ring
  right_inv s := by
    by_cases hs : s ≤ 0
    · have hsc : s/c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs hc.le
      simp only [min_eq_left hs,max_eq_right hs,mul_zero,add_zero,
        min_eq_left hsc,max_eq_right hsc,zero_div,add_zero]
      field_simp
    · have hs' := (lt_of_not_ge hs).le
      have hh : 0 ≤ 2*s := mul_nonneg (by norm_num) hs'
      simp only [min_eq_right hs',max_eq_left hs',zero_div,zero_add,
        min_eq_right hh,max_eq_left hh,mul_zero,zero_add]
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem bend_low (c : ℝ) (hc : 0 < c) {t : ℝ} (ht : t ≤ 0) :
    bend c hc t = c*t := by
  change c*min t 0+max t 0/2 = c*t
  simp only [min_eq_left ht,max_eq_right ht,zero_div,add_zero]

theorem bend_high (c : ℝ) (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    bend c hc t = t/2 := by
  change c*min t 0+max t 0/2 = t/2
  simp only [min_eq_right ht,max_eq_left ht,mul_zero,zero_add]

@[simp] theorem bend_zero (c : ℝ) (hc : 0 < c) : bend c hc 0 = 0 := by
  simp [bend]

def centerTime (side : Bool) : ℝ := if side then 1/2 else 0

def seamLift (negative side : Bool) : ℝ ≃ₜ ℝ :=
  (bend (slope negative) (slope_pos negative)).trans
    (if side then Homeomorph.addRight (1/2:ℝ) else Homeomorph.neg ℝ)

theorem seamLift_low (negative side : Bool) {τ : ℝ} (hτ : τ ≤ 0) :
    seamLift negative side τ =
      if side then 1/2+slope negative*τ else -slope negative*τ := by
  cases side
  · change -(bend (slope negative) (slope_pos negative) τ) = -slope negative*τ
    rw [bend_low _ _ hτ]
    ring
  · change bend (slope negative) (slope_pos negative) τ+1/2 = 1/2+slope negative*τ
    rw [bend_low _ _ hτ]
    ring

theorem seamLift_high (negative side : Bool) {τ : ℝ} (hτ : 0 ≤ τ) :
    seamLift negative side τ = if side then 1/2+τ/2 else -τ/2 := by
  cases side
  · change -(bend (slope negative) (slope_pos negative) τ) = -τ/2
    rw [bend_high _ _ hτ]
    ring
  · change bend (slope negative) (slope_pos negative) τ+1/2 = 1/2+τ/2
    rw [bend_high _ _ hτ]
    ring

@[simp] theorem seamLift_zero (negative side : Bool) : seamLift negative side 0 = centerTime side := by
  rw [seamLift_high negative side le_rfl]
  cases side <;> norm_num [centerTime]

def circleChart (side : Bool) : OpenPartialHomeomorph ℝ loopCircle :=
  AddCircle.openPartialHomeomorphCoe (1:ℝ) (centerTime side-1/2)

abbrev CircleSource (side : Bool) := (circleChart side).source

def circleMap (side : Bool) (t : CircleSource side) : loopCircle := ((t:ℝ):loopCircle)

theorem isOpenEmbedding_circleMap (side : Bool) : IsOpenEmbedding (circleMap side) :=
  (circleChart side).isOpenEmbedding_restrict

theorem center_mem_circleSource (side : Bool) : centerTime side ∈ CircleSource side := by
  change centerTime side-1/2 < centerTime side ∧ centerTime side < centerTime side-1/2+1
  constructor <;> linarith

def realCoordinates (negative side : Bool) : Spatial ≃ₜ (ℝ × ℝ × ℝ) :=
  (Homeomorph.prodAssoc ℝ ℝ ℝ).trans
    ((seamLift negative side).prodCongr (Homeomorph.refl (ℝ × ℝ)))

@[simp] theorem realCoordinates_apply (negative side : Bool) (p : Spatial) :
    realCoordinates negative side p = (seamLift negative side p.1.1,p.1.2,p.2) := rfl

def sourceDomain (negative side : Bool) : Set Spatial :=
  {p | seamLift negative side p.1.1 ∈ CircleSource side ∧
    p.1.2 ∈ Ioo (-BoundaryPeriodicFamily.width) BoundaryPeriodicFamily.width}

theorem isOpen_sourceDomain (negative side : Bool) : IsOpen (sourceDomain negative side) :=
  ((circleChart side).open_source.preimage
    ((seamLift negative side).continuous.comp (continuous_fst.comp continuous_fst))).inter
    (isOpen_Ioo.preimage (continuous_snd.comp continuous_fst))

def sourceCoordinates (negative side : Bool) (p : sourceDomain negative side) :
    CircleSource side × BoundaryPeriodicFamily.Transverse :=
  (⟨seamLift negative side p.1.1.1,p.2.1⟩,(⟨p.1.1.2,p.2.2⟩,p.1.2))

def unbox (side : Bool) (p : CircleSource side × BoundaryPeriodicFamily.Transverse) : ℝ × ℝ × ℝ :=
  ((p.1:ℝ),(p.2.1:ℝ),p.2.2)

theorem isOpenEmbedding_unbox (side : Bool) : IsOpenEmbedding (unbox side) :=
  (circleChart side).open_source.isOpenEmbedding_subtypeVal.prodMap
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)

theorem isOpenEmbedding_sourceCoordinates (negative side : Bool) :
    IsOpenEmbedding (sourceCoordinates negative side) :=
  .of_comp _ (isOpenEmbedding_unbox side)
    ((realCoordinates negative side).isOpenEmbedding.comp
      (isOpen_sourceDomain negative side).isOpenEmbedding_subtypeVal)

def sourceMap (negative side : Bool) : sourceDomain negative side →
    loopCircle × BoundaryPeriodicFamily.Transverse :=
  Prod.map (circleMap side) id ∘ sourceCoordinates negative side

theorem isOpenEmbedding_sourceMap (negative side : Bool) :
    IsOpenEmbedding (sourceMap negative side) :=
  ((isOpenEmbedding_circleMap side).prodMap IsOpenEmbedding.id).comp
    (isOpenEmbedding_sourceCoordinates negative side)

def sourceRangeHomeomorph (negative side : Bool) :
    sourceDomain negative side ≃ₜ range (sourceMap negative side) :=
  (isOpenEmbedding_sourceMap negative side).toIsEmbedding.toHomeomorph

theorem isOpen_range_sourceMap (negative side : Bool) : IsOpen (range (sourceMap negative side)) :=
  (isOpenEmbedding_sourceMap negative side).isOpen_range

theorem zero_mem_sourceDomain (negative side : Bool) : ((0,0),0) ∈ sourceDomain negative side := by
  refine ⟨?_,?_⟩
  · rw [seamLift_zero]
    exact center_mem_circleSource side
  · exact ⟨neg_neg_of_pos BoundaryPeriodicFamily.width_pos,BoundaryPeriodicFamily.width_pos⟩

def sourceCenter (negative side : Bool) : sourceDomain negative side :=
  ⟨((0,0),0),zero_mem_sourceDomain negative side⟩

theorem sourceMap_center (negative side : Bool) :
    sourceMap negative side (sourceCenter negative side) =
      ((centerTime side:loopCircle),BoundaryPeriodicFamily.zeroTransverse) := by
  apply Prod.ext
  · change ((seamLift negative side 0:ℝ):loopCircle) = _
    rw [seamLift_zero]
  · rfl

def familyCoordinates (τ : ℝ) (q : BoundaryPeriodicFamily.Transverse) : Spatial :=
  ((τ,(q.1:ℝ)),q.2)

theorem sourceMap_family (negative side : Bool) (τ : ℝ) (q : BoundaryPeriodicFamily.Transverse)
    (hp : familyCoordinates τ q ∈ sourceDomain negative side) :
    sourceMap negative side ⟨familyCoordinates τ q,hp⟩ =
      (((seamLift negative side τ:ℝ):loopCircle),q) := rfl

def localTime (negative side : Bool) (τ : ℝ) : ℝ :=
  if side then 1+3*portRadius*τ/length negative else -3*portRadius*τ/length negative

theorem seamLift_low_eq_localTime (negative side : Bool) {τ : ℝ} (hτ : τ ≤ 0) :
    seamLift negative side τ = localTime negative side τ/2 := by
  rw [seamLift_low negative side hτ]
  cases side <;> dsimp [localTime,slope] <;> ring

theorem seamLift_high_left (negative : Bool) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((seamLift negative false τ:ℝ):loopCircle) = ((1-τ/2:ℝ):loopCircle) := by
  rw [seamLift_high negative false hτ]
  change ((-τ/2:ℝ):loopCircle) = ((1-τ/2:ℝ):loopCircle)
  have hr : (1-τ/2:ℝ) = -τ/2+1 := by ring
  rw [hr,AddCircle.coe_add,AddCircle.coe_period,add_zero]

theorem seamLift_high_right (negative : Bool) {τ : ℝ} (hτ : 0 ≤ τ) :
    seamLift negative true τ = 1-(1-τ)/2 := by
  rw [seamLift_high negative true hτ]
  simp only [ite_true]
  ring

end Poincare4D.BoundaryPeriodicSeamSource
