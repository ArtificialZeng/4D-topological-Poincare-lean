import ActualSpineSeamIsolation

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Metric Topology ContinuousMap unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open GlobalSelfPlumbing (Ambient)
open SmoothStageLead SSLeafCrossing
open ActualExplicitSeam (collar)

def seamStraightening (ε : ℝ) : Ambient ≃ₜ Ambient where
  toFun q := (q.1 - Complex.ofReal (min q.1.im 0 / (4*ε)),q.2)
  invFun q := (q.1 + Complex.ofReal (min q.1.im 0 / (4*ε)),q.2)
  left_inv q := by
    apply Prod.ext
    · change q.1 - Complex.ofReal (min q.1.im 0 / (4*ε)) +
          Complex.ofReal (min (q.1 - Complex.ofReal (min q.1.im 0 / (4*ε))).im 0 / (4*ε)) = q.1
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero, sub_add_cancel]
    · rfl
  right_inv q := by
    apply Prod.ext
    · change q.1 + Complex.ofReal (min q.1.im 0 / (4*ε)) -
          Complex.ofReal (min (q.1 + Complex.ofReal (min q.1.im 0 / (4*ε))).im 0 / (4*ε)) = q.1
      rw [Complex.add_im, Complex.ofReal_im, add_zero, add_sub_cancel_right]
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def seamAxis : Set Ambient := {q | q.1.re = 0 ∧ q.2 = 0}

theorem seamStraightening_zero (ε : ℝ) : seamStraightening ε (0:Ambient) = 0 := by
  apply Prod.ext
  · change 0 - Complex.ofReal (min (0:ℂ).im 0 / (4*ε)) = 0
    simp
  · rfl

variable (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1)
private abbrev firstEps := (collar (firstSeam T v w)).ε
local notation "ε" => firstEps T v w

theorem firstEntryCoord_straight (t : I) :
    seamStraightening ε (firstEntryCoord T v w t) ∈ seamAxis := by
  have him := firstEntryCoord_im_nonpos T v w t
  change (firstEntryCoord T v w t).1.re - min (firstEntryCoord T v w t).1.im 0 / (4*ε) = 0 ∧
    (firstEntryCoord T v w t).2 = 0
  rw [min_eq_left him]
  constructor
  · change -(t:ℝ)/8 - (-ε/2*(t:ℝ))/(4*ε) = 0
    field_simp [(collar (firstSeam T v w)).ε_pos.ne']
    ring
  · rfl

theorem firstSpineChildCoord_straight (t : I) :
    seamStraightening ε (firstSpineChildCoord t) ∈ seamAxis := by
  have h : 0 ≤ firstSpineChildDepth t := (FiniteChildCollarAbsorption.inwardTime t).property.1
  have hi : 0 ≤ (firstSpineChildCoord t).1.im := by simpa [firstSpineChildCoord] using h
  change (firstSpineChildCoord t).1.re - min (firstSpineChildCoord t).1.im 0 / (4*ε) = 0 ∧
    (firstSpineChildCoord t).2 = 0
  rw [min_eq_right hi]
  simp [firstSpineChildCoord]

private theorem straightening_parent_inverse {p : Ambient} (hp : p ∈ seamAxis)
    (hi : p.1.im ≤ 0) (hb : -(ε / 2 * firstEntryLength T v w) ≤ p.1.im) :
    ∃ t : I, (seamStraightening ε).symm p = firstEntryCoord T v w (firstEntryTime T v w t) := by
  have he : 0 < ε := (collar (firstSeam T v w)).ε_pos
  have ha := firstEntryLength_pos T v w
  let d := ε / 2 * firstEntryLength T v w
  have hd : 0 < d := mul_pos (half_pos he) ha
  let t : I := ⟨-p.1.im/d,div_nonneg (neg_nonneg.mpr hi) hd.le,
    (div_le_one hd).mpr (by change -d ≤ p.1.im at hb; simpa only [neg_neg] using (neg_le_neg hb))⟩
  refine ⟨t,?_⟩
  apply Prod.ext
  · apply Complex.ext
    · change p.1.re + min p.1.im 0 / (4*ε) =
        -(firstEntryLength T v w * (-p.1.im / d)) / 8
      rw [hp.1,min_eq_left hi,zero_add]
      dsimp [d]
      field_simp [he.ne',ha.ne']
      ring
    · change p.1.im + (Complex.ofReal (min p.1.im 0 / (4*ε))).im =
        -ε/2 * (firstEntryLength T v w * (-p.1.im / d))
      rw [Complex.ofReal_im,add_zero]
      rw [show -ε/2 * (firstEntryLength T v w * (-p.1.im / d)) = d * (p.1.im / d) by
        dsimp [d]
        ring]
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hd.ne']
  · exact hp.2

private theorem straightening_child_inverse {p : Ambient} (hp : p ∈ seamAxis)
    (hi : 0 ≤ p.1.im) (hb : p.1.im ≤ 1/4) :
    ∃ t : I, firstSpineChildDepth t = p.1.im ∧
      (seamStraightening ε).symm p = firstSpineChildCoord t := by
  let t : I := ⟨1-4*p.1.im,by linarith,by linarith⟩
  have ht : firstSpineChildDepth t = p.1.im := by
    change (1/4:ℝ)*(1-(1-4*p.1.im)) = p.1.im
    ring
  refine ⟨t,ht,?_⟩
  apply Prod.ext
  · apply Complex.ext
    · change p.1.re + min p.1.im 0 / (4*ε) =
        (Complex.ofReal (firstSpineChildDepth t) * Complex.I).re
      simp [hp.1,min_eq_right hi]
    · change p.1.im + (Complex.ofReal (min p.1.im 0 / (4*ε))).im =
        (Complex.ofReal (firstSpineChildDepth t) * Complex.I).im
      rw [Complex.ofReal_im,add_zero,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,Complex.I_im,Complex.I_re,mul_one,zero_mul,add_zero,ht]
  · exact hp.2

def firstStraightCrossingSource : Set Ambient :=
  (seamStraightening ε).symm ⁻¹' FirstSpineCrossingSource T v w

def firstStraightCrossing : C(firstStraightCrossingSource T v w,Branch T v 1) :=
  (firstSpineCrossing T v w).comp
    ⟨fun p => ⟨(seamStraightening ε).symm p.val,p.property⟩,
      ((seamStraightening ε).symm.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem firstStraightCrossingSource_open : IsOpen (firstStraightCrossingSource T v w) :=
  (isOpen_crossingSrc _ _).preimage (seamStraightening ε).symm.continuous

theorem firstStraightCrossing_openEmbedding : IsOpenEmbedding (firstStraightCrossing T v w) := by
  let e : C(firstStraightCrossingSource T v w,FirstSpineCrossingSource T v w) :=
    ⟨fun p => ⟨(seamStraightening ε).symm p.val,p.property⟩,
      ((seamStraightening ε).symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have he : IsOpenEmbedding e := by
    apply IsOpenEmbedding.of_comp (⇑e) (isOpen_crossingSrc (collar (firstSeam T v w)) 0).isOpenEmbedding_subtypeVal
    exact (seamStraightening ε).symm.isOpenEmbedding.comp
      (firstStraightCrossingSource_open T v w).isOpenEmbedding_subtypeVal
  exact (firstSpineCrossing_isOpenEmbedding T v w).comp he

theorem firstStraightCrossing_pointwise
    (p : firstStraightCrossingSource T v w) (hp : (p.val : Ambient) ∈ seamAxis)
    (hL : -(ε/2 * firstEntryLength T v w) ≤ p.val.1.im)
    (hR : p.val.1.im ≤ 1/4) :
    firstStraightCrossing T v w p ∈ range (firstSuccessorComplexMap T v) := by
  by_cases hn : p.val.1.im ≤ 0
  · obtain ⟨t,ht⟩ := straightening_parent_inverse T v w hp hn hL
    refine ⟨firstSeamParentPoint T v w t,?_⟩
    rw [firstSeamParentPoint_val,firstParentArc_in_crossing]
    exact congrArg (firstSpineCrossing T v w) (Subtype.ext ht.symm)
  · obtain ⟨t,ht,he⟩ := straightening_child_inverse T v w hp (le_of_not_ge hn) hR
    have hε : firstSpineChildDepth t < ε := by
      have hd := p.property.1
      change |(p.val.1 + Complex.ofReal (min p.val.1.im 0/(4*ε))).im| < ε at hd
      rwa [Complex.add_im,Complex.ofReal_im,add_zero,abs_of_nonneg (le_of_not_ge hn),← ht] at hd
    refine ⟨firstSuccessorCollarCell T v w t,?_⟩
    rw [firstSeamChildPoint_val,firstCollarArc_in_crossing T v w t hε]
    exact congrArg (firstSpineCrossing T v w) (Subtype.ext he.symm)


private theorem seamStraightening_symm_zero :
    (seamStraightening ε).symm (0:Ambient) = 0 := by
  apply (seamStraightening ε).injective
  rw [Homeomorph.apply_symm_apply, seamStraightening_zero]

private theorem childCoord_one : firstSpineChildCoord (1:I) = 0 := by
  apply Prod.ext
  · change Complex.ofReal (firstSpineChildDepth (1:I)) * Complex.I = 0
    simp [firstSpineChildDepth,FiniteChildCollarAbsorption.inwardTime]
  · rfl

theorem firstStraightCrossing_zero_mem : (0:Ambient) ∈ firstStraightCrossingSource T v w := by
  change (seamStraightening ε).symm 0 ∈ FirstSpineCrossingSource T v w
  rw [seamStraightening_symm_zero T v w,← childCoord_one]
  apply firstSpineChildCoord_mem
  simpa [firstSpineChildDepth,FiniteChildCollarAbsorption.inwardTime] using
    (collar (firstSeam T v w)).ε_pos

theorem firstStraightCrossing_center :
    firstStraightCrossing T v w ⟨0,firstStraightCrossing_zero_mem T v w⟩ =
      firstSuccessorComplexMap T v (firstSeamGraphPoint T v w) := by
  have ht : firstSpineChildDepth (1:I) < ε := by
    simpa [firstSpineChildDepth,FiniteChildCollarAbsorption.inwardTime] using
      (collar (firstSeam T v w)).ε_pos
  change _ = firstCollarArc T v w 1
  rw [firstCollarArc_in_crossing T v w 1 ht]
  exact congrArg (firstSpineCrossing T v w)
    (Subtype.ext ((seamStraightening_symm_zero T v w).trans childCoord_one.symm))

theorem firstStraightCrossing_avoids_boundary (q : firstStraightCrossingSource T v w) :
    (firstStraightCrossing T v w q).val ∉ PlacementContractR3.physicalBoundary T 7 :=
  firstSpineCrossing_avoids_boundary T v w ⟨_,q.property⟩

private theorem straight_read_axis
    (q : firstStraightCrossingSource T v w) (a : FirstSpineCrossingSource T v w)
    (h : firstStraightCrossing T v w q = firstSpineCrossing T v w a)
    (ha : seamStraightening ε a.val ∈ seamAxis) : q.val ∈ seamAxis := by
  have he := congrArg Subtype.val ((firstSpineCrossing_isOpenEmbedding T v w).injective h)
  change (seamStraightening ε).symm q.val = a.val at he
  rw [← he,Homeomorph.apply_symm_apply] at ha
  exact ha

/-- An actual open ball chart in the selected original branch in which the
full physical graph meets the chart in exactly the central straight line. -/
theorem firstSeam_exact_line_neighborhood :
    ∃ r : ℝ, 0 < r ∧
      ∃ hB : Metric.ball (0:Ambient) r ⊆ firstStraightCrossingSource T v w,
        ∃ F : C(Metric.ball (0:Ambient) r,Branch T v 1),
          IsOpenEmbedding F ∧
          (∀ q, F q = firstStraightCrossing T v w ⟨q.val,hB q.property⟩) ∧
          (∀ q, q.val = 0 →
            F q = firstSuccessorComplexMap T v (firstSeamGraphPoint T v w)) ∧
          (∀ q, F q ∈ range (firstSuccessorComplexMap T v) ↔ q.val ∈ seamAxis) ∧
          (∀ q, (F q).val ∉ PlacementContractR3.physicalBoundary T 7) := by
  have he : 0 < ε := (collar (firstSeam T v w)).ε_pos
  let c := max (0:ℝ) (1-2*ε)
  have hc : 0 ≤ c := le_max_left _ _
  have hc' : c < 1 := max_lt (by norm_num) (by linarith)
  obtain ⟨U,hU,hcenter,hpre⟩ := firstSeam_isolated_open T v w c hc'
  let V := Subtype.val '' ((firstStraightCrossing T v w) ⁻¹' U)
  have hV : IsOpen V := (firstStraightCrossingSource_open T v w).isOpenMap_subtype_val _
    (hU.preimage (firstStraightCrossing T v w).continuous)
  let O := V ∩ {q : Ambient | -(ε/2 * firstEntryLength T v w) < q.1.im} ∩
    {q : Ambient | q.1.im < (1/4:ℝ)}
  have hO : IsOpen O := (hV.inter (isOpen_lt continuous_const
    (Complex.continuous_im.comp continuous_fst))).inter
    (isOpen_lt (Complex.continuous_im.comp continuous_fst) continuous_const)
  have ho : (0:Ambient) ∈ O := by
    have hp := mul_pos (half_pos he) (firstEntryLength_pos T v w)
    refine ⟨⟨⟨⟨0,firstStraightCrossing_zero_mem T v w⟩,?_,rfl⟩,?_⟩,?_⟩
    · change firstStraightCrossing T v w _ ∈ U
      rw [firstStraightCrossing_center]
      exact hcenter
    · change -(ε/2 * firstEntryLength T v w) < 0
      exact neg_neg_of_pos hp
    · change (0:ℝ) < 1/4
      norm_num
  obtain ⟨r,hr,hrO⟩ := Metric.isOpen_iff.mp hO 0 ho
  have hB : Metric.ball (0:Ambient) r ⊆ firstStraightCrossingSource T v w := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := (hrO hp).1.1
    exact q.property
  let E : C(Metric.ball (0:Ambient) r,firstStraightCrossingSource T v w) :=
    ⟨fun p => ⟨p.val,hB p.property⟩,continuous_subtype_val.subtype_mk _⟩
  have hE : IsOpenEmbedding E := IsOpenEmbedding.of_comp (⇑E)
    (firstStraightCrossingSource_open T v w).isOpenEmbedding_subtypeVal
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  refine ⟨r,hr,hB,(firstStraightCrossing T v w).comp E,
    (firstStraightCrossing_openEmbedding T v w).comp hE,fun _ => rfl,?_,?_,
    fun p => firstStraightCrossing_avoids_boundary T v w (E p)⟩
  · intro p hp
    exact (congrArg (firstStraightCrossing T v w) (Subtype.ext hp)).trans
      (firstStraightCrossing_center T v w)
  · intro p
    change firstStraightCrossing T v w (E p) ∈ range _ ↔ p.val ∈ seamAxis
    constructor
    · rintro ⟨x,hx⟩
      have hU' : firstStraightCrossing T v w (E p) ∈ U := by
        obtain ⟨y,hy,hyp⟩ := (hrO p.property).1.1
        have hyEq : y = E p := Subtype.ext (show y.val = (E p).val from hyp)
        exact hyEq ▸ hy
      have hheight := (hpre x).mp (hx ▸ hU')
      rcases firstSeamHeight_cases T v w c hc x hheight with ⟨t,_,rfl⟩ | ⟨t,ht,rfl⟩
      · rw [firstSeamParentPoint_val,firstParentArc_in_crossing] at hx
        exact straight_read_axis T v w (E p) _ hx.symm (firstEntryCoord_straight T v w _)
      · have ht' : firstSpineChildDepth t < ε := by
          have hct := (le_max_right (0:ℝ) (1-2*ε)).trans_lt ht
          change (1/4:ℝ)*(1-(t:ℝ)) < ε
          linarith
        rw [firstSeamChildPoint_val,firstCollarArc_in_crossing T v w t ht'] at hx
        exact straight_read_axis T v w (E p) _ hx.symm (firstSpineChildCoord_straight T v w _)
    · intro hp
      have hL : -(ε/2 * firstEntryLength T v w) < p.val.1.im := (hrO p.property).1.2
      have hR : p.val.1.im < (1/4:ℝ) := (hrO p.property).2
      exact firstStraightCrossing_pointwise T v w (E p) hp hL.le hR.le

end Poincare4D.ActualMitosis
