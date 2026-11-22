import ActualUpperParentOutsideCoords

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Function Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (blockIn)

variable (T : LevelTree) (v : Vertex T 6)

abbrev ParentBlock := FiniteKinkPlumbing.Space (T.sign 6 v)
abbrev ParentBackbone := Icc (0 : ℝ) (4 * (T.kinkCount 6 v : ℝ) + 1)

private theorem parentOutside_mem {x y : ℝ} {z : ℂ}
    (hx : x ∈ ParentBackbone T v) (hy : y ∈ Ioc portRadius 1) (hz : ‖z‖ < normalRadius) :
    (⟨x,y⟩, z) ∈ FiniteNormalGerms.outsideSource (T.kinkCount 6 v) := by
  change (‖(⟨x,y⟩ : ℂ)‖ < FiniteKinkPorts.outerRadius _ ∧
    ∀ a : FiniteKinkPorts.Label (T.kinkCount 6 v), portRadius < dist ⟨x,y⟩ (FiniteKinkPorts.center a)) ∧ _
  have hy0 := le_of_lt ((by norm_num : (0 : ℝ) < portRadius).trans hy.1)
  refine ⟨⟨?_,?_⟩, hz⟩
  · rw [show (⟨x,y⟩ : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I by apply Complex.ext <;> simp]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hx.1, Real.norm_of_nonneg hy0]
    unfold FiniteKinkPorts.outerRadius
    linarith [hx.2,hy.2]
  · intro a
    rw [dist_eq_norm]
    have hh := Complex.abs_im_le_norm ((⟨x,y⟩ : ℂ) - FiniteKinkPorts.center a)
    change |y - (FiniteKinkPorts.center a).im| ≤ _ at hh
    rw [show (FiniteKinkPorts.center a).im = 0 by rfl, sub_zero, abs_of_nonneg hy0] at hh
    exact hy.1.trans_le hh

def firstParentBackbone : C(ParentBackbone T v, ParentBlock T v) := by
  let b : ParentBackbone T v → FiniteNormalGerms.outsideSource (T.kinkCount 6 v) :=
    fun x => ⟨(⟨x,1⟩,0), parentOutside_mem T v x.2 (by norm_num [portRadius]) (by norm_num [normalRadius])⟩
  have hc : Continuous b := by
    apply Continuous.subtype_mk
    have h (x : ParentBackbone T v) :
        ((⟨(x : ℝ),1⟩ : ℂ), (0 : ℂ)) = ((x : ℂ) + Complex.I, (0 : ℂ)) := by
      apply Prod.ext
      · apply Complex.ext <;> simp
      · rfl
    simp only [h]
    fun_prop
  exact ⟨fun x => FiniteNormalGerms.outsideChart (T.sign 6 v) (b x),
    (FiniteNormalGerms.isOpenEmbedding_outsideChart _).continuous.comp hc⟩

def firstBranchFoot (w : BranchVertex T v 1) : ParentBackbone T v := by
  let x := (firstOutsideExit T v w).val.1.re
  have hx : x = (firstOutsideBase T v w 1).re := congrArg Complex.re (firstOutsideExit_base T v w)
  have h := firstOutsideBase_real_slot T v w 1
  refine ⟨x,?_⟩
  rw [hx]
  have hn : (firstPort T v w : ℝ) ≤ (T.kinkCount 6 v : ℝ) := by
    exact_mod_cast (firstPort T v w).isLt.le
  have hz : (0 : ℝ) ≤ (firstPort T v w : ℝ) := by positivity
  have h0 : (0:ℝ) ≤ 4 * (firstPort T v w : ℝ) := mul_nonneg (by norm_num) hz
  have h1 : 4 * (firstPort T v w : ℝ) + 1 ≤ 4 * (T.kinkCount 6 v : ℝ) + 1 := by
    linarith
  exact ⟨h0.trans h.1, h.2.trans h1⟩

theorem firstBranchFoot_injective : Injective (firstBranchFoot T v) := by
  intro w u he
  by_contra hwu
  have h := congrArg (fun x : ParentBackbone T v => (x : ℝ)) he
  change (firstOutsideExit T v w).val.1.re = (firstOutsideExit T v u).val.1.re at h
  rw [firstOutsideExit_base, firstOutsideExit_base] at h
  exact firstOutsideBase_re_disjoint T v w hwu 1 1 h

def firstBranchCoord (w : BranchVertex T v 1) (t : ℝ) : Ambient :=
  let p := (firstOutsideExit T v w).val
  (⟨p.1.re, (1-t)*p.1.im+t⟩, (1-t) • p.2)

private theorem firstBranchCoord_mem (w : BranchVertex T v 1) (t : I) :
    firstBranchCoord T v w t ∈ FiniteNormalGerms.outsideSource (T.kinkCount 6 v) := by
  let p := firstOutsideExit T v w
  have hlo : portRadius < p.val.1.im := by
    rw [firstOutsideExit_base]
    exact firstOutsideBase_height_pos T v w (t := 1) entryOne_ne_zero
  have hhi : p.val.1.im < 1 := by
    rw [firstOutsideExit_base]
    exact (firstOutsideBase_height T v w 1).trans_lt (by norm_num)
  have htn : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have htn' : 1 - (t : ℝ) ≤ 1 := by linarith [t.2.1]
  refine parentOutside_mem T v (firstBranchFoot T v w).2 ?_ ?_
  · have hdiff := mul_nonneg t.2.1 (sub_nonneg.mpr hhi.le)
    have habove := mul_nonneg htn (sub_nonneg.mpr hhi.le)
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [norm_smul, Real.norm_of_nonneg htn]
    exact (mul_le_of_le_one_left (norm_nonneg _) htn').trans_lt p.2.2

private def firstBranchPoint (w : BranchVertex T v 1) (t : I) :
    FiniteNormalGerms.outsideSource (T.kinkCount 6 v) :=
  ⟨firstBranchCoord T v w t, firstBranchCoord_mem T v w t⟩

/-- From each outside-chart exit to the interval at imaginary base height 1. -/
def firstParentConnectorLeg (w : BranchVertex T v 1) : C(I,ParentBlock T v) := by
  refine ⟨fun t => FiniteNormalGerms.outsideChart (T.sign 6 v) (firstBranchPoint T v w t),
    (FiniteNormalGerms.isOpenEmbedding_outsideChart _).continuous.comp ?_⟩
  apply Continuous.subtype_mk
  let p := (firstOutsideExit T v w).val
  have h (t : I) : firstBranchCoord T v w t =
      (((p.1.re : ℝ) : ℂ) + ((1-(t : ℝ))*p.1.im+(t : ℝ) : ℝ) * Complex.I,
        (1-(t : ℝ)) • p.2) := by
    apply Prod.ext
    · apply Complex.ext <;> simp [p, firstBranchCoord]
    · rfl
  simp only [h]
  fun_prop

theorem firstParentConnectorLeg_zero (w : BranchVertex T v 1) :
    firstParentConnectorLeg T v w 0 = firstParentArc T v w 1 := by
  rw [firstOutsideExit_read]
  apply congrArg (FiniteNormalGerms.outsideChart (T.sign 6 v))
  apply Subtype.ext
  apply Prod.ext
  · apply Complex.ext <;> simp [firstBranchPoint, firstBranchCoord]
  · simp [firstBranchPoint, firstBranchCoord]

theorem firstParentConnectorLeg_one (w : BranchVertex T v 1) :
    firstParentConnectorLeg T v w 1 = firstParentBackbone T v (firstBranchFoot T v w) := by
  apply congrArg (FiniteNormalGerms.outsideChart (T.sign 6 v))
  apply Subtype.ext
  apply Prod.ext
  · apply Complex.ext <;> simp [firstBranchPoint, firstBranchCoord, firstBranchFoot]
  · simp [firstBranchPoint, firstBranchCoord]

/-- The junction between a leg and the backbone is exactly its height-one endpoint. -/
theorem firstParentConnectorLeg_eq_backbone_iff (w : BranchVertex T v 1) (t : I)
    (x : ParentBackbone T v) :
    firstParentConnectorLeg T v w t = firstParentBackbone T v x ↔
      t = 1 ∧ x = firstBranchFoot T v w := by
  constructor
  · intro h
    have e := (FiniteNormalGerms.isOpenEmbedding_outsideChart (T.sign 6 v)).injective h
    have hr := congrArg (fun p : FiniteNormalGerms.outsideSource (T.kinkCount 6 v) => p.val.1.re) e
    have hi := congrArg (fun p : FiniteNormalGerms.outsideSource (T.kinkCount 6 v) => p.val.1.im) e
    let y := (firstOutsideExit T v w).val.1.im
    change (1-(t:ℝ))*y+(t:ℝ) = 1 at hi
    have hy : y < 1 := by
      change (firstOutsideExit T v w).val.1.im < 1
      rw [firstOutsideExit_base]
      exact (firstOutsideBase_height T v w 1).trans_lt (by norm_num)
    have ht : (t : ℝ) = 1 := by
      have hz : (1-y)*(1-(t:ℝ)) = 0 := by nlinarith
      have hh := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (ne_of_gt hy))
      linarith
    exact ⟨Subtype.ext ht,Subtype.ext hr.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact firstParentConnectorLeg_one T v w

private theorem firstParentArc_zero_boundary (w : BranchVertex T v 1) :
    firstParentArc T v w 0 ∈ FiniteKinkBoundary.boundarySet (T.sign 6 v) := by
  rw [firstParentArc_explicit_zero]
  exact CoreFramedTubeBridge.explicitAttachMap_mem_boundary _ _ _ _

/-- A leg meets the entry family only at its own free endpoint. -/
theorem firstParentConnectorLeg_eq_arc_iff (w u : BranchVertex T v 1) (t r : I) :
    firstParentConnectorLeg T v w t = firstParentArc T v u r ↔
      w = u ∧ t = 0 ∧ r = 1 := by
  constructor
  · intro h
    have hr : r ≠ 0 := by
      rintro rfl
      have hp := ThreeStageSmoothAtlas.outsideChart_mem (T.sign 6 v) (firstBranchPoint T v w t)
      change firstParentConnectorLeg T v w t ∉ FiniteKinkBoundary.boundarySet (T.sign 6 v) at hp
      exact hp (h.symm ▸ firstParentArc_zero_boundary T v u)
    obtain ⟨p,hp,he⟩ := firstParentArc_native_coords T v u hr
    rw [he] at h
    have hp' := congrArg (fun x : FiniteNormalGerms.outsideSource (T.kinkCount 6 v) => x.val.1.re)
      ((FiniteNormalGerms.isOpenEmbedding_outsideChart (T.sign 6 v)).injective h)
    change (firstOutsideExit T v w).val.1.re = p.val.1.re at hp'
    rw [hp, firstOutsideExit_base] at hp'
    have hwu : w = u := by
      by_contra hn
      exact firstOutsideBase_re_disjoint T v w hn 1 r hp'
    subst u
    have hr' : r = 1 := (firstOutsideBase_re_injective T v w hp').symm
    subst r
    have hh := h.trans ((firstParentConnectorLeg_zero T v w).trans he).symm
    have hi := congrArg (fun x : FiniteNormalGerms.outsideSource (T.kinkCount 6 v) => x.val.1.im)
      ((FiniteNormalGerms.isOpenEmbedding_outsideChart (T.sign 6 v)).injective hh)
    let y := (firstOutsideExit T v w).val.1.im
    change (1-(t:ℝ))*y+(t:ℝ) = (1-(0:ℝ))*y+0 at hi
    have hy : y < 1 := by
      change (firstOutsideExit T v w).val.1.im < 1
      rw [firstOutsideExit_base]
      exact (firstOutsideBase_height T v w 1).trans_lt (by norm_num)
    have hz : (1-y)*(t:ℝ) = 0 := by nlinarith
    exact ⟨rfl,Subtype.ext ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (ne_of_gt hy))),rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact firstParentConnectorLeg_zero T v w

theorem firstParentBackbone_ne_arc (x : ParentBackbone T v) (w : BranchVertex T v 1) (t : I) :
    firstParentBackbone T v x ≠ firstParentArc T v w t := by
  intro h
  by_cases ht : t = 0
  · subst t
    have hp := ThreeStageSmoothAtlas.outsideChart_mem (T.sign 6 v)
    exact hp _ (h.symm ▸ firstParentArc_zero_boundary T v w)
  · obtain ⟨p,hp,he⟩ := firstParentArc_native_coords T v w ht
    rw [he] at h
    have hi := congrArg (fun x : FiniteNormalGerms.outsideSource (T.kinkCount 6 v) => x.val.1.im)
      ((FiniteNormalGerms.isOpenEmbedding_outsideChart (T.sign 6 v)).injective h)
    change 1 = p.val.1.im at hi
    rw [hp] at hi
    linarith [firstOutsideBase_height T v w t]

theorem firstParentBackbone_injective : Injective (firstParentBackbone T v) := by
  intro x y h
  have he := (FiniteNormalGerms.isOpenEmbedding_outsideChart (T.sign 6 v)).injective h
  exact Subtype.ext (congrArg (fun p : FiniteNormalGerms.outsideSource (T.kinkCount 6 v) => p.val.1.re) he)

def firstParentConnectorLegFamily : C(BranchVertex T v 1 × I,ParentBlock T v) :=
  ⟨fun p => firstParentConnectorLeg T v p.1 p.2, by
    rw [continuous_prod_of_discrete_left]
    exact fun w => (firstParentConnectorLeg T v w).continuous⟩

theorem firstParentConnectorLegFamily_injective :
    Injective (firstParentConnectorLegFamily T v) := by
  rintro ⟨w,t⟩ ⟨u,r⟩ h
  have e := (FiniteNormalGerms.isOpenEmbedding_outsideChart (T.sign 6 v)).injective
    (show firstParentConnectorLeg T v w t = firstParentConnectorLeg T v u r from h)
  have hwu : w = u := by
    by_contra hn
    have hr := congrArg (fun x : FiniteNormalGerms.outsideSource (T.kinkCount 6 v) => x.val.1.re) e
    change (firstOutsideExit T v w).val.1.re = (firstOutsideExit T v u).val.1.re at hr
    rw [firstOutsideExit_base, firstOutsideExit_base] at hr
    exact firstOutsideBase_re_disjoint T v w hn 1 1 hr
  subst u
  refine Prod.ext rfl (Subtype.ext ?_)
  have hi := congrArg (fun x : FiniteNormalGerms.outsideSource (T.kinkCount 6 v) => x.val.1.im) e
  let y := (firstOutsideExit T v w).val.1.im
  change (1-(t:ℝ))*y+(t:ℝ) = (1-(r:ℝ))*y+(r:ℝ) at hi
  have hy : y < 1 := by
    change (firstOutsideExit T v w).val.1.im < 1
    rw [firstOutsideExit_base]
    exact (firstOutsideBase_height T v w 1).trans_lt (by norm_num)
  have hz : (1-y)*((t:ℝ)-(r:ℝ)) = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (ne_of_gt hy)))

theorem firstParentBackbone_off_boundary (x : ParentBackbone T v) :
    firstParentBackbone T v x ∉ FiniteKinkBoundary.boundarySet (T.sign 6 v) :=
  ThreeStageSmoothAtlas.outsideChart_mem _ _

theorem firstParentConnectorLeg_off_boundary (w : BranchVertex T v 1) (t : I) :
    firstParentConnectorLeg T v w t ∉ FiniteKinkBoundary.boundarySet (T.sign 6 v) :=
  ThreeStageSmoothAtlas.outsideChart_mem _ _

end Poincare4D.ActualMitosis
