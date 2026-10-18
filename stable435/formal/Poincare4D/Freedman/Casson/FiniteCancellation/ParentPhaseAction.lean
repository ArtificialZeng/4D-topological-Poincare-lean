import Poincare4D.Freedman.Casson.FiniteCancellation.ParentNormalAction

/-! The same actual whole-parent action preserves the physical boundary
and has one normal phase on both representative branches of the old page. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Poincare4D.CassonNormalProduct
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing BoundaryPeriodicLocal
open GlobalPlumbingBoundaryDefs CoreFramedTubeBridge GeneratorHopfBand GeneratorSeifertSurface

private theorem planeTwist_rotation (negative : Bool) (s : ℝ) (z : Plane) :
    KinkyPlumbing.planeTwist negative ((Circle.exp s : Plane)*z) =
      (Circle.exp (epsilon negative*s) : Plane)*KinkyPlumbing.planeTwist negative z := by
  cases negative
  · simp [KinkyPlumbing.planeTwist,epsilon]
  · simp only [KinkyPlumbing.planeTwist,epsilon,↓reduceIte,neg_one_mul,
      Complex.conjCLE_apply]
    rw [map_mul,Circle.exp_neg,Circle.coe_inv_eq_conj]

theorem physicalAction_hopfProduct (negative : Bool) (s : ℝ) (p : KinkyPlumbing.Ambient) :
    hopfProduct negative (physicalAction negative s p) =
      (Circle.exp (epsilon negative*s) : Plane)*hopfProduct negative p := by
  unfold hopfProduct
  rw [physicalAction,planeTwist_rotation]
  have he : epsilon negative*weight (radialDifference p)*s+
      epsilon negative*((1-weight (radialDifference p))*s)=epsilon negative*s := by ring
  calc
    _ = ((Circle.exp (epsilon negative*weight (radialDifference p)*s) : Plane)*
        (Circle.exp (epsilon negative*((1-weight (radialDifference p))*s)) : Plane))*
        (p.1*KinkyPlumbing.planeTwist negative p.2) := by ring
    _ = _ := by rw [←Circle.coe_mul,←Circle.exp_add,he]

theorem localAction_mem_boundary (negative : Bool) (s : ℝ) (p : LocalPatch negative) :
    localAction negative s p ∈ localBoundary negative ↔ p ∈ localBoundary negative := by
  rw [LocalPlumbingBoundary.localBoundary_iff_norms_ge,
    LocalPlumbingBoundary.localBoundary_iff_norms_ge,localAction_realization]
  rw [(norm_physicalAction negative s _).1,(norm_physicalAction negative s _).2]

theorem outsideAction_mem_boundary (s : ℝ) (p : Outside) :
    outsideAction s p ∈ outsideBoundary ↔ p ∈ outsideBoundary := by
  change ¬(‖((outsideAction s p).1 : Plane)‖<3 ∧ ‖((outsideAction s p).2 : Plane)‖<normalRadius) ↔
    ¬(‖(p.1 : Plane)‖<3 ∧ ‖(p.2 : Plane)‖<normalRadius)
  simp only [outsideAction,norm_mul,Circle.norm_coe,one_mul]

theorem parentAction_mem_boundary (negative : Bool) (s : ℝ) (p : Space negative) :
    parentAction negative (s,p) ∈ boundarySet negative ↔ p ∈ boundarySet negative := by
  induction p using Quot.ind with
  | mk p => cases p with
    | inl p =>
      change localInclusion negative (localAction negative s p) ∈ boundarySet negative ↔
        localInclusion negative p ∈ boundarySet negative
      rw [localInclusion_mem_iff,localInclusion_mem_iff,localAction_mem_boundary]
    | inr p =>
      change outsideInclusion negative (outsideAction s p) ∈ boundarySet negative ↔
        outsideInclusion negative p ∈ boundarySet negative
      rw [outsideInclusion_mem_iff,outsideInclusion_mem_iff,outsideAction_mem_boundary]

def boundaryAction (negative : Bool) : C(ℝ × BoundarySpace negative,BoundarySpace negative) where
  toFun p := ⟨parentAction negative (p.1,p.2.val),
    (parentAction_mem_boundary negative p.1 p.2.val).mpr p.2.property⟩
  continuous_toFun := ((continuous_parentAction negative).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

private theorem signed_exp_one (negative : Bool) (s : ℝ) :
    Circle.exp (epsilon negative*s)=1 ↔ Circle.exp s=1 := by
  cases negative <;> simp [epsilon,Circle.exp_neg]

theorem localCondition_action_iff (negative : Bool) (s : ℝ) (p : LocalPatch negative)
    (hp : localCondition negative p) :
    localCondition negative (localAction negative s p) ↔ Circle.exp s=1 := by
  have hb := (LocalPlumbingBoundary.localBoundary_iff_norms_ge negative p).mp hp.1
  let a : ℝ := ‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius) p).1‖ *
    ‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius) p).2‖
  have ha : 0<a := mul_pos ((by norm_num : (0:ℝ)<normalRadius).trans_le hb.1)
    ((by norm_num : (0:ℝ)<normalRadius).trans_le hb.2)
  have hz : a • (Circle.exp (phaseConstant negative) : Plane) ≠ 0 :=
    smul_ne_zero ha.ne' (by exact norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; norm_num))
  change (_ ∈ localBoundary negative ∧ _ = _) ↔ _
  rw [localAction_mem_boundary]
  simp only [hp.1,true_and]
  rw [localAction_realization,physicalAction_hopfProduct,
    (norm_physicalAction negative s _).1,(norm_physicalAction negative s _).2,hp.2]
  change (Circle.exp (epsilon negative*s) : Plane)*(a • (Circle.exp (phaseConstant negative) : Plane)) =
    a • (Circle.exp (phaseConstant negative) : Plane) ↔ _
  rw [mul_eq_right₀ hz]
  exact (Iff.intro (fun h => Subtype.ext h) (fun h => congrArg Subtype.val h)).trans
    (signed_exp_one negative s)

theorem outsideCondition_action_iff (negative : Bool) (s : ℝ) (p : Outside)
    (hp : outsideCondition negative p) :
    outsideCondition negative (outsideAction s p) ↔ Circle.exp s=1 := by
  have hz : (p.2 : Plane) ≠ 0 := by
    rw [show (p.2 : Plane) = normalRadius • (GeneratorOutsideSurface.surfacePhase negative p.1 : Plane) from hp]
    exact smul_ne_zero (by norm_num [normalRadius])
      (by exact norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; norm_num))
  change (Circle.exp s : Plane)*(p.2 : Plane) =
    normalRadius • (GeneratorOutsideSurface.surfacePhase negative p.1 : Plane) ↔ _
  rw [←show (p.2 : Plane)=normalRadius • (GeneratorOutsideSurface.surfacePhase negative p.1 : Plane) from hp,
    mul_eq_right₀ hz]
  exact ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩

theorem parentAction_surface_iff (negative : Bool) (s : ℝ) (p : Space negative)
    (hp : p∈surfaceSet negative) :
    parentAction negative (s,p)∈surfaceSet negative ↔ Circle.exp s=1 := by
  induction p using Quot.ind with
  | mk p => cases p with
    | inl p => exact localCondition_action_iff negative s p hp
    | inr p => exact outsideCondition_action_iff negative s p hp

theorem parentAction_page_injective (negative : Bool) (p q : surfaceSet negative)
    {s t : ℝ} (hs : |s|<1) (ht : |t|<1)
    (h : parentAction negative (s,p.val)=parentAction negative (t,q.val)) :
    s=t ∧ p=q := by
  have he := congrArg (fun x=>parentAction negative (-t,x)) h
  rw [parentAction_add,parentAction_add,neg_add_cancel,parentAction_zero] at he
  have hmem : parentAction negative (-t+s,p.val)∈surfaceSet negative := he.symm ▸ q.property
  have hex : Circle.exp (-t+s)=1 := (parentAction_surface_iff negative (-t+s) p.val p.property).mp hmem
  rw [Circle.exp_add,Circle.exp_neg] at hex
  have hst : s=t := Circle.exp_injOn_Icc (a:=(-1:ℝ)) (b:=1)
    (by linarith [Real.two_le_pi]) (abs_le.mp hs.le) (abs_le.mp ht.le)
    (inv_mul_eq_one.mp hex).symm
  refine ⟨hst,Subtype.ext ?_⟩
  rw [hst] at h
  exact (parentActionHomeomorph negative t).injective h

end Poincare4D.CassonNormalProduct
