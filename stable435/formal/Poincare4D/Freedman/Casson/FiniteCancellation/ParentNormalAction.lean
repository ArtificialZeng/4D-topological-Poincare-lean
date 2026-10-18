import Poincare4D.Freedman.Casson.FiniteCancellation.PortCoverage
import Mathlib.Topology.CompactOpen

/-! A single actual normal action on the original whole plumbing parent.
The radial weights are the literal weights of the periodic local family.
Both full solid-torus port maps commute with this action. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Poincare4D.CassonNormalProduct
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing BoundaryPeriodicLocal
open CoreFramedTubeBridge GeneratorHopfBand

def radialDifference (p : KinkyPlumbing.Ambient) : ℝ := ‖p.1‖ - ‖p.2‖

def physicalAction (negative : Bool) (s : ℝ) (p : KinkyPlumbing.Ambient) : KinkyPlumbing.Ambient :=
  ((Circle.exp (epsilon negative * weight (radialDifference p) * s) : Plane) * p.1,
   (Circle.exp ((1 - weight (radialDifference p)) * s) : Plane) * p.2)

theorem norm_physicalAction (negative : Bool) (s : ℝ) (p : KinkyPlumbing.Ambient) :
    ‖(physicalAction negative s p).1‖ = ‖p.1‖ ∧
      ‖(physicalAction negative s p).2‖ = ‖p.2‖ := by
  simp only [physicalAction, norm_mul, Circle.norm_coe, one_mul, and_self]

theorem radialDifference_physicalAction (negative : Bool) (s : ℝ) (p : KinkyPlumbing.Ambient) :
    radialDifference (physicalAction negative s p) = radialDifference p := by
  unfold radialDifference
  rw [(norm_physicalAction negative s p).1, (norm_physicalAction negative s p).2]

theorem continuous_physicalAction (negative : Bool) :
    Continuous (fun p : ℝ × KinkyPlumbing.Ambient => physicalAction negative p.1 p.2) := by
  unfold physicalAction radialDifference
  fun_prop

theorem physicalAction_zero (negative : Bool) (p : KinkyPlumbing.Ambient) :
    physicalAction negative 0 p = p := by simp [physicalAction]

theorem physicalAction_add (negative : Bool) (s t : ℝ) (p : KinkyPlumbing.Ambient) :
    physicalAction negative s (physicalAction negative t p) = physicalAction negative (s+t) p := by
  calc
    physicalAction negative s (physicalAction negative t p) =
        ((Circle.exp (epsilon negative * weight (radialDifference p) * s) : Plane) *
          (physicalAction negative t p).1,
         (Circle.exp ((1-weight (radialDifference p))*s) : Plane) *
          (physicalAction negative t p).2) := by
      rw [physicalAction, radialDifference_physicalAction]
    _ = physicalAction negative (s+t) p := by
      simp only [physicalAction, mul_add, Circle.exp_add, Circle.coe_mul]
      apply Prod.ext <;> ring

theorem physicalAction_mem_cross (negative : Bool) (s : ℝ) (p : KinkyPlumbing.Ambient) :
    physicalAction negative s p ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius ↔
      p ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  simp only [KinkyPlumbing.closedCrossSet, KinkyPlumbing.closedTube, mem_union,
    mem_ofPred_eq, (norm_physicalAction negative s p).1, (norm_physicalAction negative s p).2]

private def crossAction (negative : Bool) (s : ℝ)
    (p : KinkyPlumbing.closedCrossSet normalRadius portRadius) :
    KinkyPlumbing.closedCrossSet normalRadius portRadius :=
  ⟨physicalAction negative s p, (physicalAction_mem_cross negative s p).mpr p.property⟩

def localAction (negative : Bool) (s : ℝ) (p : LocalPatch negative) : LocalPatch negative :=
  (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).symm
    (crossAction negative s
      (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius) p))

theorem localAction_realization (negative : Bool) (s : ℝ) (p : LocalPatch negative) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (localAction negative s p) =
      physicalAction negative s (KinkyPlumbing.closedRealization negative (by norm_num) p) := by
  exact congrArg Subtype.val
    ((KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num)).apply_symm_apply _)

theorem continuous_localAction (negative : Bool) :
    Continuous (fun p : ℝ × LocalPatch negative => localAction negative p.1 p.2) := by
  let h := KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)
  have hh : Continuous (fun p : LocalPatch negative => (h p : KinkyPlumbing.Ambient)) :=
    continuous_subtype_val.comp h.continuous
  have hc := (continuous_physicalAction negative).comp
    (continuous_fst.prodMk (hh.comp continuous_snd))
  exact h.symm.continuous.comp (hc.subtype_mk _)

theorem localAction_zero (negative : Bool) (p : LocalPatch negative) : localAction negative 0 p = p := by
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num)).injective
  apply Subtype.ext
  change KinkyPlumbing.closedRealization negative _ (localAction negative 0 p) =
    KinkyPlumbing.closedRealization negative _ p
  rw [localAction_realization, physicalAction_zero]

theorem localAction_add (negative : Bool) (s t : ℝ) (p : LocalPatch negative) :
    localAction negative s (localAction negative t p) = localAction negative (s+t) p := by
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num)).injective
  apply Subtype.ext
  change KinkyPlumbing.closedRealization negative _ (localAction negative s (localAction negative t p)) =
    KinkyPlumbing.closedRealization negative _ (localAction negative (s+t) p)
  simp only [localAction_realization, physicalAction_add]

def outsideAction (s : ℝ) (p : Outside) : Outside :=
  (p.1, ⟨(Circle.exp s : Plane) * (p.2 : Plane), by
    simpa only [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul] using p.2.property⟩)

theorem continuous_outsideAction : Continuous (fun p : ℝ × Outside => outsideAction p.1 p.2) := by
  exact (continuous_fst.comp continuous_snd).prodMk
    (((continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).subtype_mk _)

theorem outsideAction_zero (p : Outside) : outsideAction 0 p = p := by
  unfold outsideAction
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp

theorem outsideAction_add (s t : ℝ) (p : Outside) :
    outsideAction s (outsideAction t p) = outsideAction (s+t) p := by
  unfold outsideAction
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp only [Circle.exp_add, Circle.coe_mul]
    ring

def traceAction (s : ℝ) (p : Ports) : Ports :=
  (p.1, p.2.1, ⟨(Circle.exp s : Plane) * (p.2.2 : Plane), by
    simpa only [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul] using p.2.2.property⟩)

private theorem weight_of_gap_le {σ : ℝ} (h : gap ≤ σ) : weight σ = 0 := by
  unfold weight
  have hd : (gap/2-σ)/gap ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [gap_pos]) gap_pos.le
  rw [max_eq_left hd]
  norm_num

private theorem weight_of_le_neg_gap {σ : ℝ} (h : σ ≤ -gap) : weight σ = 1 := by
  unfold weight
  have hd : 1 ≤ (gap/2-σ)/gap := (le_div_iff₀ gap_pos).mpr (by linarith [gap_pos])
  rw [max_eq_right (zero_le_one.trans hd), min_eq_left hd]

theorem localAction_port (negative : Bool) (s : ℝ) (p : Ports) :
    localAction negative s (localPorts negative p) = localPorts negative (traceAction s p) := by
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num)).injective
  apply Subtype.ext
  change KinkyPlumbing.closedRealization negative _ (localAction negative s (localPorts negative p)) =
    KinkyPlumbing.closedRealization negative _ (localPorts negative (traceAction s p))
  rw [localAction_realization, GlobalPlumbingCore.localPorts_realization,
    GlobalPlumbingCore.localPorts_realization]
  rcases p with ⟨b,z,w⟩
  have hz : ‖(z : Plane)‖ = portRadius := mem_sphere_zero_iff_norm.mp z.property
  have hw : ‖(w : Plane)‖ ≤ normalRadius := mem_closedBall_zero_iff.mp w.property
  cases b
  · have hweight : weight (radialDifference ((z : Plane),(w : Plane))) = 0 := by
      apply weight_of_gap_le
      dsimp [radialDifference, gap]
      rw [hz]
      linarith
    simp only [traceAction, physicalAction, hweight, mul_zero, zero_mul, Circle.exp_zero,
      Circle.coe_one, one_mul, sub_zero, Bool.false_eq_true, ↓reduceIte]
  · have hweight : weight (radialDifference (KinkyPlumbing.signedSwap negative ((z : Plane),(w : Plane)))) = 1 := by
      apply weight_of_le_neg_gap
      simp only [radialDifference, KinkyPlumbing.signedSwap_apply, KinkyPlumbing.norm_planeTwist]
      dsimp [gap]
      rw [hz]
      linarith
    rw [show (traceAction s (true,z,w)).1 = true from rfl]
    change physicalAction negative s (KinkyPlumbing.signedSwap negative ((z : Plane),(w : Plane))) =
      KinkyPlumbing.signedSwap negative ((z : Plane),(Circle.exp s : Plane)*(w : Plane))
    rw [physicalAction, hweight]
    simp only [mul_one, sub_self, zero_mul, Circle.exp_zero,
      Circle.coe_one, one_mul, KinkyPlumbing.signedSwap_apply]
    cases negative
    · simp [epsilon, KinkyPlumbing.planeTwist]
    · simp only [epsilon, ↓reduceIte, neg_one_mul, KinkyPlumbing.planeTwist,
        Complex.conjCLE_apply, map_mul, Circle.exp_neg, Circle.coe_inv_eq_conj]

theorem outsideAction_port (s : ℝ) (p : Ports) :
    outsideAction s (outsidePorts p) = outsidePorts (traceAction s p) := rfl

private def representativeAction (negative : Bool) (s : ℝ) : LocalPatch negative ⊕ Outside → Space negative :=
  Sum.elim (fun p => localInclusion negative (localAction negative s p))
    (fun p => outsideInclusion negative (outsideAction s p))

private theorem representativeAction_rel (negative : Bool) (s : ℝ)
    (x y : LocalPatch negative ⊕ Outside) (h : adjunctionRel (localPorts negative) outsidePorts x y) :
    representativeAction negative s x = representativeAction negative s y := by
  rcases h with ⟨p,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · change localInclusion negative (localAction negative s (localPorts negative p)) =
      outsideInclusion negative (outsideAction s (outsidePorts p))
    rw [localAction_port, outsideAction_port]
    exact innerPort_coherence negative (traceAction s p)
  · change outsideInclusion negative (outsideAction s (outsidePorts p)) =
      localInclusion negative (localAction negative s (localPorts negative p))
    rw [localAction_port, outsideAction_port]
    exact (innerPort_coherence negative (traceAction s p)).symm

def parentAction (negative : Bool) (p : ℝ × Space negative) : Space negative :=
  Quot.lift (representativeAction negative p.1) (representativeAction_rel negative p.1) p.2

theorem parentAction_local (negative : Bool) (s : ℝ) (p : LocalPatch negative) :
    parentAction negative (s,localInclusion negative p) = localInclusion negative (localAction negative s p) := rfl

theorem parentAction_outside (negative : Bool) (s : ℝ) (p : Outside) :
    parentAction negative (s,outsideInclusion negative p) = outsideInclusion negative (outsideAction s p) := rfl

theorem continuous_parentAction (negative : Bool) : Continuous (parentAction negative) := by
  apply (isQuotientMap_adjunctionMk (localPorts negative) outsidePorts).continuous_lift_prod_right
  have heq : (fun p : ℝ × (LocalPatch negative ⊕ Outside) =>
      parentAction negative (p.1,adjunctionMk (localPorts negative) outsidePorts p.2)) =
      (Sum.elim
        (fun p : ℝ × LocalPatch negative => localInclusion negative (localAction negative p.1 p.2))
        (fun p : ℝ × Outside => outsideInclusion negative (outsideAction p.1 p.2))) ∘
        Homeomorph.prodSumDistrib := by
    funext p
    rcases p with ⟨s,p|p⟩ <;> rfl
  rw [heq]
  exact (Continuous.sumElim
    ((isClosedEmbedding_localInclusion negative).continuous.comp (continuous_localAction negative))
    ((isClosedEmbedding_outsideInclusion negative).continuous.comp continuous_outsideAction)).comp
      Homeomorph.prodSumDistrib.continuous

theorem parentAction_zero (negative : Bool) (p : Space negative) : parentAction negative (0,p) = p := by
  induction p using Quot.ind with
  | mk p => cases p with
    | inl p => exact congrArg (localInclusion negative) (localAction_zero negative p)
    | inr p => exact congrArg (outsideInclusion negative) (outsideAction_zero p)

theorem parentAction_add (negative : Bool) (s t : ℝ) (p : Space negative) :
    parentAction negative (s,parentAction negative (t,p)) = parentAction negative (s+t,p) := by
  induction p using Quot.ind with
  | mk p => cases p with
    | inl p => exact congrArg (localInclusion negative) (localAction_add negative s t p)
    | inr p => exact congrArg (outsideInclusion negative) (outsideAction_add s t p)

def parentActionHomeomorph (negative : Bool) (s : ℝ) : Space negative ≃ₜ Space negative where
  toFun p := parentAction negative (s,p)
  invFun p := parentAction negative (-s,p)
  left_inv p := by
    change parentAction negative (-s,parentAction negative (s,p)) = p
    rw [parentAction_add, neg_add_cancel, parentAction_zero]
  right_inv p := by
    change parentAction negative (s,parentAction negative (-s,p)) = p
    rw [parentAction_add, add_neg_cancel, parentAction_zero]
  continuous_toFun := (continuous_parentAction negative).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (continuous_parentAction negative).comp (continuous_const.prodMk continuous_id)

end Poincare4D.CassonNormalProduct
