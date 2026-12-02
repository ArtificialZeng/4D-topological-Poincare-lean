import ActualDetectorPortCompatibilityProof

/-! The signed product on the original outside piece and both entire rims of
each original local piece. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped ContinuousMap BigOperators
namespace Poincare4D.B7ArbitraryDetector

open GlobalSelfPlumbing FramingInvariant
open FiniteKinkPorts (Base centerReal outsidePort)
open PreferredFramingTraceObligation
variable {n : ℕ} (s : Fin n → Bool)

def signedPortPair (j : Fin n) : C(Base n,Circle) :=
  (basePortPhase (j,false) * basePortPhase (j,true)) ^ signExponent (s j)

def baseProduct : C(Base n,Circle) := ∏ j : Fin n, signedPortPair s j

def outsideMap : C(OutsideExterior s,Circle) :=
  outsideNormalPhase s * (baseProduct s).comp
    ⟨fun p => p.val.1,continuous_fst.comp continuous_subtype_val⟩

def bridgeBase (k : Fin n) : C(LocalBoundary (s k),Plane) where
  toFun q := ((4 * (k : ℝ) + 1 - 2 * ((localClock (s k) q).val) : ℝ) : ℂ) +
    bridgePerturbation (s k) q
  continuous_toFun :=
    (Complex.continuous_ofReal.comp
      (continuous_const.sub ((continuous_subtype_val.comp
        (localClock (s k)).continuous).const_mul 2))).add
      (bridgePerturbation (s k)).continuous

theorem bridgeBase_real_bounds (k : Fin n) (q : LocalBoundary (s k)) :
    4 * (k : ℝ) - 5/4 ≤ (bridgeBase s k q).re ∧
      (bridgeBase s k q).re ≤ 4 * (k : ℝ) + 5/4 := by
  have ht := (localClock (s k) q).property
  have h := abs_le.mp ((Complex.abs_re_le_norm _).trans
    (bridgePerturbation_norm_le (s k) q))
  have he : (bridgeBase s k q).re = 4 * (k : ℝ) + 1 -
      2 * (localClock (s k) q).val + (bridgePerturbation (s k) q).re := by
    change (↑(4 * (k : ℝ) + 1 - 2 * (localClock (s k) q).val) + _ : ℂ).re = _
    rw [Complex.add_re,Complex.ofReal_re]
  rw [he]
  norm_num [portRadius] at h
  constructor <;> linarith [ht.1,ht.2,h.1,h.2]

theorem other_center_outside (k j : Fin n) (h : j ≠ k) (b : Bool) :
    centerReal (j,b) ≤ 4 * (k : ℝ) - 3 ∨ 4 * (k : ℝ) + 3 ≤ centerReal (j,b) := by
  rcases lt_or_gt_of_ne h with hj | hj
  · left
    have hv : (j : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast (show j.val + 1 ≤ k.val from hj)
    cases b <;> simp only [centerReal,Bool.false_eq_true,ite_false,ite_true] <;> linarith
  · right
    have hv : (k : ℝ) + 1 ≤ (j : ℝ) := by
      exact_mod_cast (show k.val + 1 ≤ j.val from hj)
    cases b <;> simp only [centerReal,Bool.false_eq_true,ite_false,ite_true] <;> linarith

theorem bridgeBase_off_other (k j : Fin n) (h : j ≠ k) (b : Bool)
    (q : LocalBoundary (s k)) : bridgeBase s k q - FiniteKinkPorts.center (j,b) ≠ 0 := by
  intro he
  have hr := congrArg Complex.re (sub_eq_zero.mp he)
  change (bridgeBase s k q).re = ((centerReal (j,b) : ℝ) : ℂ).re at hr
  rw [Complex.ofReal_re] at hr
  have hb := bridgeBase_real_bounds s k q
  rcases other_center_outside k j h b with h' | h' <;> linarith [hb.1,hb.2]

def otherPortPhase (k j : Fin n) (h : j ≠ k) (b : Bool) : C(LocalBoundary (s k),Circle) where
  toFun q := phase (bridgeBase s k q - FiniteKinkPorts.center (j,b)) (bridgeBase_off_other s k j h b q)
  continuous_toFun := by
    apply Continuous.subtype_mk
    let f : LocalBoundary (s k) → Plane := fun q => bridgeBase s k q - FiniteKinkPorts.center (j,b)
    have hf : Continuous f := (bridgeBase s k).continuous.sub continuous_const
    exact hf.div (Complex.continuous_ofReal.comp hf.norm)
      (fun q => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (bridgeBase_off_other s k j h b q)))

def localTerm (k j : Fin n) : C(LocalBoundary (s k),Circle) :=
  if h : j = k then 1 else
    (otherPortPhase s k j h false * otherPortPhase s k j h true) ^ signExponent (s j)

def localMap (k : Fin n) : C(LocalBoundary (s k),Circle) :=
  localDetector (s k) * ∏ j : Fin n, localTerm s k j

def outsideRim (k : Fin n) (b : Bool) (p : PortRim) : OutsideExterior s := by
  let z := outsidePort ⟨(k,b),rimParameter p⟩
  have hz : FiniteKinkPlumbing.outsideInclusion s z ∈ FiniteKinkBoundary.boundarySet s := by
    rw [FiniteKinkBoundary.outsideInclusion_mem_iff,FiniteKinkBoundary.outsidePort_mem_boundary_iff]
    exact mem_sphere_zero_iff_norm.mp p.2.property
  have hcore : (⟨_,hz⟩ : ActualFiniteRawBoundaryFilling.RawBoundary s) ∉ outerCoreSet s := by
    rintro ⟨θ,hθ⟩
    have he : FiniteKinkPorts.outerMark
        ((FiniteOuterCoordinates.circleCoordinate n).symm θ,GlobalPlumbingCore.normalZero) = z :=
      (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).injective
        (congrArg Subtype.val hθ)
    have hw : (0 : Plane) = (p.2 : Plane) :=
      congrArg (fun v : FiniteKinkPorts.Outside n => (v.2 : Plane)) he
    have hr := mem_sphere_zero_iff_norm.mp p.2.property
    rw [← hw,norm_zero] at hr
    norm_num [normalRadius] at hr
  exact ⟨z,⟨⟨⟨_,hz⟩,hcore⟩,rfl⟩⟩

theorem bridgeBase_rim (k : Fin n) (b : Bool) (p : PortRim) :
    bridgeBase s k (localPortRim (s k) b p) = ((outsideRim s k b p).val.1 : Plane) := by
  change ((4 * (k : ℝ) + 1 - 2 * (localClock (s k) (localPortRim (s k) b p)).val : ℝ) : ℂ) +
      bridgePerturbation (s k) (localPortRim (s k) b p) = FiniteKinkPorts.center (k,b) + (p.1 : Plane)
  cases b
  · have hp : bridgePerturbation (s k) (localPortRim (s k) false p) = (p.1 : Plane) := by
      have h := bridgeValue_leftPort (s k) p
      change bridgeMain (s k) _ + bridgePerturbation (s k) _ = _ at h
      have hm : bridgeMain (s k) (localPortRim (s k) false p) = 2 := by
        simp [bridgeMain,localClock_leftPort,phaseCoordinate_zero]
      rw [hm] at h
      exact add_left_cancel h
    rw [hp,localClock_leftPort]
    simp [FiniteKinkPorts.center,centerReal]
  · have hp : bridgePerturbation (s k) (localPortRim (s k) true p) = (p.1 : Plane) := by
      have h := bridgeValue_rightPort (s k) p
      change bridgeMain (s k) _ + bridgePerturbation (s k) _ = _ at h
      have hm : bridgeMain (s k) (localPortRim (s k) true p) = -2 := by
        change (2 : ℂ) * (FiniteOuterTorusTwist.phaseCoordinate
          ((((localClock (s k) (localPortRim (s k) true p)).val)/2 : ℝ) :
            DifferentialGeometry.Topology.loopCircle) : Circle) = -2
        rw [localClock_rightPort]
        change (2 : ℂ) * (FiniteOuterTorusTwist.phaseCoordinate
          ((1/2 : ℝ) : DifferentialGeometry.Topology.loopCircle) : Circle) = -2
        rw [phaseCoordinate_half]
        norm_num
      rw [hm] at h
      exact add_left_cancel h
    rw [hp,localClock_rightPort]
    change ((4 * (k : ℝ) + 1 - 2 * 1 : ℝ) : ℂ) + (p.1 : Plane) =
      ((4 * (k : ℝ) + (-1) : ℝ) : ℂ) + (p.1 : Plane)
    push_cast
    ring

theorem otherPortPhase_rim (k j : Fin n) (h : j ≠ k) (b c : Bool) (p : PortRim) :
    otherPortPhase s k j h c (localPortRim (s k) b p) =
      basePortPhase (j,c) (outsideRim s k b p).val.1 := by
  apply Subtype.ext
  change (bridgeBase s k (localPortRim (s k) b p) - FiniteKinkPorts.center (j,c)) /
      (‖bridgeBase s k (localPortRim (s k) b p) - FiniteKinkPorts.center (j,c)‖ : ℂ) =
    (((outsideRim s k b p).val.1 : Plane) - FiniteKinkPorts.center (j,c)) /
      (‖((outsideRim s k b p).val.1 : Plane) - FiniteKinkPorts.center (j,c)‖ : ℂ)
  rw [bridgeBase_rim]

private theorem ownPortPhase_rim (k : Fin n) (b c : Bool) (p : PortRim) :
    basePortPhase (k,c) (outsideRim s k b p).val.1 =
      basePortPhase ((0 : Fin 1),c) (outsidePortRim (s k) b p).val.1 := by
  apply Subtype.ext
  have h : FiniteKinkPorts.center (k,b) + (p.1 : Plane) - FiniteKinkPorts.center (k,c) =
      FiniteKinkPorts.center ((0 : Fin 1),b) + (p.1 : Plane) - FiniteKinkPorts.center ((0 : Fin 1),c) := by
    cases b <;> cases c <;> simp only [FiniteKinkPorts.center,centerReal,Bool.false_eq_true,ite_false,ite_true,
      Fin.val_zero,Nat.cast_zero,mul_zero,zero_add] <;> push_cast <;> ring
  change (FiniteKinkPorts.center (k,b) + (p.1 : Plane) - FiniteKinkPorts.center (k,c)) /
      (‖FiniteKinkPorts.center (k,b) + (p.1 : Plane) - FiniteKinkPorts.center (k,c)‖ : ℂ) = _
  rw [h]
  rfl

theorem full_rim (k : Fin n) (b : Bool) (p : PortRim) :
    localMap s k (localPortRim (s k) b p) = outsideMap s (outsideRim s k b p) := by
  let q := localPortRim (s k) b p
  let x := outsideRim s k b p
  let z := x.val.1
  have hnormal : outsideNormalPhase s x =
      outsideNormalPhase (oneSign (s k)) (outsidePortRim (s k) b p) := rfl
  have hlocal : localDetector (s k) q = outsideNormalPhase s x * signedPortPair s k z := by
    rw [actual_detector_port_compatibility (s k) b p,hnormal]
    change _ = _ * ((basePortPhase (k,false) z * basePortPhase (k,true) z) ^ signExponent (s k))
    rw [ownPortPhase_rim,ownPortPhase_rim]
    rfl
  have hprod : (∏ j : Fin n, localTerm s k j q) =
      ∏ j ∈ (Finset.univ.erase k : Finset (Fin n)), signedPortPair s j z := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    rw [show localTerm s k k q = 1 by simp [localTerm],one_mul]
    apply Finset.prod_congr rfl
    intro j hj
    have hjk := (Finset.mem_erase.mp hj).1
    simp only [localTerm,dite_eq_right hjk]
    simp only [ContinuousMap.zpow_apply,ContinuousMap.mul_apply]
    change (otherPortPhase s k j hjk false (localPortRim (s k) b p) *
      otherPortPhase s k j hjk true (localPortRim (s k) b p)) ^ signExponent (s j) = _
    rw [otherPortPhase_rim,otherPortPhase_rim]
    simp only [signedPortPair,ContinuousMap.zpow_apply,ContinuousMap.mul_apply]
    rfl
  change localMap s k q = outsideMap s x
  simp only [localMap,outsideMap,baseProduct,ContinuousMap.mul_apply,ContinuousMap.comp_apply,
    ContinuousMap.prod_apply]
  change localDetector (s k) q * (∏ j : Fin n, localTerm s k j q) =
    outsideNormalPhase s x * (∏ j : Fin n, signedPortPair s j z)
  rw [hlocal,hprod,mul_assoc]
  exact congrArg (fun c : Circle => outsideNormalPhase s x * c)
    (Finset.mul_prod_erase (s := Finset.univ) (fun j : Fin n => signedPortPair s j z) (Finset.mem_univ k))

end Poincare4D.B7ArbitraryDetector
