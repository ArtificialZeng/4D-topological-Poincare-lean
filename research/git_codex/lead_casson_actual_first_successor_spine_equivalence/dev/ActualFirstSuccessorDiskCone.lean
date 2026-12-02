import ActualFirstSuccessorFilling

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Metric Topology ContinuousMap unitInterval Function
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv

def firstCircleConst : C(loopCircle,Unit) := ContinuousMap.const _ ()

abbrev FirstCircleCone := MappingCylinder firstCircleConst

def firstConePhase : loopCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

def firstConePoint (z : loopCircle) (t : I) : closedBall (0 : ℂ) 1 :=
  ⟨(t : ℝ) • (firstConePhase z : ℂ), mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_of_nonneg t.2.1, Circle.norm_coe, mul_one]
    exact t.2.2)⟩

def firstConeZero : closedBall (0 : ℂ) 1 := ⟨0,by simp⟩

def firstConeToDisk : C(FirstCircleCone,closedBall (0 : ℂ) 1) :=
  mappingCylinderDesc firstCircleConst
    ⟨fun p => firstConePoint p.1 p.2, (continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp (firstConePhase.continuous.comp continuous_fst)) |>.subtype_mk _⟩
    (ContinuousMap.const Unit firstConeZero) (fun z => by
      apply Subtype.ext
      change (0 : ℝ) • (firstConePhase z : ℂ) = 0
      simp)

theorem firstConeToDisk_product (z : loopCircle) (t : I) :
    firstConeToDisk (mappingCylinderProduct firstCircleConst (z,t)) = firstConePoint z t := rfl

private theorem firstConePoint_norm (z : loopCircle) (t : I) :
    ‖(firstConePoint z t : ℂ)‖ = (t : ℝ) := by
  change ‖(t : ℝ) • (firstConePhase z : ℂ)‖ = (t : ℝ)
  rw [norm_smul, Real.norm_of_nonneg t.2.1, Circle.norm_coe, mul_one]

theorem firstConeToDisk_injective : Injective firstConeToDisk := by
  intro x y h
  induction x using Quot.ind with
  | mk x =>
    induction y using Quot.ind with
    | mk y =>
      rcases x with ⟨a,t⟩ | ⟨⟩ <;> rcases y with ⟨b,s⟩ | ⟨⟩
      · change firstConePoint a t = firstConePoint b s at h
        have ht : t = s := by
          apply Subtype.ext
          simpa only [firstConePoint_norm] using congrArg (fun p : closedBall (0 : ℂ) 1 => ‖(p:ℂ)‖) h
        subst s
        by_cases ht : t = 0
        · subst t
          change mappingCylinderProduct firstCircleConst (a,0) = mappingCylinderProduct firstCircleConst (b,0)
          rw [mappingCylinder_seam, mappingCylinder_seam]
        · have hscalar : (t:ℝ) ≠ 0 := fun he => ht (Subtype.ext he)
          have hp := congrArg (fun p : closedBall (0 : ℂ) 1 => (t:ℝ)⁻¹ • (p:ℂ)) h
          change (t:ℝ)⁻¹ • ((t:ℝ) • (firstConePhase a:ℂ)) =
            (t:ℝ)⁻¹ • ((t:ℝ) • (firstConePhase b:ℂ)) at hp
          simp only [smul_smul, inv_mul_cancel₀ hscalar, one_smul] at hp
          have hab := firstConePhase.injective (Subtype.ext hp)
          subst b
          rfl
      · change firstConePoint a t = firstConeZero at h
        have ht : t = 0 := by
          apply Subtype.ext
          change (_ : ℝ) = 0
          simpa only [firstConePoint_norm, firstConeZero, norm_zero] using
            congrArg (fun p : closedBall (0 : ℂ) 1 => ‖(p:ℂ)‖) h
        subst t
        exact mappingCylinder_seam firstCircleConst a
      · change firstConeZero = firstConePoint b s at h
        have hs : s = 0 := by
          apply Subtype.ext
          change (_ : ℝ) = 0
          simpa only [firstConePoint_norm, firstConeZero, norm_zero] using
            congrArg (fun p : closedBall (0 : ℂ) 1 => ‖(p:ℂ)‖) h.symm
        subst s
        exact (mappingCylinder_seam firstCircleConst b).symm
      · rfl

theorem firstConeToDisk_surjective : Surjective firstConeToDisk := by
  intro p
  by_cases h : (p : ℂ) = 0
  · exact ⟨mappingCylinderOriginal firstCircleConst (),Subtype.ext h.symm⟩
  · let r : I := ⟨‖(p:ℂ)‖,norm_nonneg _,mem_closedBall_zero_iff.mp p.2⟩
    have hr : 0 < ‖(p:ℂ)‖ := norm_pos_iff.mpr h
    let z : Circle := ⟨‖(p:ℂ)‖⁻¹ • (p:ℂ),mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne'])⟩
    refine ⟨mappingCylinderProduct firstCircleConst (firstConePhase.symm z,r),?_⟩
    rw [firstConeToDisk_product]
    apply Subtype.ext
    change ‖(p:ℂ)‖ • (firstConePhase (firstConePhase.symm z) : ℂ) = (p:ℂ)
    rw [Homeomorph.apply_symm_apply]
    change ‖(p:ℂ)‖ • (‖(p:ℂ)‖⁻¹ • (p:ℂ)) = (p:ℂ)
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

def firstCircleConeHomeomorph : FirstCircleCone ≃ₜ closedBall (0 : ℂ) 1 := by
  letI : CompactSpace FirstCircleCone :=
    (isQuotientMap_adjunctionMk (fun z : loopCircle => (z,(0 : I))) firstCircleConst).surjective.compactSpace
      (continuous_adjunctionMk _ _)
  exact (Equiv.ofBijective firstConeToDisk ⟨firstConeToDisk_injective,firstConeToDisk_surjective⟩).toHomeomorphOfContinuousClosed firstConeToDisk.continuous firstConeToDisk.continuous.isClosedMap

def firstCircleConeRim : FirstCircleCone := freeEnd firstCircleConst 0

def firstCircleConeMotion : (ContinuousMap.id FirstCircleCone).Homotopy
    (ContinuousMap.const FirstCircleCone firstCircleConeRim) := by
  let e := firstCircleConeHomeomorph
  let b := e firstCircleConeRim
  let h : C(I × closedBall (0 : ℂ) 1,closedBall (0 : ℂ) 1) :=
    ⟨fun p => ⟨(1-(p.1:ℝ)) • (p.2:ℂ) + (p.1:ℝ) • (b:ℂ),
        (convex_closedBall (0:ℂ) 1) p.2.2 b.2 (sub_nonneg.mpr p.1.2.2) p.1.2.1 (by ring)⟩,
      (show Continuous (fun p : I × closedBall (0 : ℂ) 1 =>
        (1-(p.1:ℝ)) • (p.2:ℂ) + (p.1:ℝ) • (b:ℂ)) by fun_prop).subtype_mk _⟩
  refine ⟨((e.symm : C(_, _)).comp (h.comp
    (ContinuousMap.fst.prodMk ((e : C(_, _)).comp ContinuousMap.snd)))), ?_, ?_⟩
  · intro x
    change e.symm (h (0,e x)) = x
    have he : h (0,e x) = e x := by
      apply Subtype.ext
      change (1-0:ℝ) • (e x:ℂ)+(0:ℝ) • (b:ℂ) = (e x:ℂ)
      simp
    rw [he,Homeomorph.symm_apply_apply]
  · intro x
    change e.symm (h (1,e x)) = firstCircleConeRim
    have he : h (1,e x) = b := by
      apply Subtype.ext
      change (1-1:ℝ) • (e x:ℂ)+(1:ℝ) • (b:ℂ) = (b:ℂ)
      simp
    rw [he,Homeomorph.symm_apply_apply]

theorem firstCircleConeMotion_fixed (u : I) :
    firstCircleConeMotion (u,firstCircleConeRim) = firstCircleConeRim := by
  let e := firstCircleConeHomeomorph
  apply e.injective
  rw [show e (firstCircleConeMotion (u,firstCircleConeRim)) =
      e (e.symm ⟨(1-(u:ℝ)) • (e firstCircleConeRim:ℂ)+(u:ℝ) • (e firstCircleConeRim:ℂ),_⟩) from rfl,
        Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change (1-(u:ℝ)) • (e firstCircleConeRim:ℂ)+(u:ℝ) • (e firstCircleConeRim:ℂ) =
    (e firstCircleConeRim:ℂ)
  rw [← add_smul, sub_add_cancel, one_smul]

end Poincare4D.ActualMitosis
