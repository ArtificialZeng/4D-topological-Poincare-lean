import MultiportBlockTarget
import MultiportNDRMain
import BlockPortCollapseCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualMultiportCoreNDR
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualAttachingCoreNDR RelativeMappingCylinderCollapse
open ActualKinkyBlockMappingCylinder ActualBlockPortRelativeCollapse
variable {n : ℕ}

/-- The same block presentation transports the all-port relative cylinder
deformation. The final producer supplies `D` internally from original ports. -/
theorem exists_all_port_motion (sign : Fin n → Bool)
    (D : NDRData (PositiveBoundary sign) (allOriginalCores sign)) :
    ∃ H : C(I × Block sign,Block sign),
      (∀ x, H (0,x) = x) ∧
      (∀ (s : I) (c : ActualCore sign), H (s,c.val) = c.val) ∧
      (∀ (s : I) x, x ∈ allPortSpine sign → H (s,x) = x) ∧
      (∀ x, H (1,x) ∈ allPortSpine sign) ∧
      (∀ (s : I) (b : PositiveBoundary sign) (t : I),
        H (s,blockRay sign (b,t)) = blockRay sign (cylinderMotion D (s,(b,t)))) := by
  obtain ⟨HC,hC0,hCX,hCA,hCend,hCprod⟩ :=
    relativeMappingCylinderTarget_holds (PositiveBoundary sign) (ActualCore sign)
      (allOriginalCores sign) D (blockProjection sign)
  let e := (blockPresentation sign).realization
  let H : C(I × Block sign,Block sign) :=
    ⟨fun p => e (HC (p.1,e.symm p.2)),
      e.continuous.comp (HC.continuous.comp
        (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))⟩
  have hcore (s : I) (c : ActualCore sign) : H (s,c.val) = c.val := by
    change e (HC (s,e.symm c.val)) = c.val
    rw [← realization_core sign c,e.symm_apply_apply,hCX]
  have hray (s : I) (k : Fin n) (z : loopCircle) (t : I) :
      H (s,blockRay sign (originalPositiveTube sign k
        (z,ExplicitFiniteGeneratorTubes.center sign k),t)) =
      blockRay sign (originalPositiveTube sign k
        (z,ExplicitFiniteGeneratorTubes.center sign k),t) := by
    let b := originalPositiveTube sign k (z,ExplicitFiniteGeneratorTubes.center sign k)
    have hb : b ∈ allOriginalCores sign := ⟨k,z,rfl⟩
    change e (HC (s,e.symm (blockRay sign (b,t)))) = blockRay sign (b,t)
    rw [← realization_ray sign b t,e.symm_apply_apply,hCA s b hb t]
  refine ⟨H,?_,hcore,?_,?_,?_⟩
  · intro x
    change e (HC (0,e.symm x)) = x
    rw [hC0,e.apply_symm_apply]
  · intro s x hx
    rcases hx with ⟨c,rfl⟩ | ⟨k,z,t,rfl⟩
    · exact hcore s ⟨FiniteKinkCore.coreDisk sign c,⟨c,rfl⟩⟩
    · exact hray s k z t
  · intro x
    change e (HC (1,e.symm x)) ∈ allPortSpine sign
    rcases hCend (e.symm x) with ⟨c,hc⟩ | ⟨⟨b,t⟩,⟨hb,_⟩,hp⟩
    · rw [←hc]
      exact Or.inl (by simpa only [e,realization_core] using c.property)
    · rcases hb with ⟨k,z,rfl⟩
      rw [←hp]
      exact Or.inr ⟨k,z,t,(realization_ray sign _ t).symm⟩
  · intro s b t
    change e (HC (s,e.symm (blockRay sign (b,t)))) = _
    rw [← realization_ray sign b t,e.symm_apply_apply,hCprod]
    exact realization_ray sign _ _

theorem actualMultiportBlockCollapseTarget_holds : actualMultiportBlockCollapseTarget := by
  intro n sign
  obtain ⟨D,hm,hd,hK⟩ := actualMultiportCoreNDRTarget_holds n sign
  obtain ⟨H,h0,hcore,hfixed,hend,hformula⟩ := exists_all_port_motion sign D
  refine ⟨D,hm,hd,hK,H,h0,hcore,hfixed,hend,hformula,?_⟩
  intro k s z w t
  rw [hformula]
  change blockRay sign
    (D.motion (motionTime s t (D.distance (originalPositiveTube sign k (z,w))),
      originalPositiveTube sign k (z,w)),
      cylinderHeight s t (D.distance (originalPositiveTube sign k (z,w)))) = _
  rw [hm]

theorem allPortSpine_zero (sign : Fin 0 → Bool) :
    allPortSpine sign = range (FiniteKinkCore.coreDisk sign) := by
  ext x
  simp [allPortSpine]

#print axioms actualMultiportBlockCollapseTarget_holds
end Poincare4D.ActualMultiportCoreNDR
