import BlockPortCollapseTarget
import RelativeCylinderQuotient

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualBlockPortRelativeCollapse
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualKinkyBlockMappingCylinder ActualAttachingCoreNDR
open RelativeMappingCylinderCollapse
variable {n : ℕ}

theorem realization_core (sign : Fin n → Bool) (c : ActualCore sign) :
    (blockPresentation sign).realization
      (mappingCylinderOriginal (blockProjection sign) c) = c.val := by
  exact (blockPresentation sign).on_core c

theorem realization_ray (sign : Fin n → Bool) (b : PositiveBoundary sign) (t : I) :
    (blockPresentation sign).realization
      (mappingCylinderProduct (blockProjection sign) (b,t)) = blockRay sign (b,t) := rfl

/-- Intermediate conjugation through the already proved actual block presentation.
The final original theorem supplies `D` from the actual original attaching tube. -/
theorem exists_port_motion (sign : Fin n → Bool) (k : Fin n)
    (D : NDRData (PositiveBoundary sign) (originalCore sign k)) :
    ∃ H : C(I × Block sign,Block sign),
      (∀ x, H (0,x) = x) ∧
      (∀ (s : I) (c : ActualCore sign), H (s,c.val) = c.val) ∧
      (∀ (s : I) (z : loopCircle) (t : I),
        H (s,blockRay sign (originalPositiveTube sign k
          (z,ExplicitFiniteGeneratorTubes.center sign k),t)) =
          blockRay sign (originalPositiveTube sign k
            (z,ExplicitFiniteGeneratorTubes.center sign k),t)) ∧
      (∀ (s : I) x, x ∈ portSpine sign k → H (s,x) = x) ∧
      (∀ x, H (1,x) ∈ portSpine sign k) ∧
      (∀ (s : I) (b : PositiveBoundary sign) (t : I),
        H (s,blockRay sign (b,t)) = blockRay sign (cylinderMotion D (s,(b,t)))) := by
  obtain ⟨HC,hC0,hCX,hCA,hCend,hCprod⟩ :=
    relativeMappingCylinderTarget_holds
      (PositiveBoundary sign) (ActualCore sign) (originalCore sign k) D (blockProjection sign)
  let e := (blockPresentation sign).realization
  let H : C(I × Block sign,Block sign) :=
    ⟨fun p => e (HC (p.1,e.symm p.2)),
      e.continuous.comp (HC.continuous.comp
        (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))⟩
  have hcore (s : I) (c : ActualCore sign) : H (s,c.val) = c.val := by
    change e (HC (s,e.symm c.val)) = c.val
    rw [← realization_core sign c, e.symm_apply_apply, hCX]
  have hray (s : I) (z : loopCircle) (t : I) :
      H (s,blockRay sign (originalPositiveTube sign k
        (z,ExplicitFiniteGeneratorTubes.center sign k),t)) =
      blockRay sign (originalPositiveTube sign k
        (z,ExplicitFiniteGeneratorTubes.center sign k),t) := by
    let b := originalPositiveTube sign k (z,ExplicitFiniteGeneratorTubes.center sign k)
    have hb : b ∈ originalCore sign k := ⟨z,rfl⟩
    change e (HC (s,e.symm (blockRay sign (b,t)))) = blockRay sign (b,t)
    rw [← realization_ray sign b t, e.symm_apply_apply, hCA s b hb t]
  refine ⟨H,?_,hcore,hray,?_,?_,?_⟩
  · intro x
    change e (HC (0,e.symm x)) = x
    rw [hC0,e.apply_symm_apply]
  · intro s x hx
    rcases hx with ⟨c,rfl⟩ | ⟨⟨z,t⟩,rfl⟩
    · exact hcore s ⟨FiniteKinkCore.coreDisk sign c,⟨c,rfl⟩⟩
    · exact hray s z t
  · intro x
    change e (HC (1,e.symm x)) ∈ portSpine sign k
    rcases hCend (e.symm x) with ⟨c,hc⟩ | ⟨⟨b,t⟩,⟨hb,_⟩,hp⟩
    · rw [← hc]
      exact Or.inl (by simpa only [e,realization_core] using c.property)
    · rcases hb with ⟨z,rfl⟩
      rw [← hp]
      exact Or.inr ⟨(z,t), (realization_ray sign _ t).symm⟩
  · intro s b t
    change e (HC (s,e.symm (blockRay sign (b,t)))) = _
    rw [← realization_ray sign b t,e.symm_apply_apply,hCprod]
    exact realization_ray sign _ _

end Poincare4D.ActualBlockPortRelativeCollapse
