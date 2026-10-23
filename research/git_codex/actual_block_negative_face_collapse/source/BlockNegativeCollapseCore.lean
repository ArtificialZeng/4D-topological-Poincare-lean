import BlockNegativeCollapseTarget
import RelativeCylinderQuotient

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualBlockNegativeFaceCollapse
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualKinkyBlockMappingCylinder RelativeMappingCylinderCollapse
open DifferentialGeometry.Topology.Homotopy (StrongDeformationRetract)
variable {n : ℕ}

theorem realization_core (sign : Fin n → Bool) (c : ActualCore sign) :
    (blockPresentation sign).realization
      (mappingCylinderOriginal (blockProjection sign) c) = c.val :=
  (blockPresentation sign).on_core c

theorem realization_ray (sign : Fin n → Bool) (b : PositiveBoundary sign) (t : I) :
    (blockPresentation sign).realization
      (mappingCylinderProduct (blockProjection sign) (b,t)) = blockRay sign (b,t) := rfl

/-- The whole relative mapping-cylinder fixed set realizes precisely the original
core union the full negative attaching face, not merely the boundary torus. -/
theorem relativeCore_realization (sign : Fin n → Bool) :
    (blockPresentation sign).realization ''
      relativeCore (blockProjection sign) (edge sign) = coreAndNegative sign := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    rcases hp with ⟨c,rfl⟩ | ⟨⟨b,t⟩,⟨hb,_⟩,rfl⟩
    · exact Or.inl (by rw [realization_core]; exact c.property)
    · apply Or.inr
      rw [← (blockPresentation sign).relative_negative_face]
      exact ⟨mappingCylinderProduct (blockProjection sign) (b,t),
        Or.inl ⟨(b,t),⟨hb,mem_univ _⟩,rfl⟩,rfl⟩
  · intro x hx
    rcases hx with ⟨c,rfl⟩ | hx
    · let q : ActualCore sign := ⟨FiniteKinkCore.coreDisk sign c,⟨c,rfl⟩⟩
      exact ⟨mappingCylinderOriginal (blockProjection sign) q,Or.inl ⟨q,rfl⟩,
        realization_core sign q⟩
    · rw [← (blockPresentation sign).relative_negative_face] at hx
      obtain ⟨p,hp,hpx⟩ := hx
      refine ⟨p,?_,hpx⟩
      rcases hp with ⟨q,hq,rfl⟩ | ⟨c,_,rfl⟩
      · exact Or.inr ⟨q,hq,rfl⟩
      · exact Or.inl ⟨c,rfl⟩

/-- Intermediate helper; the actual final producer supplies `D` from the physical edge. -/
theorem exists_negative_motion (sign : Fin n → Bool)
    (D : NDRData (PositiveBoundary sign) (edge sign)) :
    ∃ H : C(I × Block sign,Block sign),
      (∀ x, H (0,x) = x) ∧
      (∀ (s : I) x, x ∈ coreAndNegative sign → H (s,x) = x) ∧
      (∀ x, H (1,x) ∈ coreAndNegative sign) ∧
      (∀ (s : I) (b : PositiveBoundary sign) (t : I),
        H (s,blockRay sign (b,t)) = blockRay sign (cylinderMotion D (s,(b,t)))) := by
  obtain ⟨HC,hC0,hCX,hCA,hCend,hCprod⟩ :=
    relativeMappingCylinderTarget_holds
      (PositiveBoundary sign) (ActualCore sign) (edge sign) D (blockProjection sign)
  let e := (blockPresentation sign).realization
  let H : C(I × Block sign,Block sign) :=
    ⟨fun p => e (HC (p.1,e.symm p.2)),
      e.continuous.comp (HC.continuous.comp
        (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))⟩
  refine ⟨H,?_,?_,?_,?_⟩
  · intro x
    change e (HC (0,e.symm x)) = x
    rw [hC0,e.apply_symm_apply]
  · intro s x hx
    rw [← relativeCore_realization sign] at hx
    obtain ⟨p,hp,rfl⟩ := hx
    change e (HC (s,e.symm (e p))) = e p
    rw [e.symm_apply_apply]
    rcases hp with ⟨c,rfl⟩ | ⟨⟨b,t⟩,⟨hb,_⟩,rfl⟩
    · rw [hCX]
    · rw [hCA s b hb t]
  · intro x
    rw [← relativeCore_realization sign]
    exact ⟨HC (1,e.symm x),hCend (e.symm x),rfl⟩
  · intro s b t
    change e (HC (s,e.symm (blockRay sign (b,t)))) = _
    rw [← realization_ray sign b t,e.symm_apply_apply,hCprod]
    exact realization_ray sign _ _

/-- Package the SAME constructed motion as the reference library's SDR structure. -/
def negativeMotionRetract (sign : Fin n → Bool) (H : C(I × Block sign,Block sign))
    (h0 : ∀ x,H (0,x)=x)
    (hfixed : ∀ (s : I) x,x ∈ coreAndNegative sign → H (s,x)=x)
    (hfinish : ∀ x,H (1,x) ∈ coreAndNegative sign) :
    StrongDeformationRetract (coreAndNegative sign) where
  retraction := ⟨fun x => ⟨H (1,x),hfinish x⟩,
    (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  homotopy := {
    toHomotopy := {
      toContinuousMap := H
      map_zero_left := h0
      map_one_left := fun _ => rfl
    }
    prop' := hfixed
  }

end Poincare4D.ActualBlockNegativeFaceCollapse
