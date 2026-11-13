import CylinderPieces

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.BlockSpineConstruction
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open PlacementContract
variable {n : ℕ}

 theorem cylinderMapCandidate_surjective (s : Fin n → Bool) : Function.Surjective (cylinderMapCandidate s) := by
  intro x
  have hcover : x ∈ range (FiniteKinkPlumbing.localsInclusion s) ∪
      range (FiniteKinkPlumbing.outsideInclusion s) := FiniteKinkPlumbing.inclusions_cover s ▸ mem_univ x
  rcases hcover with ⟨p,rfl⟩ | ⟨p,rfl⟩
  · by_cases hc : (localCoordinates (s p.1) p.2 : KinkyPlumbing.Ambient).1 = 0 ∨
        (localCoordinates (s p.1) p.2 : KinkyPlumbing.Ambient).2 = 0
    · let c : ActualCore s := ⟨FiniteKinkPlumbing.localsInclusion s p,(local_core_iff s p).mpr hc⟩
      exact ⟨mappingCylinderOriginal (collapseCandidate s) c,rfl⟩
    · obtain ⟨q,t,hq,ht,he⟩ := localCylinder_cover (localCoordinates (s p.1) p.2)
        (localCoordinates (s p.1) p.2).property (fun h => hc (Or.inl h)) (fun h => hc (Or.inr h))
      have hqc : q ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
        rcases hq.2.2 with h | h
        · exact Or.inl ⟨h.1,h.2.le⟩
        · exact Or.inr ⟨h.1.le,h.2⟩
      let q' := (localCoordinates (s p.1)).symm ⟨q,hqc⟩
      have hq' : q' ∈ GlobalPlumbingBoundaryDefs.localBoundary (s p.1) := by
        apply (localBoundary_iff_rim (s p.1) q').mpr
        simpa only [q',Homeomorph.apply_symm_apply] using hq
      let a : PositiveBoundary s := ⟨FiniteKinkPlumbing.localsInclusion s ⟨p.1,q'⟩,
        (positive_local_iff s ⟨p.1,q'⟩).mpr hq'⟩
      refine ⟨mappingCylinderProduct (collapseCandidate s) (a,t), ?_⟩
      change FiniteKinkRetraction.homotopyFun s
        (unitInterval.symm t,FiniteKinkPlumbing.localsInclusion s ⟨p.1,q'⟩) = _
      rw [homotopy_localRun]
      apply congrArg (FiniteKinkPlumbing.localInclusion s p.1)
      apply (localCoordinates (s p.1)).injective
      apply Subtype.ext
      rw [localCoordinates_homotopy]
      simpa only [q',Homeomorph.apply_symm_apply] using he
  · by_cases hw : (p.2 : Plane) = 0
    · let c : ActualCore s := ⟨FiniteKinkPlumbing.outsideInclusion s p,(outside_core_iff s p).mpr hw⟩
      exact ⟨mappingCylinderOriginal (collapseCandidate s) c,rfl⟩
    · have hn : 0 < ‖(p.2 : Plane)‖ := norm_pos_iff.mpr hw
      let w : NormalDisk := ⟨(normalRadius / ‖(p.2 : Plane)‖) • (p.2 : Plane),
        mem_closedBall_zero_iff.mpr (by
          rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (by norm_num [normalRadius]) hn)]
          exact (div_mul_cancel₀ _ hn.ne').le)⟩
      have hwr : ‖(w : Plane)‖ = normalRadius := by
        change ‖(normalRadius / ‖(p.2 : Plane)‖) • (p.2 : Plane)‖ = _
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (by norm_num [normalRadius]) hn)]
        exact div_mul_cancel₀ _ hn.ne'
      let a : PositiveBoundary s := ⟨FiniteKinkPlumbing.outsideInclusion s (p.1,w),outside_rim_mem_positive s _ hwr⟩
      let t : I := ⟨‖(p.2 : Plane)‖/normalRadius,
        div_nonneg hn.le (by norm_num [normalRadius]),
        (div_le_one (by norm_num [normalRadius])).mpr (mem_closedBall_zero_iff.mp p.2.2)⟩
      refine ⟨mappingCylinderProduct (collapseCandidate s) (a,t), ?_⟩
      change FiniteKinkRetraction.homotopyFun s (unitInterval.symm t,FiniteKinkPlumbing.outsideInclusion s (p.1,w)) = _
      rw [homotopy_outsideRun]
      apply congrArg (FiniteKinkPlumbing.outsideInclusion s)
      refine Prod.ext rfl (Subtype.ext ?_)
      change (‖(p.2 : Plane)‖/normalRadius) • ((normalRadius/‖(p.2 : Plane)‖) • (p.2 : Plane)) = _
      rw [smul_smul]
      have he : ‖(p.2 : Plane)‖/normalRadius*(normalRadius/‖(p.2 : Plane)‖) = 1 := by field_simp
      rw [he,one_smul]

end Poincare4D.BlockSpineConstruction
