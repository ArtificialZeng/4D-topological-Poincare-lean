import RawBoundaryPortContraction

/-! The concrete radial quotient of the small source disk turns the
constructed original-boundary contraction into genuine disk fillings. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualRawCorrectedTraceBridge
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing unitInterval

def smallDiskCone : C(I × loopCircle,GlobalPlumbingCore.SmallDisk) :=
  ⟨fun p => ⟨(p.1:ℝ) • (portCircle p.2 : Plane), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg p.1.property.1, mem_sphere_zero_iff_norm.mp (portCircle p.2).property]
      have hr : 0 ≤ portRadius := by norm_num [portRadius]
      nlinarith [p.1.property.2]⟩,
    by unfold portCircle; fun_prop⟩

theorem smallDiskCone_norm (p : I × loopCircle) :
    ‖(smallDiskCone p : Plane)‖ = (p.1:ℝ)*portRadius := by
  change ‖(p.1:ℝ) • (portCircle p.2 : Plane)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg p.1.property.1,
    mem_sphere_zero_iff_norm.mp (portCircle p.2).property]

theorem smallDiskCone_surjective : Surjective smallDiskCone := by
  intro z
  by_cases hz : (z:Plane) = 0
  · refine ⟨(0,0), ?_⟩
    apply Subtype.ext
    simpa [smallDiskCone] using hz.symm
  · have hn : 0 < ‖(z:Plane)‖ := norm_pos_iff.mpr hz
    let u : Circle := ⟨(‖(z:Plane)‖⁻¹ : ℝ) • (z:Plane), by
      change (‖(z:Plane)‖⁻¹ : ℝ) • (z:Plane) ∈ sphere (0:Plane) 1
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']⟩
    let t : I := ⟨‖(z:Plane)‖/portRadius, by
      constructor
      · exact div_nonneg (norm_nonneg _) (by norm_num [portRadius])
      · exact (div_le_one (by norm_num [portRadius])).mpr
          (mem_closedBall_zero_iff.mp z.property)⟩
    refine ⟨(t,FiniteOuterTorusTwist.phaseCoordinate.symm u), ?_⟩
    apply Subtype.ext
    change (t:ℝ) • ((portRadius:ℂ) *
      (FiniteOuterTorusTwist.phaseCoordinate (FiniteOuterTorusTwist.phaseCoordinate.symm u) : ℂ)) = _
    rw [Homeomorph.apply_symm_apply]
    change (‖(z:Plane)‖/portRadius) • ((portRadius:ℂ) *
      ((‖(z:Plane)‖⁻¹ : ℝ) • (z:Plane))) = _
    change (‖(z:Plane)‖/portRadius) •
      (portRadius • ((‖(z:Plane)‖⁻¹ : ℝ) • (z:Plane))) = _
    rw [smul_smul,smul_smul]
    have hc : ‖(z:Plane)‖/portRadius*portRadius*‖(z:Plane)‖⁻¹ = 1 := by
      rw [div_mul_cancel₀ _ (by norm_num [portRadius]), mul_inv_cancel₀ hn.ne']
    rw [hc,one_smul]

theorem smallDiskCone_isQuotientMap : IsQuotientMap smallDiskCone :=
  IsQuotientMap.of_surjective_continuous smallDiskCone_surjective smallDiskCone.continuous

theorem portCircle_injective : Injective portCircle := by
  intro θ φ h
  apply FiniteOuterTorusTwist.phaseCoordinate.injective
  apply Circle.ext
  have hc := congrArg Subtype.val h
  change (portRadius:ℂ) * (FiniteOuterTorusTwist.phaseCoordinate θ : ℂ) =
    (portRadius:ℂ) * (FiniteOuterTorusTwist.phaseCoordinate φ : ℂ) at hc
  exact mul_left_cancel₀ (by norm_num [portRadius] : (portRadius:ℂ) ≠ 0) hc

theorem smallDiskCone_fibers (p q : I × loopCircle) (h : smallDiskCone p = smallDiskCone q) :
    p = q ∨ p.1 = 0 ∧ q.1 = 0 := by
  have hn := congrArg (fun z : GlobalPlumbingCore.SmallDisk => ‖(z:Plane)‖) h
  rw [smallDiskCone_norm, smallDiskCone_norm] at hn
  have ht : p.1 = q.1 := by
    apply Subtype.ext
    norm_num [portRadius] at hn
    linarith
  by_cases hp : p.1 = 0
  · exact Or.inr ⟨hp,ht.symm.trans hp⟩
  · left
    apply Prod.ext ht
    apply portCircle_injective
    apply Subtype.ext
    have hv := congrArg Subtype.val h
    change (p.1:ℝ) • (portCircle p.2 : Plane) = (q.1:ℝ) • (portCircle q.2 : Plane) at hv
    rw [←ht] at hv
    have hp0 : (p.1:ℝ) ≠ 0 := fun he => hp (Subtype.ext he)
    exact (smul_right_injective Plane hp0) hv

def portConeFilling (s b : Bool) : C(I × loopCircle,RawBoundary s) :=
  (portLongitudeContraction s b).symm.toContinuousMap

theorem portConeFilling_fibers (s b : Bool) (p q : I × loopCircle)
    (h : smallDiskCone p = smallDiskCone q) : portConeFilling s b p = portConeFilling s b q := by
  rcases smallDiskCone_fibers p q h with he | ⟨hp,hq⟩
  · rw [he]
  · rcases p with ⟨t,θ⟩
    rcases q with ⟨u,φ⟩
    dsimp at hp hq
    subst t
    subst u
    change (portLongitudeContraction s b).symm (0,θ) =
      (portLongitudeContraction s b).symm (0,φ)
    simp only [ContinuousMap.Homotopy.apply_zero, ContinuousMap.const_apply]

/-- A genuine map on the whole closed small disk, including its center. -/
def portFillingDisk (s b : Bool) : C(GlobalPlumbingCore.SmallDisk,RawBoundary s) :=
  ⟨fun z => portConeFilling s b (surjInv smallDiskCone_surjective z), by
    apply smallDiskCone_isQuotientMap.continuous_iff.mpr
    have he : (fun z => portConeFilling s b (surjInv smallDiskCone_surjective z)) ∘
        smallDiskCone = portConeFilling s b := by
      funext p
      apply portConeFilling_fibers
      exact surjInv_eq smallDiskCone_surjective (smallDiskCone p)
    rw [he]
    exact (portConeFilling s b).continuous⟩

theorem portFillingDisk_on_cone (s b : Bool) (p : I × loopCircle) :
    portFillingDisk s b (smallDiskCone p) = portConeFilling s b p := by
  apply portConeFilling_fibers
  exact surjInv_eq smallDiskCone_surjective (smallDiskCone p)

/-- The disk's rim agrees pointwise with the ORIGINAL outside-port map. -/
theorem portFillingDisk_rim (s b : Bool) (θ : loopCircle) :
    portFillingDisk s b
      ⟨(portCircle θ:Plane),sphere_subset_closedBall (portCircle θ).property⟩ =
      portLongitude s b θ := by
  have he : (⟨(portCircle θ:Plane),sphere_subset_closedBall (portCircle θ).property⟩ :
      GlobalPlumbingCore.SmallDisk) = smallDiskCone (1,θ) := by
    apply Subtype.ext
    simp [smallDiskCone]
  rw [he,portFillingDisk_on_cone]
  exact (portLongitudeContraction s b).symm.apply_one θ

end Poincare4D.ActualRawCorrectedTraceBridge
