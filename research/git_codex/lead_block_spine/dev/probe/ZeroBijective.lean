import ZeroCoordinates

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.BlockSpineConstruction
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius)
open PlacementContract

 theorem cylinderProductZero_coordinates (s : Fin 0 → Bool) (a : PositiveBoundary s) (t : I) :
    coordinatesZero s (cylinderProductZero s (a, t)) =
      ((coordinatesZero s a.val).1, scaleNormal t (coordinatesZero s a.val).2) :=
  coordinatesZero_outside s _

 theorem product_time_eq (s : Fin 0 → Bool) (a b : PositiveBoundary s) (t u : I)
    (h : cylinderProductZero s (a,t) = cylinderProductZero s (b,u)) : t = u := by
  have he := congrArg (fun x => ‖((coordinatesZero s x).2 : Plane)‖) h
  simp only [cylinderProductZero_coordinates, scaleNormal, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg t.2.1, abs_of_nonneg u.2.1, positive_normal_norm] at he
  exact Subtype.ext (by norm_num [normalRadius] at he ⊢; linarith)

 theorem product_equal_zero (s : Fin 0 → Bool) (a b : PositiveBoundary s) (t u : I)
    (h : cylinderProductZero s (a,t) = cylinderProductZero s (b,u)) :
    mappingCylinderProduct (collapseZero s) (a,t) = mappingCylinderProduct (collapseZero s) (b,u) := by
  have ht := product_time_eq s a b t u h
  subst u
  have he := congrArg (coordinatesZero s) h
  simp only [cylinderProductZero_coordinates] at he
  have hb := congrArg Prod.fst he
  by_cases ht : t = 0
  · subst t
    rw [mappingCylinder_seam, mappingCylinder_seam]
    apply congrArg (mappingCylinderOriginal (collapseZero s))
    exact congrArg (corePointZero s) hb
  · have hn := congrArg (fun p : FiniteKinkPorts.Outside 0 => (p.2 : Plane)) he
    change (t : ℝ) • ((coordinatesZero s a.val).2 : Plane) =
      (t : ℝ) • ((coordinatesZero s b.val).2 : Plane) at hn
    have ht' : (t : ℝ) ≠ 0 := fun hzero => ht (Subtype.ext hzero)
    have hw := (smul_right_injective (M := Plane) ht') hn
    have hc : coordinatesZero s a.val = coordinatesZero s b.val :=
      Prod.ext hb (Subtype.ext hw)
    have hab : a = b := Subtype.ext ((outsideHomeomorphZero s).symm.injective hc)
    rw [hab]

 theorem product_core_zero (s : Fin 0 → Bool) (a : PositiveBoundary s) (t : I) (c : ActualCore s)
    (h : cylinderProductZero s (a,t) = c.val) :
    mappingCylinderProduct (collapseZero s) (a,t) = mappingCylinderOriginal (collapseZero s) c := by
  have he := congrArg (fun x => ‖((coordinatesZero s x).2 : Plane)‖) h
  rw [cylinderProductZero_coordinates, core_normal_zero, norm_zero] at he
  change ‖(t : ℝ) • ((coordinatesZero s a.val).2 : Plane)‖ = 0 at he
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1, positive_normal_norm] at he
  have ht : t = 0 := Subtype.ext ((mul_eq_zero.mp he).resolve_right (by norm_num [normalRadius]))
  subst t
  rw [mappingCylinder_seam]
  apply congrArg (mappingCylinderOriginal (collapseZero s))
  exact Subtype.ext ((cylinderProductZero_seam s a).symm.trans h)

 theorem cylinderMapZero_injective (s : Fin 0 → Bool) : Function.Injective (cylinderMapZero s) := by
  intro x y h
  obtain ⟨x, rfl⟩ := Quot.exists_rep x
  obtain ⟨y, rfl⟩ := Quot.exists_rep y
  cases x with
  | inl p =>
    cases y with
    | inl q => exact product_equal_zero s p.1 q.1 p.2 q.2 h
    | inr c => exact product_core_zero s p.1 p.2 c h
  | inr c =>
    cases y with
    | inl p => exact (product_core_zero s p.1 p.2 c h.symm).symm
    | inr d => exact congrArg (mappingCylinderOriginal (collapseZero s)) (Subtype.ext h)

 theorem cylinderMapZero_surjective (s : Fin 0 → Bool) : Function.Surjective (cylinderMapZero s) := by
  intro x
  obtain ⟨p, rfl⟩ := outside_surjective_zero s x
  by_cases hw : (p.2 : Plane) = 0
  · refine ⟨mappingCylinderOriginal (collapseZero s) (corePointZero s p.1), ?_⟩
    change FiniteKinkPlumbing.outsideInclusion s (p.1, GlobalPlumbingCore.normalZero) = _
    exact congrArg (FiniteKinkPlumbing.outsideInclusion s) (Prod.ext rfl (Subtype.ext hw.symm))
  · have hnorm : 0 < ‖(p.2 : Plane)‖ := norm_pos_iff.mpr hw
    let w : sphere (0 : Plane) normalRadius :=
      ⟨(normalRadius / ‖(p.2 : Plane)‖) • (p.2 : Plane), mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num [normalRadius]) hnorm)]
        exact div_mul_cancel₀ _ hnorm.ne')⟩
    let a := positivePointZero s p.1 w
    let t : I := ⟨‖(p.2 : Plane)‖ / normalRadius,
      div_nonneg (norm_nonneg _) (by norm_num [normalRadius]),
      (div_le_one (by norm_num [normalRadius])).mpr (mem_closedBall_zero_iff.mp p.2.2)⟩
    refine ⟨mappingCylinderProduct (collapseZero s) (a,t), ?_⟩
    change FiniteKinkPlumbing.outsideInclusion s
      ((coordinatesZero s a.val).1, scaleNormal t (coordinatesZero s a.val).2) = _
    dsimp [a, positivePointZero]
    rw [coordinatesZero_outside]
    apply congrArg (FiniteKinkPlumbing.outsideInclusion s)
    refine Prod.ext rfl ?_
    apply Subtype.ext
    change (‖(p.2 : Plane)‖ / normalRadius) •
      ((normalRadius / ‖(p.2 : Plane)‖) • (p.2 : Plane)) = (p.2 : Plane)
    rw [smul_smul]
    have hfactor : ‖(p.2 : Plane)‖ / normalRadius * (normalRadius / ‖(p.2 : Plane)‖) = 1 := by
      field_simp
    rw [hfactor, one_smul]

 instance positiveCompactZero (s : Fin 0 → Bool) : CompactSpace (PositiveBoundary s) :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

 instance actualCoreCompactZero (s : Fin 0 → Bool) : CompactSpace (ActualCore s) :=
  isCompact_iff_compactSpace.mp (isCompact_range (FiniteKinkCore.coreDisk s).continuous)

 instance cylinderCompactZero (s : Fin 0 → Bool) : CompactSpace (MappingCylinder (collapseZero s)) :=
  (isQuotientMap_adjunctionMk (fun a : PositiveBoundary s => (a, (0 : I))) (collapseZero s)).surjective.compactSpace
    (continuous_adjunctionMk _ _)

 def cylinderZero (s : Fin 0 → Bool) : MappingCylinder (collapseZero s) ≃ₜ Block s :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (cylinderMapZero s) ⟨cylinderMapZero_injective s, cylinderMapZero_surjective s⟩)
    (cylinderMapZero s).continuous

end Poincare4D.BlockSpineConstruction
