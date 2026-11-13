import ZeroGeometry

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.BlockSpineConstruction
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius)
open PlacementContract

 def coordinatesZero (s : Fin 0 → Bool) : C(Block s, FiniteKinkPorts.Outside 0) :=
  ⟨(outsideHomeomorphZero s).symm, (outsideHomeomorphZero s).symm.continuous⟩

 @[simp] theorem coordinatesZero_outside (s : Fin 0 → Bool) (p : FiniteKinkPorts.Outside 0) :
    coordinatesZero s (FiniteKinkPlumbing.outsideInclusion s p) = p :=
  (outsideHomeomorphZero s).symm_apply_apply p

 @[simp] theorem outside_coordinatesZero (s : Fin 0 → Bool) (x : Block s) :
    FiniteKinkPlumbing.outsideInclusion s (coordinatesZero s x) = x :=
  (outsideHomeomorphZero s).apply_symm_apply x

 def corePointZero (s : Fin 0 → Bool) (z : ZeroBase) : ActualCore s :=
  ⟨FiniteKinkPlumbing.outsideInclusion s (z, GlobalPlumbingCore.normalZero), by
    let x : FiniteKinkCore.SourceDisk 0 := ⟨(z : Plane), z.2.1⟩
    exact ⟨x, FiniteKinkCore.core_on_outerPiece s ⟨x, z.2⟩⟩⟩

 theorem continuous_corePointZero (s : Fin 0 → Bool) : Continuous (corePointZero s) :=
  ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).continuous.comp
    (continuous_id.prodMk continuous_const)).subtype_mk _

 theorem core_normal_zero (s : Fin 0 → Bool) (c : ActualCore s) :
    ((coordinatesZero s c.val).2 : Plane) = 0 := by
  obtain ⟨x, hx⟩ := c.property
  have ho : x ∈ FiniteKinkCore.outerPiece 0 := by
    apply (zero_base _).mpr
    simpa [FiniteKinkPorts.outerRadius] using mem_closedBall_zero_iff.mp x.2
  have hcore := FiniteKinkCore.core_on_outerPiece s ⟨x, ho⟩
  rw [hcore] at hx
  rw [← hx]
  change ((coordinatesZero s (FiniteKinkPlumbing.outsideInclusion s
    (⟨(x : Plane), ho⟩, GlobalPlumbingCore.normalZero))).2 : Plane) = 0
  rw [coordinatesZero_outside]
  rfl

 theorem corePointZero_coordinates (s : Fin 0 → Bool) (c : ActualCore s) :
    corePointZero s (coordinatesZero s c.val).1 = c := by
  apply Subtype.ext
  change FiniteKinkPlumbing.outsideInclusion s
    ((coordinatesZero s c.val).1, GlobalPlumbingCore.normalZero) = c.val
  have hn : (coordinatesZero s c.val).2 = GlobalPlumbingCore.normalZero :=
    Subtype.ext (core_normal_zero s c)
  rw [← hn]
  exact outside_coordinatesZero s c.val

 theorem positive_normal_norm (s : Fin 0 → Bool) (a : PositiveBoundary s) :
    ‖((coordinatesZero s a.val).2 : Plane)‖ = normalRadius := by
  apply (positive_outside_zero s _).mp
  rw [outside_coordinatesZero]
  exact a.property

 def positivePointZero (s : Fin 0 → Bool) (z : ZeroBase)
    (w : sphere (0 : Plane) normalRadius) : PositiveBoundary s :=
  ⟨FiniteKinkPlumbing.outsideInclusion s (z, ⟨w.val, sphere_subset_closedBall w.2⟩),
    (positive_outside_zero s _).mpr (mem_sphere_zero_iff_norm.mp w.2)⟩

 def collapseZero (s : Fin 0 → Bool) : C(PositiveBoundary s, ActualCore s) :=
  ⟨fun a => corePointZero s (coordinatesZero s a.val).1,
    (continuous_corePointZero s).comp
      (continuous_fst.comp ((coordinatesZero s).continuous.comp continuous_subtype_val))⟩

 def scaleNormal (t : I) (w : NormalDisk) : NormalDisk :=
  ⟨(t : ℝ) • (w : Plane), mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans
      (mem_closedBall_zero_iff.mp w.2))⟩

 theorem continuous_scaleNormal : Continuous (fun p : I × NormalDisk => scaleNormal p.1 p.2) :=
  ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

 def cylinderProductZero (s : Fin 0 → Bool) : C(PositiveBoundary s × I, Block s) :=
  ⟨fun p => FiniteKinkPlumbing.outsideInclusion s
    ((coordinatesZero s p.1.val).1, scaleNormal p.2 (coordinatesZero s p.1.val).2), by
      apply (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).continuous.comp
      apply Continuous.prodMk
      · exact continuous_fst.comp ((coordinatesZero s).continuous.comp
          (continuous_subtype_val.comp continuous_fst))
      · exact continuous_scaleNormal.comp (continuous_snd.prodMk
          (continuous_snd.comp ((coordinatesZero s).continuous.comp
            (continuous_subtype_val.comp continuous_fst))))⟩

 theorem cylinderProductZero_seam (s : Fin 0 → Bool) (a : PositiveBoundary s) :
    cylinderProductZero s (a, 0) = (collapseZero s a).val := by
  apply congrArg (FiniteKinkPlumbing.outsideInclusion s)
  exact Prod.ext rfl (Subtype.ext (zero_smul ℝ _))

 def cylinderMapZero (s : Fin 0 → Bool) : C(MappingCylinder (collapseZero s), Block s) :=
  mappingCylinderDesc (collapseZero s) (cylinderProductZero s)
    ⟨Subtype.val, continuous_subtype_val⟩ (cylinderProductZero_seam s)

 @[simp] theorem cylinderMapZero_original (s : Fin 0 → Bool) (c : ActualCore s) :
    cylinderMapZero s (mappingCylinderOriginal (collapseZero s) c) = c.val := rfl

 @[simp] theorem cylinderMapZero_product (s : Fin 0 → Bool) (a : PositiveBoundary s) (t : I) :
    cylinderMapZero s (mappingCylinderProduct (collapseZero s) (a, t)) =
      cylinderProductZero s (a, t) := rfl

 theorem cylinderProductZero_one (s : Fin 0 → Bool) (a : PositiveBoundary s) :
    cylinderProductZero s (a, 1) = a.val := by
  change FiniteKinkPlumbing.outsideInclusion s
    ((coordinatesZero s a.val).1, scaleNormal 1 (coordinatesZero s a.val).2) = a.val
  have he : scaleNormal 1 (coordinatesZero s a.val).2 = (coordinatesZero s a.val).2 :=
    Subtype.ext (one_smul ℝ _)
  rw [he]
  exact outside_coordinatesZero s a.val

end Poincare4D.BlockSpineConstruction
