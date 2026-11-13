import PositiveGeometry

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.BlockSpineConstruction
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius)
open PlacementContract
variable {n : ℕ}

 theorem endpoint_mem_actual (s : Fin n → Bool) (x : Block s) :
    FiniteKinkRetraction.homotopyFun s (1,x) ∈ ActualCore s := by
  change FiniteKinkRetraction.homotopyFun s (1,x) ∈ range (FiniteKinkCore.coreDisk s)
  rw [FiniteKinkRetraction.range_coreDisk]
  exact FiniteKinkRetraction.homotopyFun_one_mem_core s x

 def collapseCandidate (s : Fin n → Bool) : C(PositiveBoundary s, ActualCore s) :=
  ⟨fun a => ⟨FiniteKinkRetraction.homotopyFun s (1,a.val), endpoint_mem_actual s a.val⟩,
    ((FiniteKinkRetraction.continuous_homotopyFun s).comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩

 def cylinderProductCandidate (s : Fin n → Bool) : C(PositiveBoundary s × I, Block s) :=
  ⟨fun p => FiniteKinkRetraction.homotopyFun s (unitInterval.symm p.2,p.1.val),
    (FiniteKinkRetraction.continuous_homotopyFun s).comp
      ((unitInterval.continuous_symm.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst))⟩

 theorem cylinderProductCandidate_seam (s : Fin n → Bool) (a : PositiveBoundary s) :
    cylinderProductCandidate s (a,0) = (collapseCandidate s a).val := by
  change FiniteKinkRetraction.homotopyFun s (unitInterval.symm 0,a.val) = _
  rw [unitInterval.symm_zero]
  rfl

 def cylinderMapCandidate (s : Fin n → Bool) : C(MappingCylinder (collapseCandidate s), Block s) :=
  mappingCylinderDesc (collapseCandidate s) (cylinderProductCandidate s)
    ⟨Subtype.val, continuous_subtype_val⟩ (cylinderProductCandidate_seam s)

 theorem candidate_core_eq (s : Fin n → Bool) (c : ActualCore s) :
    cylinderMapCandidate s (mappingCylinderOriginal (collapseCandidate s) c) = c.val := rfl

 theorem candidate_boundary_eq (s : Fin n → Bool) (a : PositiveBoundary s) :
    cylinderMapCandidate s (MappingCylinderHomotopy.freeEnd (collapseCandidate s) a) = a.val := by
  change FiniteKinkRetraction.homotopyFun s (unitInterval.symm 1,a.val) = a.val
  rw [unitInterval.symm_one, FiniteKinkRetraction.homotopyFun_zero]

 theorem candidate_projection_edge (s : Fin n → Bool) :
    MapsTo (collapseCandidate s) {a | a.val ∈ negativeFace s}
      {c | c.val ∈ range (fun z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius n) =>
        FiniteCorrectedOuterMark.correctedMark s (z,GlobalPlumbingCore.normalZero))} := by
  intro a ha
  change a.val ∈ range (FiniteCorrectedOuterMark.correctedMark s) at ha
  rw [FiniteCorrectedOuterMark.range_correctedMark] at ha
  obtain ⟨p,hp⟩ := ha
  refine ⟨p.1, ?_⟩
  dsimp only
  rw [FiniteCorrectedOuterMark.correctedMark_center]
  change FiniteKinkPlumbing.outerMark s (p.1,GlobalPlumbingCore.normalZero) =
    FiniteKinkRetraction.homotopyFun s (1,a.val)
  rw [← hp, FiniteKinkRetraction.homotopyFun_outerMark]
  apply congrArg (FiniteKinkPlumbing.outerMark s)
  exact Prod.ext rfl (Subtype.ext (by simp [GlobalPlumbingRetraction.normalContraction,GlobalPlumbingCore.normalZero]))

 theorem candidate_product_negative (s : Fin n → Bool) (a : PositiveBoundary s) (t : I)
    (ha : a.val ∈ negativeFace s) : cylinderProductCandidate s (a,t) ∈ negativeFace s := by
  change a.val ∈ range (FiniteCorrectedOuterMark.correctedMark s) at ha
  rw [FiniteCorrectedOuterMark.range_correctedMark] at ha
  obtain ⟨p,hp⟩ := ha
  change _ ∈ range (FiniteCorrectedOuterMark.correctedMark s)
  rw [FiniteCorrectedOuterMark.range_correctedMark]
  refine ⟨(p.1,GlobalPlumbingRetraction.normalContraction (unitInterval.symm t) p.2), ?_⟩
  change _ = FiniteKinkRetraction.homotopyFun s (unitInterval.symm t,a.val)
  rw [← hp, FiniteKinkRetraction.homotopyFun_outerMark]

end Poincare4D.BlockSpineConstruction
