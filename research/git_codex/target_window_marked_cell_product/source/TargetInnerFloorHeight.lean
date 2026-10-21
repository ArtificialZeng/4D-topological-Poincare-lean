import TargetInnerFloorArc

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.ActualPuncturedTorusQuadrant

def innerLiftPoint (u : unitInterval) : ℂ := ((1/2 : ℝ) : ℂ)+((-(1/2)+(u : ℝ)/2 : ℝ) : ℂ)*I

theorem innerLiftPoint_mem (u : unitInterval) : innerLiftPoint u ∈ quarterLift := by
  have h := u.property
  simp only [quarterLift, Set.mem_ofPred_eq, innerLiftPoint, Complex.add_re,
    Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero,
    Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
  norm_num only
  refine ⟨by norm_num, by norm_num, by linarith [h.1], by linarith [h.2], ?_⟩
  nlinarith [sq_nonneg (-(1/2)+(u : ℝ)/2)]

def innerLiftEdgeHomeomorph : unitInterval ≃ₜ innerLiftEdge where
  toFun u := ⟨⟨innerLiftPoint u, innerLiftPoint_mem u⟩, by simp [innerLiftEdge, innerLiftPoint]⟩
  invFun w := ⟨1+2*(w.val : ℂ).im, by
    have h := w.val.property
    exact ⟨by linarith [h.2.2.1], by linarith [h.2.2.2.1]⟩⟩
  left_inv u := by
    apply Subtype.ext
    simp [innerLiftPoint]
    ring
  right_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    apply Complex.ext
    · simpa [innerLiftPoint] using w.property.symm
    · simp [innerLiftPoint]
      ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    unfold innerLiftPoint
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    fun_prop

def innerFloorHeight (s : Bool) : C(innerLiftEdge, Icc axisAInner axisAOuter) where
  toFun w := ⟨(((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ)).1,
    floor_inner_height_mem s w⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_fst.comp continuous_subtype_val).comp
      ((floorSurfHomeo (xor s true)).symm.continuous.comp
        (quarterMap.continuous.comp continuous_subtype_val))

theorem innerFloorHeight_injective (s : Bool) : Function.Injective (innerFloorHeight s) := by
  intro w v h
  have hh := congrArg Subtype.val h
  have hp : aPush ((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ)=
      aPush ((floorSurfHomeo (xor s true)).symm (quarterMap v.val) : ℝ × ℂ) := by
    rw [floor_inner_push, floor_inner_push]
    exact Prod.ext hh rfl
  have hf := aPushHomeomorph.injective hp
  have hm : quarterMap w.val=quarterMap v.val :=
    (floorSurfHomeo (xor s true)).symm.injective (Subtype.ext hf)
  exact Subtype.ext (quarterMap_injective hm)

theorem innerFloorHeight_surjective (s : Bool) : Function.Surjective (innerFloorHeight s) := by
  intro z
  let f : unitInterval → ℝ := fun u => (innerFloorHeight s (innerLiftEdgeHomeomorph u) : ℝ)
  have hc : Continuous f := continuous_subtype_val.comp
    ((innerFloorHeight s).continuous.comp innerLiftEdgeHomeomorph.continuous)
  have h0 : f 0=axisAInner := by
    have hh := floor_corner_axisStart s (1 : Fin 3) (innerLiftEdgeHomeomorph 0).val (by
      apply Complex.ext <;> norm_num [innerLiftEdgeHomeomorph, innerLiftPoint, quarterCorner])
    simpa [f, innerFloorHeight, axisStart] using congrArg Prod.fst hh
  have h1 : f 1=axisAOuter := by
    have hh := floor_corner_axisStart s (2 : Fin 3) (innerLiftEdgeHomeomorph 1).val (by
      apply Complex.ext <;> norm_num [innerLiftEdgeHomeomorph, innerLiftPoint, quarterCorner])
    simpa [f, innerFloorHeight, axisStart] using congrArg Prod.fst hh
  obtain ⟨u, hu⟩ := intermediate_value_univ (0 : unitInterval) (1 : unitInterval) hc
    (show (z : ℝ) ∈ Icc (f 0) (f 1) from by rw [h0, h1]; exact z.property)
  exact ⟨innerLiftEdgeHomeomorph u, Subtype.ext hu⟩

/-- The original complete inner floor edge is parametrized exactly by its physical height. -/
def innerFloorHeightHomeomorph (s : Bool) : innerLiftEdge ≃ₜ Icc axisAInner axisAOuter := by
  letI : CompactSpace quarterLift := isCompact_iff_compactSpace.mp isCompact_quarterLift
  have hclosed : IsClosed innerLiftEdge := isClosed_eq
    (Complex.continuous_re.comp continuous_subtype_val) continuous_const
  letI : CompactSpace innerLiftEdge := isCompact_iff_compactSpace.mp hclosed.isCompact
  exact (innerFloorHeight s).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (innerFloorHeight s) ⟨innerFloorHeight_injective s, innerFloorHeight_surjective s⟩)

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
