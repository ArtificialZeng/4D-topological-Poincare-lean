import TargetOuterCutRectangle
import ActualQuarterFloorImage

/-! The original left source edge really maps to the entire original floor edge. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.BingShrinking.Whitehead

def leftLiftEdge : Set quarterLift := {w | (w : ℂ).re = 0}

theorem outerCutClearance_floor : outerCutClearance thF' = 0 := by
  have hh : 128*((2*Real.pi+θB)-thF') = 17 := by unfold thF' θB; ring
  norm_num [outerCutClearance, hh, grooveRadius]

theorem outerCutClearance_ceiling : outerCutClearance (2*Real.pi+1/4) = 1+grooveRadius := by
  have hh : 128*((2*Real.pi+θB)-(2*Real.pi+1/4)) = -47 := by unfold θB; ring
  simp only [outerCutClearance, hh]
  norm_num
  rw [max_eq_left (sq_nonneg _), Real.sqrt_sq (by norm_num [grooveRadius] : 0 ≤ 1+grooveRadius)]

theorem leftLiftEdge_mem_liftQ (w : leftLiftEdge) : ((w.val : quarterLift) : ℂ) ∈ liftQ := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := w.val.property
  refine ⟨h1, ?_, h3, h4, ?_⟩
  · rw [w.property]; norm_num
  · norm_num at h5 ⊢
    exact h5

theorem left_floor_has_page (s : Bool) (w : leftLiftEdge) :
    ∃ q ∈ pageQ, q.re = 0 ∧
      ((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ) = (thF', q) ∧
      quadLift q = ((w.val : quarterLift) : ℂ) := by
  obtain ⟨q, hq, he⟩ := surjOn_quadLift (leftLiftEdge_mem_liftQ w)
  have hqr : q.re = 0 := a2_of_quadLift hq (by rw [he]; exact w.property)
  have hqf : q ∈ floorQ false false := pageQ_eq_floorQ ▸ hq
  have hx : (thF',q) ∈ pagePart := ⟨rfl,hqf.1⟩
  have hf : floorSurfHomeo (xor s true) ⟨(thF',q),Or.inl hx⟩ = quarterMap w.val := by
    apply Subtype.ext
    rw [floorSurfHomeo_apply, surfChart_page hx, floorChart_eq hqf, refl_ff, refl_ff, he]
    rfl
  refine ⟨q,hq,hqr,?_,he⟩
  rw [← hf, (floorSurfHomeo (xor s true)).symm_apply_apply]

theorem left_floor_coordinate (s : Bool) (w : leftLiftEdge) :
    ((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ).1 = thF' ∧
    ((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ).2.re = 0 ∧
    ((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ).2.im ∈ Icc (0:ℝ) 8 := by
  obtain ⟨q,hq,hr,he,_⟩ := left_floor_has_page s w
  rw [he]
  refine ⟨rfl,hr,hq.2.1,?_⟩
  exact (Complex.im_le_norm q).trans hq.2.2.1

/-- The real-valued original floor arc parameter, not an independently chosen curve. -/
def leftFloorHeight (s : Bool) : C(leftLiftEdge, Icc (0:ℝ) 8) where
  toFun w := ⟨((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ).2.im,
    (left_floor_coordinate s w).2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact Complex.continuous_im.comp
      (continuous_snd.comp (continuous_subtype_val.comp
        ((floorSurfHomeo (xor s true)).symm.continuous.comp
          (quarterMap.continuous.comp continuous_subtype_val))))

theorem leftFloorHeight_injective (s : Bool) : Function.Injective (leftFloorHeight s) := by
  intro w v h
  apply Subtype.ext
  apply quarterMap_injective
  apply (floorSurfHomeo (xor s true)).symm.injective
  apply Subtype.ext
  apply Prod.ext
  · exact (left_floor_coordinate s w).1.trans (left_floor_coordinate s v).1.symm
  · apply Complex.ext
    · exact (left_floor_coordinate s w).2.1.trans (left_floor_coordinate s v).2.1.symm
    · exact congrArg Subtype.val h

theorem leftFloorHeight_surjective (s : Bool) : Function.Surjective (leftFloorHeight s) := by
  intro y
  have hq : ((y.val : ℂ)*I) ∈ pageQ := by
    refine ⟨by simp,by simpa using y.property.1,?_,?_⟩
    · simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg y.property.1] using y.property.2
    · apply le_norm_of_sq (by norm_num : (0:ℝ) ≤ 1/32)
      simp
      nlinarith [sq_nonneg y.val]
  have hqr : (quadLift ((y.val : ℂ)*I)).re = 0 := (quadLift_a2 y.property.1 y.property.2).1
  let w : quarterLift := ⟨quadLift ((y.val : ℂ)*I), liftQ_subset_quarterLift (mapsTo_quadLift hq)⟩
  let z : leftLiftEdge := ⟨w,hqr⟩
  obtain ⟨q,hqq,hre,he,hqeq⟩ := left_floor_has_page s z
  have hqe : q = (y.val : ℂ)*I := injOn_quadLift hqq hq hqeq
  refine ⟨z,?_⟩
  apply Subtype.ext
  change ((floorSurfHomeo (xor s true)).symm (quarterMap z.val) : ℝ × ℂ).2.im = y.val
  rw [he,hqe]
  simp

/-- Actual floor left-edge homeomorphism, with its source lift unchanged. -/
def leftFloorHeightHomeomorph (s : Bool) : leftLiftEdge ≃ₜ Icc (0:ℝ) 8 := by
  have : CompactSpace quarterLift := isCompact_iff_compactSpace.mp isCompact_quarterLift
  have hl : IsClosed leftLiftEdge := isClosed_eq
    (Complex.continuous_re.comp continuous_subtype_val) continuous_const
  have : CompactSpace leftLiftEdge := isCompact_iff_compactSpace.mp hl.isCompact
  exact (leftFloorHeight s).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (leftFloorHeight s) ⟨leftFloorHeight_injective s,leftFloorHeight_surjective s⟩)

theorem left_floor_value (s : Bool) (w : leftLiftEdge) :
    ((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ) =
      (thF', ((leftFloorHeight s w).val : ℂ)*I) := by
  apply Prod.ext
  · exact (left_floor_coordinate s w).1
  · apply Complex.ext
    · simpa using (left_floor_coordinate s w).2.1
    · simp [leftFloorHeight]

end Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
