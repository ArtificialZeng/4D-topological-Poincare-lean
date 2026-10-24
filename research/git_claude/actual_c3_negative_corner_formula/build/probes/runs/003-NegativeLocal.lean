import NegativeLocalTarget

/-! # First target proof: the ORIGINAL negative local coordinates, both sides

`localCoordinates true (L, 0, 0) = angleMap true (negativeBaseMap (L, 0), 0)`. This equals
`((graph L - L)/2, (graph L + L)/2, (graph L + L)/2)` for EVERY `L` (`localCoordinates_true_axis`): with zero third
coordinate the weight term vanishes. The ORIGINAL `graph_middle`, for `π/2 ≤ L ≤ 3π/2`, and `graph_right`, for
`3π/2 ≤ L`, then give the two branches. They are used as they are, not reproved. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3NegativeCornerFormula
open Set Metric Topology
open ActualThirdCoreTrack (radialLongitudinal)

/-- The ORIGINAL negative local coordinates on the longitudinal axis, for every `L`. -/
theorem localCoordinates_true_axis (L : ℝ) :
    BoundaryPeriodicLocal.localCoordinates true (L, 0, 0) =
      ((BoundaryLocalFlowbox.graph L - L)/2, (BoundaryLocalFlowbox.graph L + L)/2,
        (BoundaryLocalFlowbox.graph L + L)/2) := by
  change BoundaryPeriodicLocal.angleMap true
    ((BoundaryLocalFlowbox.graph (L+0/2) - L + 0/2)/2, (BoundaryLocalFlowbox.graph (L+0/2) + L + 3*0/2)/2, 0) = _
  simp only [zero_div, add_zero, mul_zero]
  ext <;> simp [BoundaryPeriodicLocal.angleMap, BoundaryPeriodicLocal.epsilon, BoundaryPeriodicLocal.phaseConstant]

theorem negative_local_formula (r : ℝ) (h0 : 0 < r) (h1 : r < 1/4) :
    BoundaryPeriodicLocal.localCoordinates true (radialLongitudinal true r, 0, 0) =
      if r ≤ 1/8 then (0, 3*Real.pi/2+r-1/8, 3*Real.pi/2+r-1/8) else (1/8-r, 3*Real.pi/2, 3*Real.pi/2) := by
  have hL : radialLongitudinal true r = 3*Real.pi/2 + r - 1/8 := by
    simp only [radialLongitudinal, ↓reduceIte]
  rw [hL, localCoordinates_true_axis]
  have hπ := Real.two_le_pi
  split_ifs with hr
  · rw [BoundaryLocalFlowbox.graph_middle (by linarith) (by linarith)]
    ext <;> simp <;> ring
  · rw [BoundaryLocalFlowbox.graph_right (by linarith)]
    ext <;> simp <;> ring

/-- **The first target holds.** -/
theorem negativeLocalTarget_holds : negativeLocalTarget := by
  refine ⟨negative_local_formula, ?_, ?_⟩
  · rw [negative_local_formula (1/16) (by norm_num) (by norm_num)]
    split_ifs with h
    · rfl
    · norm_num at h
  · rw [negative_local_formula (3/16) (by norm_num) (by norm_num)]
    split_ifs with h
    · norm_num at h
    · rfl

theorem negativeLocal_exact : negativeLocalTarget := negativeLocalExactRaw negativeLocalTarget_holds

end Poincare4D.ActualC3NegativeCornerFormula
#print axioms Poincare4D.ActualC3NegativeCornerFormula.negativeLocalTarget_holds
