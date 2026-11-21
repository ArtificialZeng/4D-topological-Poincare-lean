import A9XNegativeProperTrack4
import A9XStrictCoreRank4

noncomputable section
set_option autoImplicit false
open Set Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

abbrev rightTerminalRaw (p : ℝ × ℝ) : FourSpace := rightBendRaw 1 p.1 p.2

def bendSourcePoint {Q : LevelTree} {a : PortIndex Q 1}
    (z : BendMarkSphere a) (u : unitInterval) : Plane :=
  u.val⁻¹ • z.val

theorem bendSourcePoint_mem_exterior {Q : LevelTree} {a : PortIndex Q 1}
    (z : BendMarkSphere a) (u : unitInterval) (hu : 0 < u.val) :
    bendSourcePoint z u ∈ coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a)) := by
  change _ ≤ ‖u.val⁻¹ • z.val‖
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hu.le),
    mem_sphere_zero_iff_norm.mp z.property,← div_eq_inv_mul]
  exact (le_div_iff₀ hu).mpr (mul_le_of_le_one_right (FiniteKinkPorts.outerRadius_pos _).le u.property.2)

theorem bendSourcePoint_coordinates {Q : LevelTree} {a : PortIndex Q 1}
    (z : BendMarkSphere a) (u : unitInterval) (hu : 0 < u.val) :
    coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos _)
      ⟨bendSourcePoint z u,bendSourcePoint_mem_exterior z u hu⟩ = (z,u) := by
  have hz : ‖bendSourcePoint z u‖ = FiniteKinkPorts.outerRadius (childCount Q 1 a) / u.val := by
    unfold bendSourcePoint
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hu.le),
      mem_sphere_zero_iff_norm.mp z.property,div_eq_inv_mul]
  have h := FiniteKinkPorts.outerRadius_pos (childCount Q 1 a)
  have ht : FiniteKinkPorts.outerRadius (childCount Q 1 a) / ‖bendSourcePoint z u‖ = u.val := by
    rw [hz,div_div_eq_mul_div,mul_div_cancel_left₀ _ h.ne']
  apply Prod.ext <;> apply Subtype.ext
  · change (_ / ‖bendSourcePoint z u‖) • (u.val⁻¹ • z.val) = z.val
    rw [ht,smul_smul,mul_inv_cancel₀ hu.ne',one_smul]
  · exact ht

/-- The left raw profile reads the terminal proper core on the actual
angular marks, in the prescribed strict right-port block chart. -/
theorem negativeRoundedCore_left_read {Q : LevelTree} (a : PortIndex Q 1)
    (hb : Q.sign 1 a.1 a.2 = true) (u : unitInterval) (hu₀ : 0 < u.val)
    (s : LeftBendParameter) (hs : unscaleGenerator (leftTerminalRaw (u.val,s.val)) ∈ strictStrip) :
    (negativeRoundedCore a hb (bendSourcePoint (leftBendMark a s) u)).val =
      strictRawCoreRead a leftTerminalRaw (u.val,s.val) := by
  let z : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a)) :=
    ⟨bendSourcePoint (leftBendMark a s) u,
    bendSourcePoint_mem_exterior (leftBendMark a s) u hu₀⟩
  change (negativeCoreTrack a hb (1,z.val)).val = _
  rw [negativeCoreTrack_cylinder a hb 1 z,bendSourcePoint_coordinates _ _ hu₀,
    negativeBendCylinderTrack_left,strictRawCoreRead,dite_eq_left hs]
  exact rawCoreStage_strict a _ hs

/-- The right raw profile gives the same stage-chart read for the second
bend of that same terminal core. -/
theorem negativeRoundedCore_right_read {Q : LevelTree} (a : PortIndex Q 1)
    (hb : Q.sign 1 a.1 a.2 = true) (u : unitInterval) (hu₀ : 0 < u.val)
    (s : LeftBendParameter) (hs : unscaleGenerator (rightTerminalRaw (u.val,s.val)) ∈ strictStrip) :
    (negativeRoundedCore a hb (bendSourcePoint (rightBendMark a s) u)).val =
      strictRawCoreRead a rightTerminalRaw (u.val,s.val) := by
  let z : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a)) :=
    ⟨bendSourcePoint (rightBendMark a s) u,
    bendSourcePoint_mem_exterior (rightBendMark a s) u hu₀⟩
  change (negativeCoreTrack a hb (1,z.val)).val = _
  rw [negativeCoreTrack_cylinder a hb 1 z,bendSourcePoint_coordinates _ _ hu₀,
    negativeBendCylinderTrack_right,strictRawCoreRead,dite_eq_left hs]
  exact rawCoreStage_strict a _ hs

theorem rightBend_stage_regular {Q : LevelTree} (S : SmoothStage Q 2) (a : PortIndex Q 1)
    (u : unitInterval) (hu₀ : 0 < u.val) (hu₁ : u.val < 1) (s : ℝ)
    (hs : |s| ≤ bendWidth u.val) :
    letI := S.charts
    ContMDiffAt 𝓘(ℝ,ℝ × ℝ) (𝓡∂ 4) ∞ (strictRawCoreRead a rightTerminalRaw) (u.val,s) ∧
      Function.Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) (𝓡∂ 4) (strictRawCoreRead a rightTerminalRaw) (u.val,s)) :=
  strictRawCoreRead_regular S a rightTerminalRaw _ (rightBendRaw_strict 1 u hu₀ hu₁ hs)
    (rightBend_terminal_regular u hu₀ hu₁ s).1 (rightBend_terminal_regular u hu₀ hu₁ s).2

theorem negativeRoundedCore_pivot {Q : LevelTree} (a : PortIndex Q 1)
    (hb : Q.sign 1 a.1 a.2 = true) (u : unitInterval) (hu : 0 < u.val)
    (s : LeftBendParameter) (hs : s.val = 0) :
    (negativeRoundedCore a hb (bendSourcePoint (leftBendMark a s) u)).val =
      extendedCoreCylinderStage Q a (leftBendMark a s,u) := by
  let z : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a)) :=
    ⟨bendSourcePoint (leftBendMark a s) u,
    bendSourcePoint_mem_exterior (leftBendMark a s) u hu⟩
  change (negativeCoreTrack a hb (1,z.val)).val = _
  rw [negativeCoreTrack_cylinder a hb 1 z,bendSourcePoint_coordinates _ _ hu,
    negativeBendCylinderTrack_left,← leftBendLocalMotion_literal a hb]
  apply congrArg (rawCoreStage a)
  apply Subtype.ext
  have hp : bendPositive (bendWidth u.val) 0 = 0 := by
    unfold bendPositive
    split <;> simp
  have he : leftBendRaw 1 u.val s.val = leftBendRaw 0 u.val s.val := by
    rw [hs]
    simp [leftBendRaw,leftBendRadius,leftBendAngle,movingBendPositive,hp]
  exact he

end Poincare4D.A9X
