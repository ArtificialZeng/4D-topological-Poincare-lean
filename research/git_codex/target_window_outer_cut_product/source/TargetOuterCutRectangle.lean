import TargetOuterCutGraph

/-! Explicit graph-domain parameterization; boundary markings are a separate obligation. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening

def graphHeight (θ : ℝ) (t : ℝ) : ℝ := outerCutClearance θ + t*(8-outerCutClearance θ)
def graphTime (θ y : ℝ) : ℝ := (y-outerCutClearance θ)/(8-outerCutClearance θ)

theorem graphHeight_mem (θ : ℝ) (t : unitInterval) :
    outerCutClearance θ ≤ graphHeight θ t ∧ graphHeight θ t ≤ 8 := by
  have hg := outerCutClearance_lt_eight θ
  dsimp [graphHeight]
  constructor
  · nlinarith [t.property.1]
  · nlinarith [t.property.2]

theorem graphTime_mem {θ y : ℝ} (hy : outerCutClearance θ ≤ y) (hy8 : y ≤ 8) :
    graphTime θ y ∈ unitInterval := by
  have hg : 0 < 8-outerCutClearance θ := sub_pos.mpr (outerCutClearance_lt_eight θ)
  constructor
  · exact div_nonneg (sub_nonneg.mpr hy) hg.le
  · change (y-outerCutClearance θ)/(8-outerCutClearance θ) ≤ 1
    rw [div_le_one hg]
    linarith

theorem graphTime_graphHeight (θ t : ℝ) : graphTime θ (graphHeight θ t) = t := by
  have hd : 8-outerCutClearance θ ≠ 0 := (sub_pos.mpr (outerCutClearance_lt_eight θ)).ne'
  dsimp [graphTime, graphHeight]
  field_simp
  ring

theorem graphHeight_graphTime (θ y : ℝ) : graphHeight θ (graphTime θ y) = y := by
  have hd : 8-outerCutClearance θ ≠ 0 := (sub_pos.mpr (outerCutClearance_lt_eight θ)).ne'
  dsimp [graphTime, graphHeight]
  field_simp
  ring

/-- The graph is a true rectangle. It does not yet give the prescribed four-edge product. -/
def graphRectangleHomeomorph : (windowInterval × unitInterval) ≃ₜ outerGraphDomain where
  toFun p := ⟨(p.1.val, graphHeight p.1 p.2), p.1.property, graphHeight_mem p.1 p.2⟩
  invFun z := (⟨z.val.1, z.property.1⟩,
    ⟨graphTime z.val.1 z.val.2, graphTime_mem z.property.2.1 z.property.2.2⟩)
  left_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact graphTime_graphHeight _ _
  right_inv z := by
    apply Subtype.ext
    exact Prod.ext rfl (graphHeight_graphTime _ _)
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun p : windowInterval × unitInterval =>
      (p.1.val, outerCutClearance p.1.val + p.2.val*(8-outerCutClearance p.1.val)))
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_outerCutClearance.comp (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_snd).mul
          (continuous_const.sub (continuous_outerCutClearance.comp (continuous_subtype_val.comp continuous_fst)))))
  continuous_invFun := by
    apply Continuous.prodMk
    · exact (continuous_fst.comp continuous_subtype_val).subtype_mk _
    · apply Continuous.subtype_mk
      change Continuous (fun z : outerGraphDomain =>
        (z.val.2-outerCutClearance z.val.1)/(8-outerCutClearance z.val.1))
      exact ((continuous_snd.comp continuous_subtype_val).sub
        (continuous_outerCutClearance.comp (continuous_fst.comp continuous_subtype_val))).div
        (continuous_const.sub (continuous_outerCutClearance.comp (continuous_fst.comp continuous_subtype_val)))
        (fun z => (sub_pos.mpr (outerCutClearance_lt_eight z.val.1)).ne')

/-- Coordinate identification with the literal nested target cut subtype. -/
def graphRealOuterCutHomeomorph (s : Bool) : outerGraphDomain ≃ₜ realOuterCut s where
  toFun z := ⟨⟨(z.val.1, (z.val.2 : ℂ)*I),
    ((target_real_outer_iff s z.val.1 z.val.2).mpr z.property).1⟩,
      by simp, ((target_real_outer_iff s z.val.1 z.val.2).mpr z.property).2⟩
  invFun z := ⟨(z.val.val.1, z.val.val.2.im), by
    have he : z.val.val.2 = (z.val.val.2.im : ℂ)*I := by
      apply Complex.ext
      · simp [z.property.1]
      · simp
    apply (target_real_outer_iff s _ _).mp
    rw [← he]
    exact ⟨z.val.property, z.property.2⟩⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · simp
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Complex.ext
      · simp [z.property.1]
      · simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    fun_prop

/-- Explicit literal real-cut parameterization. The four required markings
are not claimed by this rectangular chart. -/
def realOuterCutRectangle (s : Bool) : (windowInterval × unitInterval) ≃ₜ realOuterCut s :=
  graphRectangleHomeomorph.trans (graphRealOuterCutHomeomorph s)

theorem realOuterCutRectangle_val (s : Bool) (p : windowInterval × unitInterval) :
    (realOuterCutRectangle s p).val.val = (p.1.val, (graphHeight p.1 p.2 : ℂ)*I) := rfl

end Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
