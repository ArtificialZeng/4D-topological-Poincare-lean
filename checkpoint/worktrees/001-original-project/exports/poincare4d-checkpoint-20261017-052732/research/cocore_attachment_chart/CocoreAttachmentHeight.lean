import Poincare4D.GeneratorCocore
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue

/-! The literal height coordinate of the actual cut-tube attachment is a
global real-line homeomorphism.  Its inverse recovers the full real normal
parameter; no disk standard-position or local-flatness premise is used. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CocoreAttachmentChart
open Set Metric Topology Filter
open GlobalSelfPlumbing ActualParentKirbyBridge

def height (u : ℝ) : ℝ := (7/16:ℝ) * Real.cos (u/2) - u/4

theorem hasDerivAt_height (u : ℝ) :
    HasDerivAt height (-(7/32:ℝ)*Real.sin (u/2)-1/4) u := by
  have h := (((hasDerivAt_id u).div_const 2).cos.const_mul (7/16:ℝ)).sub
    ((hasDerivAt_id u).div_const 4)
  convert h using 1
  · ext x
    simp [height]
  · simp only [id_eq]
    ring

theorem deriv_height (u : ℝ) :
    deriv height u = -(7/32:ℝ)*Real.sin (u/2)-1/4 :=
  (hasDerivAt_height u).deriv

/-- The actual derivative is uniformly bounded away from zero. -/
theorem deriv_height_le (u : ℝ) : deriv height u ≤ -(1/32:ℝ) := by
  rw [deriv_height]
  linarith [Real.neg_one_le_sin (u/2)]

theorem deriv_height_neg (u : ℝ) : deriv height u < 0 :=
  (deriv_height_le u).trans_lt (by norm_num)

theorem strictAnti_height : StrictAnti height :=
  strictAnti_of_deriv_neg deriv_height_neg

@[fun_prop] theorem continuous_height : Continuous height := by
  unfold height
  fun_prop

/-- The difference from the negative affine coordinate is globally bounded. -/
theorem height_bounds (u : ℝ) :
    -(7/16:ℝ)-u/4 ≤ height u ∧ height u ≤ (7/16:ℝ)-u/4 := by
  dsimp [height]
  constructor <;> nlinarith [Real.neg_one_le_cos (u/2),Real.cos_le_one (u/2)]

theorem tendsto_height_atTop : Tendsto height atTop atBot := by
  rw [tendsto_atTop_atBot]
  intro b
  refine ⟨-4*b+4,?_⟩
  intro u hu
  have hb := (height_bounds u).2
  linarith

theorem tendsto_height_atBot : Tendsto height atBot atTop := by
  rw [tendsto_atBot_atTop]
  intro b
  refine ⟨-4*b-4,?_⟩
  intro u hu
  have hb := (height_bounds u).1
  linarith

/-- An explicit interval brackets every target value, so surjectivity is
proved by the intermediate value theorem rather than assumed. -/
theorem surjective_height : Function.Surjective height := by
  intro y
  apply mem_range_of_exists_le_of_exists_ge continuous_height
  · refine ⟨-4*y+4,?_⟩
    have h := (height_bounds (-4*y+4)).2
    linarith
  · refine ⟨-4*y-4,?_⟩
    have h := (height_bounds (-4*y-4)).1
    linarith

/-- The topology of the real line is unchanged by order duality; the
strictly decreasing actual coordinate therefore gives a homeomorphism. -/
def heightHomeomorph : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (β := ℝᵒᵈ) height
    strictAnti_height surjective_height).toHomeomorph

@[simp] theorem heightHomeomorph_apply (u : ℝ) : heightHomeomorph u = height u := rfl

@[simp] theorem heightHomeomorph_symm_height (u : ℝ) :
    heightHomeomorph.symm (height u) = u :=
  heightHomeomorph.symm_apply_apply u

@[simp] theorem height_heightHomeomorph_symm (y : ℝ) :
    height (heightHomeomorph.symm y) = y :=
  heightHomeomorph.apply_symm_apply y

/-- This is the original full actual cut-disk height, with no replacement
of its parameterization. -/
theorem tubeCutDisk_height (negative : Bool)
    (w : closedBall (0 : Plane) (ExplicitPeriodicTube.radius negative)) :
    ((tubeCutDisk negative w).1 : ℝ) = height (w : Plane).re :=
  ActualParentKirbyBridge.tubeCutDisk_height negative w

/-- The global inverse reads the original real transverse coordinate. -/
theorem heightHomeomorph_symm_tubeCutDisk (negative : Bool)
    (w : closedBall (0 : Plane) (ExplicitPeriodicTube.radius negative)) :
    heightHomeomorph.symm ((tubeCutDisk negative w).1 : ℝ) = (w : Plane).re := by
  rw [tubeCutDisk_height,heightHomeomorph_symm_height]

end Poincare4D.CocoreAttachmentChart
