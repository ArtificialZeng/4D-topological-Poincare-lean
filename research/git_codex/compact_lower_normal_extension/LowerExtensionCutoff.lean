import CompactConeSupport
import LowerNormalCollar

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped NNReal
namespace Poincare4D.CompactLowerNormalExtension

/-- The requested literal linear depth cutoff, not the older smoothTransition
cutoff. No smoothness is needed for this topological lower extension. -/
def depthCutoff (D : ℝ) (d : ℝ≥0) : ℝ := max 0 (1-(d:ℝ)/D)

theorem depthCutoff_nonneg (D : ℝ) (d : ℝ≥0) : 0≤depthCutoff D d := le_max_left _ _
theorem depthCutoff_le_one (D : ℝ) (hD : 0<D) (d : ℝ≥0) : depthCutoff D d≤1 := by
  apply max_le (by norm_num)
  have hd : 0≤(d:ℝ)/D := div_nonneg (by positivity) hD.le
  linarith

def depthTime (D : ℝ) (hD : 0<D) (s : unitInterval) (d : ℝ≥0) : unitInterval :=
  ⟨(s:ℝ)*depthCutoff D d,mul_nonneg s.property.1 (depthCutoff_nonneg D d),
    (mul_le_mul_of_nonneg_left (depthCutoff_le_one D hD d) s.property.1).trans
      (by simpa using s.property.2)⟩

theorem continuous_depthTime (D : ℝ) (hD : 0<D) :
    Continuous (fun z : unitInterval × ℝ≥0 => depthTime D hD z.1 z.2) := by
  have hc : Continuous (fun z : unitInterval × ℝ≥0 => depthCutoff D z.2) := by
    exact continuous_const.max (continuous_const.sub
      ((NNReal.continuous_coe.comp continuous_snd).div_const D))
  exact ((continuous_subtype_val.comp continuous_fst).mul hc).subtype_mk _

@[simp] theorem depthTime_front (D : ℝ) (hD : 0<D) (s : unitInterval) :
    depthTime D hD s 0=s := by
  apply Subtype.ext
  simp [depthTime,depthCutoff]

@[simp] theorem depthTime_zero (D : ℝ) (hD : 0<D) (d : ℝ≥0) :
    depthTime D hD 0 d=0 := by
  apply Subtype.ext
  simp [depthTime]

theorem depthTime_deep (D : ℝ) (hD : 0<D) (s : unitInterval) (d : ℝ≥0)
    (hd : D≤(d:ℝ)) : depthTime D hD s d=0 := by
  apply Subtype.ext
  have hdiv : 1≤(d:ℝ)/D := (one_le_div hD).mpr hd
  have hmax : max 0 (1-(d:ℝ)/D)=0 := max_eq_left (by linarith)
  change (s:ℝ)*max 0 (1-(d:ℝ)/D)=0
  rw [hmax,mul_zero]

end Poincare4D.CompactLowerNormalExtension
