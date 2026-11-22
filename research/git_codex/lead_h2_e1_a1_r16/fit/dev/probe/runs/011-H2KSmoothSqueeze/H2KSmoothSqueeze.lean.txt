import H2KSmoothPositive
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff

namespace Poincare4D.H2K

def smoothLower (b x : ℝ) : ℝ :=
  (x+b+softPositive (b/4) (x-b))/2

theorem smoothLower_smooth (b : ℝ) : ContDiff ℝ ∞ (smoothLower b) := by
  unfold smoothLower
  exact ((contDiff_id.add contDiff_const).add
    ((softPositive_smooth _).comp (contDiff_id.sub contDiff_const))).div_const _

theorem smoothLower_affine {b x : ℝ} (hb : 0 < b) (hx : x ≤ 3*b/4) :
    smoothLower b x = (x+b)/2 := by
  rw [smoothLower,softPositive_eq_zero (by positivity : 0 < b/4) (by linarith),add_zero]

theorem smoothLower_eq_self {b x : ℝ} (hb : 0 < b) (hx : 5*b/4 ≤ x) :
    smoothLower b x = x := by
  rw [smoothLower,softPositive_eq_self (by positivity : 0 < b/4) (by linarith)]
  ring

def lowerSlope (b x : ℝ) : ℝ :=
  (1 + Real.smoothTransition ((x-b+b/4)/(2*(b/4))))/2

theorem smoothLower_hasDeriv {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (smoothLower b) (lowerSlope b x) x := by
  have hd := (softPositive_hasDeriv (show 0 < b/4 by positivity) (x-b)).comp x
    ((hasDerivAt_id x).sub_const b)
  change HasDerivAt (fun y : ℝ => (y+b+softPositive (b/4) (y-b))/2) (lowerSlope b x) x
  simpa only [lowerSlope,mul_one,Function.comp_def,id_eq,Pi.add_apply] using
    (((hasDerivAt_id x).add_const b).add hd).div_const 2

theorem lowerSlope_pos (b x : ℝ) : 0 < lowerSlope b x := by
  unfold lowerSlope
  positivity [Real.smoothTransition.nonneg ((x-b+b/4)/(2*(b/4)))]

theorem smoothLower_strict {b : ℝ} (hb : 0 < b) : StrictMono (smoothLower b) :=
  strictMono_of_deriv_pos (fun x => by
    rw [(smoothLower_hasDeriv hb x).deriv]
    exact lowerSlope_pos b x)

theorem smoothLower_surjective {b : ℝ} (hb : 0 < b) : Surjective (smoothLower b) := by
  intro y
  let lo := min (3*b/4) (2*y-b)
  let hi := max (5*b/4) y
  have hlo : lo ≤ 3*b/4 := min_le_left _ _
  have hhi : 5*b/4 ≤ hi := le_max_left _ _
  have hly : lo ≤ 2*y-b := min_le_right _ _
  have hhy : y ≤ hi := le_max_right _ _
  have h : lo ≤ hi := by linarith
  have hy : y ∈ Icc (smoothLower b lo) (smoothLower b hi) := by
    rw [smoothLower_affine hb hlo,smoothLower_eq_self hb hhi]
    exact ⟨by linarith,hhy⟩
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc h (smoothLower_smooth b).continuous.continuousOn hy
  exact ⟨x,hx⟩

/-- A smooth strictly increasing squeeze with literal affine end branches.
The two transition regions have width b/2. -/
def smoothSqueeze (b x : ℝ) : ℝ :=
  1 - smoothLower b (1 - smoothLower b x)

theorem smoothSqueeze_smooth (b : ℝ) : ContDiff ℝ ∞ (smoothSqueeze b) :=
  contDiff_const.sub ((smoothLower_smooth b).comp (contDiff_const.sub (smoothLower_smooth b)))

theorem smoothSqueeze_hasDeriv {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (smoothSqueeze b) (lowerSlope b (1-smoothLower b x) * lowerSlope b x) x := by
  have hi := (smoothLower_hasDeriv hb x).const_sub 1
  have ho := (smoothLower_hasDeriv hb (1-smoothLower b x)).comp x hi
  change HasDerivAt (fun z : ℝ => 1-smoothLower b (1-smoothLower b z)) _ _
  simpa only [Function.comp_def,mul_neg,neg_neg] using ho.const_sub 1

theorem smoothSqueeze_strict {b : ℝ} (hb : 0 < b) : StrictMono (smoothSqueeze b) :=
  strictMono_of_deriv_pos (fun x => by
    rw [(smoothSqueeze_hasDeriv hb x).deriv]
    exact mul_pos (lowerSlope_pos _ _) (lowerSlope_pos _ _))

theorem smoothSqueeze_surjective {b : ℝ} (hb : 0 < b) : Surjective (smoothSqueeze b) := by
  intro y
  obtain ⟨u,hu⟩ := smoothLower_surjective hb (1-y)
  obtain ⟨x,hx⟩ := smoothLower_surjective hb (1-u)
  use x
  rw [smoothSqueeze,hx,show 1-(1-u)=u by ring,hu]
  ring

def squeezeIso {b : ℝ} (hb : 0 < b) : ℝ ≃o ℝ :=
  (smoothSqueeze_strict hb).orderIsoOfSurjective _ (smoothSqueeze_surjective hb)

theorem squeezeInverse_smooth {b : ℝ} (hb : 0 < b) : ContDiff ℝ ∞ ((squeezeIso hb).symm : ℝ → ℝ) := by
  let h := (squeezeIso hb).toHomeomorph
  exact h.contDiff_symm_deriv
    (fun x => (mul_pos (lowerSlope_pos b (1-smoothLower b x)) (lowerSlope_pos b x)).ne')
    (smoothSqueeze_hasDeriv hb) (smoothSqueeze_smooth b)

theorem smoothSqueeze_bottom {b x : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8) (hx : x ≤ 3*b/4) :
    smoothSqueeze b x = (x+b)/2 := by
  rw [smoothSqueeze,smoothLower_affine hb hx,smoothLower_eq_self hb (by linarith)]
  ring

theorem smoothSqueeze_middle {b x : ℝ} (hb : 0 < b) (hl : 5*b/4 ≤ x) (hu : x ≤ 1-5*b/4) :
    smoothSqueeze b x = x := by
  rw [smoothSqueeze,smoothLower_eq_self hb hl,smoothLower_eq_self hb (by linarith)]
  ring

theorem smoothSqueeze_top {b x : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8) (hx : 1-3*b/4 ≤ x) :
    smoothSqueeze b x = (x+1-b)/2 := by
  rw [smoothSqueeze,smoothLower_eq_self hb (show 5*b/4 ≤ x by linarith),
    smoothLower_affine hb (show 1-x ≤ 3*b/4 by linarith)]
  ring

/-- Exact end values will bound the raw carrier away from the short slabs. -/
theorem smoothSqueeze_endpoints {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8) :
    smoothSqueeze b 0 = b/2 ∧ smoothSqueeze b 1 = 1-b/2 := by
  rw [smoothSqueeze_bottom hb hb' (show (0:ℝ) ≤ 3*b/4 by positivity),
    smoothSqueeze_top hb hb' (show 1-3*b/4 ≤ (1:ℝ) by linarith)]
  constructor <;> ring

end Poincare4D.H2K
