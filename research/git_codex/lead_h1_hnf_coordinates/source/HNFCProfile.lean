import HNFStatements
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology
open scoped ContDiff
namespace Poincare4D.H1.Handle.HNFC

/-- Explicit expanding inverse of the finite-radius compression profile. -/
def expand (a t : ℝ) : ℝ := t + (41 / expNegInvGlue a) * expNegInvGlue (t - 1)

theorem coefficient_pos {a : ℝ} (ha : 0 < a) : 0 < 41 / expNegInvGlue a :=
  div_pos (by norm_num) (expNegInvGlue.pos_of_pos ha)

theorem expand_smooth (a : ℝ) : ContDiff ℝ ∞ (expand a) := by
  exact contDiff_id.add (contDiff_const.mul (expNegInvGlue.contDiff.comp
    (contDiff_id.sub contDiff_const)))

theorem expand_eq {a t : ℝ} (ht : t ≤ 1) : expand a t = t := by
  simp [expand, expNegInvGlue.zero_of_nonpos (by linarith : t - 1 ≤ 0)]

theorem le_expand {a : ℝ} (ha : 0 < a) (t : ℝ) : t ≤ expand a t := by
  exact le_add_of_nonneg_right (mul_nonneg (coefficient_pos ha).le (expNegInvGlue.nonneg _))

theorem expand_strictMono {a : ℝ} (ha : 0 < a) : StrictMono (expand a) := by
  intro x y hxy
  have hm := expNegInvGlue.monotone (show x-1 ≤ y-1 by linarith)
  have hc := mul_le_mul_of_nonneg_left hm (coefficient_pos ha).le
  dsimp [expand]
  linarith

theorem expand_surjective {a : ℝ} (ha : 0 < a) : Surjective (expand a) := by
  apply (expand_smooth a).continuous.surjective
  · exact tendsto_atTop_mono (le_expand ha) tendsto_id
  · apply Tendsto.congr' (f₁ := fun t : ℝ => t) _ tendsto_id
    filter_upwards [eventually_le_atBot (1 : ℝ)] with t ht
    exact (expand_eq ht).symm

def profileOrder (a : ℝ) (ha : 0 < a) : ℝ ≃o ℝ :=
  (expand_strictMono ha).orderIsoOfSurjective _ (expand_surjective ha)

def compress (a : ℝ) (ha : 0 < a) : ℝ → ℝ := (profileOrder a ha).symm

@[simp] theorem expand_compress {a : ℝ} (ha : 0 < a) (t : ℝ) :
    expand a (compress a ha t) = t := (profileOrder a ha).apply_symm_apply t

@[simp] theorem compress_expand {a : ℝ} (ha : 0 < a) (t : ℝ) :
    compress a ha (expand a t) = t := (profileOrder a ha).symm_apply_apply t

theorem compress_strictMono {a : ℝ} (ha : 0 < a) : StrictMono (compress a ha) :=
  (profileOrder a ha).symm.strictMono

theorem compress_eq {a t : ℝ} (ha : 0 < a) (ht : t ≤ 1) : compress a ha t = t := by
  have h := compress_expand ha t
  rwa [expand_eq ht] at h

@[simp] theorem compress_zero {a : ℝ} (ha : 0 < a) : compress a ha 0 = 0 :=
  compress_eq ha (by norm_num)

@[simp] theorem compress_one {a : ℝ} (ha : 0 < a) : compress a ha 1 = 1 :=
  compress_eq ha le_rfl

theorem compress_nonneg {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) : 0 ≤ compress a ha t := by
  simpa using (compress_strictMono ha).monotone ht

theorem compress_pos {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : 0 < compress a ha t := by
  simpa using (compress_strictMono ha) ht

theorem compress_threshold {a : ℝ} (ha : 0 < a) (t : ℝ) :
    1 ≤ compress a ha t ↔ 1 ≤ t := by
  simpa using (compress_strictMono ha).le_iff_le (a := 1) (b := t)

theorem expand_at_limit {a : ℝ} (ha : 0 < a) : expand a (1+a) = 42+a := by
  rw [expand, add_sub_cancel_left, div_mul_cancel₀ _ (expNegInvGlue.pos_of_pos ha).ne']
  ring

theorem compress_bound {a t : ℝ} (ha : 0 < a) (ht : t ≤ 40) : compress a ha t < 1+a := by
  apply (expand_strictMono ha).lt_iff_lt.mp
  rw [expand_compress ha, expand_at_limit ha]
  linarith

theorem expand_deriv_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < deriv (expand a) t := by
  have hg : HasDerivAt (fun s : ℝ => expNegInvGlue (s-1))
      (deriv expNegInvGlue (t-1)) t := by
    convert (((expNegInvGlue.contDiff : ContDiff ℝ ∞ expNegInvGlue).differentiable (by simp)).differentiableAt.hasDerivAt
      (x := t-1)).comp t ((hasDerivAt_id t).sub_const 1) using 1 <;> simp [Function.comp_def]
  have hd := (hasDerivAt_id t).add (hg.const_mul (41 / expNegInvGlue a))
  change HasDerivAt (expand a) _ t at hd
  rw [hd.deriv]
  have := mul_nonneg (coefficient_pos ha).le (expNegInvGlue.monotone.deriv_nonneg (x := t-1))
  linarith

theorem compress_smooth {a : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (compress a ha) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  let e := (profileOrder a ha).toHomeomorph.toOpenPartialHomeomorph
  let u := Units.mk0 (deriv (expand a) (compress a ha t)) (expand_deriv_pos ha _).ne'
  let L := ContinuousLinearEquiv.unitsEquivAut ℝ u
  have hd : HasFDerivAt (expand a) (L : ℝ →L[ℝ] ℝ) (compress a ha t) := by
    convert ((expand_smooth a).differentiable (by simp)).differentiableAt.hasDerivAt.hasFDerivAt using 1
    ext x
    simp [L, u, ContinuousLinearEquiv.unitsEquivAut, mul_comm]
  exact e.contDiffAt_symm (by trivial) hd (expand_smooth a).contDiffAt

end Poincare4D.H1.Handle.HNFC
