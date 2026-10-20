import ActualNativeSlabProductsSupplier
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ProtectedRegularTransport

/-- A scalar cutoff with a genuine open zero neighborhood of the protected cut. -/
def protectedCutoff (d a t : ℝ) : ℝ :=
  Real.smoothTransition ((t - (d+a)/2) / (a-(d+a)/2))

theorem protectedCutoff_bounds (d a t : ℝ) :
    0 ≤ protectedCutoff d a t ∧ protectedCutoff d a t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem protectedCutoff_zero (d a t : ℝ) (hda : d<a) (ht : t≤(d+a)/2) :
    protectedCutoff d a t=0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by linarith)

theorem protectedCutoff_one (d a t : ℝ) (hda : d<a) (ht : a≤t) :
    protectedCutoff d a t=1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (show 0<a-(d+a)/2 by linarith)).mpr
  linarith

theorem protectedCutoff_contDiff (d a : ℝ) : ContDiff ℝ ∞ (protectedCutoff d a) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

end Poincare4D.ProtectedRegularTransport
