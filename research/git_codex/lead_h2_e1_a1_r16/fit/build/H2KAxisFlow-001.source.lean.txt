import H2JNativeFlow
import H2KAxisFields
import CappedNativeCompleteness
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2F
open H2J NativeComparisonTransport DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {V : NativeField U} (F : NativeFlowFamily V)

private theorem scalarDeriv (x : W U) (t : ℝ) {f : W U → ℝ}
    (hf : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f) :
    HasDerivAt (fun s => f (F.flow (s,x)))
      (mvfderiv nativeModel f (F.flow (t,x)) (V (F.flow (t,x)))) t := by
  let L := mfderiv nativeModel 𝓘(ℝ,ℝ) f (F.flow (t,x))
  let v := V (F.flow (t,x))
  let velocity : ℝ := L v
  have hL : L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v) =
      ContinuousLinearMap.toSpanSingleton ℝ velocity := by
    apply ContinuousLinearMap.ext
    intro r
    change L (((1 : ℝ →L[ℝ] ℝ) r) • v) = r • velocity
    rw [map_smul]
    rfl
  have hd := ((hf (F.flow (t,x))).mdifferentiableAt (by simp)).hasMFDerivAt.comp t (F.integral x t)
  have hr := hasMFDerivAt_iff_hasFDerivAt.1 hd
  exact hasDerivAt_iff_hasFDerivAt.mpr (hr.congr_fderiv hL)

/-- The affine condition on the field becomes exact translation for
any whole orbit segment inside the calibrated region. -/
theorem translateAxis {f g : W U → ℝ} (v : ℝ × ℝ) (hf : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) {K : Set (W U)}
    (hV : ∀ x ∈ K, V x ∈ axisRead f g v x) {x : W U} {δ : ℝ} (hδ : 0 < δ)
    (hStay : ∀ t ∈ Icc (-δ) δ, F.flow (t,x) ∈ K) :
    ∀ t ∈ Icc (-δ) δ, (f (F.flow (t,x)),g (F.flow (t,x))) = (f x+t*v.1,g x+t*v.2) := by
  have one_fn (c : ℝ) (a : W U → ℝ) (ha : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ a)
      (hD : ∀ y ∈ K, mvfderiv nativeModel a y (V y) = c) :
      ∀ t ∈ Icc (-δ) δ, a (F.flow (t,x)) = a x+t*c := by
    let u := fun s : ℝ => a (F.flow (s,x))-s*c
    have hd (s : ℝ) : HasDerivAt (fun t => a (F.flow (t,x)))
        (mvfderiv nativeModel a (F.flow (s,x)) (V (F.flow (s,x)))) s := scalarDeriv F x s ha
    have hc : Continuous u := (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt).sub (continuous_id.mul continuous_const)
    have he : ∀ s ∈ Icc (-δ) δ, u s = u (-δ) := constant_of_has_deriv_right_zero hc.continuousOn
      (fun s hs => by
        have hh := (hd s).sub ((hasDerivAt_id s).mul_const c)
        simp only [hD _ (hStay s ⟨hs.1,hs.2.le⟩),one_mul,sub_self] at hh
        exact hh.hasDerivWithinAt)
    intro t ht
    have h := (he t ht).trans (he 0 ⟨by linarith,hδ.le⟩).symm
    change a (F.flow (t,x))-t*c = a (F.flow (0,x))-0*c at h
    rw [F.zero] at h
    linarith
  intro t ht
  exact Prod.ext (one_fn v.1 f hf (fun y hy => (hV y hy).1) t ht)
    (one_fn v.2 g hg (fun y hy => (hV y hy).2) t ht)

end Poincare4D.H2K
