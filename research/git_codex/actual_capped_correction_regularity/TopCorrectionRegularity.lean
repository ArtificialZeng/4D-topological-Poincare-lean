import BottomCorrectionRegularity

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCappedCorrectionRegularity
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseSlabCrossing ProperCobordism ProperJointHandles
open CappedEndRounding EndLocalRounding ActualEndRoundingPatch ActualCappedLocalCorrection

variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P] (U : Opens P)
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {g : CappedCylinder (U : Set P) → ℝ} {f₁ : U → ℝ}
  {a b : ℝ} {N : Set (CappedCylinder (U : Set P))}

/-- The actual correction on the original core retains the full time-dependent
critical-level shift. -/
theorem top_corrected_on_core (T : TopFamily U g f₁ a b N) (p)
    (ε r δ R₀ R₁ : ℝ) (z : CappedCylinder (U : Set P))
    (hz : z ∈ topBoxCore U (T.D p) (T.e p)) (s : ℝ) :
    g z + topCorrection U T p ε r δ R₀ R₁ (z,s) =
      topEndFamily U (T.D p) ε r δ R₀ R₁ s z + f₁ p.val - ε*(1-2*s) := by
  rw [topCorrection_on_core U T p ε r δ R₀ R₁ z hz s]
  ring

/-- One genuine open spatial neighborhood works for every real time. -/
theorem top_corrected_eventually_uniform (T : TopFamily U g f₁ a b N) (p)
    (ε r δ R₀ R₁ : ℝ) (z : CappedCylinder (U : Set P))
    (hz : z ∈ topBoxCore U (T.D p) (T.e p)) :
    ∀ᶠ y in 𝓝 z, ∀ s : ℝ,
      g y + topCorrection U T p ε r δ R₀ R₁ (y,s) =
        topEndFamily U (T.D p) ε r δ R₀ R₁ s y + f₁ p.val - ε*(1-2*s) := by
  filter_upwards [(topBoxCore_isOpen U (T.D p) (T.e p)).mem_nhds hz] with y hy
  exact top_corrected_on_core U T p ε r δ R₀ R₁ y hy

set_option backward.isDefEq.respectTransparency false in
/-- At each original core point, the native-Icc manifold derivative is exactly
the existing original end-profile derivative. -/
theorem top_corrected_mfderiv (T : TopFamily U g f₁ a b N) (p)
    (ε r δ R₀ R₁ s : ℝ) (z : CappedCylinder (U : Set P))
    (hz : z ∈ topBoxCore U (T.D p) (T.e p)) :
    mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
        (fun y => g y + topCorrection U T p ε r δ R₀ R₁ (y,s)) z =
      mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
        (topEndFamily U (T.D p) ε r δ R₀ R₁ s) z := by
  have heq : (fun y => g y + topCorrection U T p ε r δ R₀ R₁ (y,s)) =ᶠ[𝓝 z]
      (fun y => topEndFamily U (T.D p) ε r δ R₀ R₁ s y +
        (f₁ p.val - ε*(1-2*s))) := by
    filter_upwards [top_corrected_eventually_uniform U T p ε r δ R₀ R₁ z hz] with y hy
    rw [hy s]
    ring
  have hderiv : mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
      (fun y => g y + topCorrection U T p ε r δ R₀ R₁ (y,s)) z =
      mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
      (fun y => topEndFamily U (T.D p) ε r δ R₀ R₁ s y +
        (f₁ p.val - ε*(1-2*s))) z := heq.mfderiv_eq
  rw [hderiv]
  have hf : MDifferentiableAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
      (topEndFamily U (T.D p) ε r δ R₀ R₁ s) z := by
    obtain ⟨q,rfl⟩ := topBoxCore_subset_original_box U (T.D p) (T.e p) (T.positive p) hz
    exact (top_native_box_smooth U T p ε r δ R₀ R₁ s q).mdifferentiableAt (by simp)
  apply ContinuousLinearMap.ext
  intro v
  have ha := congrArg (fun A => A v)
    (mfderiv_add hf (mdifferentiableAt_const (c := f₁ p.val - ε*(1-2*s))))
  simpa only [TangentSpace, Pi.add_def, mfderiv_const, add_apply, zero_apply,
    add_zero] using ha

/-- Actual native-manifold noncriticality on the original core. It requires no
assumed noncriticality of the corrected function and no changed atlas. -/
theorem top_corrected_noncritical (T : TopFamily U g f₁ a b N) (p)
    (ε r δ R₀ R₁ s : ℝ) (hδ : 0<δ) (hδR : 40*δ<R₁^2-R₀^2)
    (hs : s∈Icc (0:ℝ) 1) (z : CappedCylinder (U : Set P))
    (hz : z ∈ topBoxCore U (T.D p) (T.e p)) :
    ¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (fun y => g y + topCorrection U T p ε r δ R₀ R₁ (y,s)) z := by
  change mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) _ z ≠ 0
  rw [top_corrected_mfderiv U T p ε r δ R₀ R₁ s z hz]
  exact top_regular_on_neighborhood U (T.D p) ε r δ R₀ R₁ s hδ hδR hs z
    (top_box_subset_neighborhood U (T.D p) (T.e p)
      (topBoxCore_subset_original_box U (T.D p) (T.e p) (T.positive p) hz))

/-- The moving critical level, not a time-independent level, corresponds to
the zero level of the actual end profile. -/
theorem top_corrected_moving_sublevel (T : TopFamily U g f₁ a b N) (p)
    (ε r δ R₀ R₁ s : ℝ) (z : CappedCylinder (U : Set P))
    (hz : z ∈ topBoxCore U (T.D p) (T.e p)) :
    g z + topCorrection U T p ε r δ R₀ R₁ (z,s) ≤ f₁ p.val - ε*(1-2*s) ↔
      topEndFamily U (T.D p) ε r δ R₀ R₁ s z ≤ 0 := by
  rw [top_corrected_on_core U T p ε r δ R₀ R₁ z hz s]
  constructor <;> intro h <;> linarith

end Poincare4D.ActualCappedCorrectionRegularity
