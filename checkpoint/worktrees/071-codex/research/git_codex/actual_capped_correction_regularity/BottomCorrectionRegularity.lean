import TopCorrection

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
variable {g : CappedCylinder (U : Set P) → ℝ} {f₀ : P → ℝ}
  {a b : ℝ} {N : Set (CappedCylinder (U : Set P))}

/-- The actual correction on the original core retains the full time-dependent
critical-level shift. -/
theorem bottom_corrected_on_core (B : BottomFamily U g f₀ a b N) (p)
    (ε r δ R₀ R₁ : ℝ) (z : CappedCylinder (U : Set P))
    (hz : z ∈ bottomBoxCore U (B.D p) (B.e p)) (s : ℝ) :
    g z + bottomCorrection U B p ε r δ R₀ R₁ (z,s) =
      bottomEndFamily U (B.D p) ε r δ R₀ R₁ s z + f₀ p.val - ε*(1-2*s) := by
  rw [bottomCorrection_on_core U B p ε r δ R₀ R₁ z hz s]
  ring

/-- One genuine open spatial neighborhood works for every real time. -/
theorem bottom_corrected_eventually_uniform (B : BottomFamily U g f₀ a b N) (p)
    (ε r δ R₀ R₁ : ℝ) (z : CappedCylinder (U : Set P))
    (hz : z ∈ bottomBoxCore U (B.D p) (B.e p)) :
    ∀ᶠ y in 𝓝 z, ∀ s : ℝ,
      g y + bottomCorrection U B p ε r δ R₀ R₁ (y,s) =
        bottomEndFamily U (B.D p) ε r δ R₀ R₁ s y + f₀ p.val - ε*(1-2*s) := by
  filter_upwards [(bottomBoxCore_isOpen U (B.D p) (B.e p)).mem_nhds hz] with y hy
  exact bottom_corrected_on_core U B p ε r δ R₀ R₁ y hy

set_option backward.isDefEq.respectTransparency false in
/-- At each original core point, the native-Icc manifold derivative is exactly
the existing original end-profile derivative. -/
theorem bottom_corrected_mfderiv (B : BottomFamily U g f₀ a b N) (p)
    (ε r δ R₀ R₁ s : ℝ) (z : CappedCylinder (U : Set P))
    (hz : z ∈ bottomBoxCore U (B.D p) (B.e p)) :
    mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
        (fun y => g y + bottomCorrection U B p ε r δ R₀ R₁ (y,s)) z =
      mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
        (bottomEndFamily U (B.D p) ε r δ R₀ R₁ s) z := by
  have heq : (fun y => g y + bottomCorrection U B p ε r δ R₀ R₁ (y,s)) =ᶠ[𝓝 z]
      (fun y => bottomEndFamily U (B.D p) ε r δ R₀ R₁ s y +
        (f₀ p.val - ε*(1-2*s))) := by
    filter_upwards [bottom_corrected_eventually_uniform U B p ε r δ R₀ R₁ z hz] with y hy
    rw [hy s]
    ring
  have hderiv : mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
      (fun y => g y + bottomCorrection U B p ε r δ R₀ R₁ (y,s)) z =
      mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
      (fun y => bottomEndFamily U (B.D p) ε r δ R₀ R₁ s y +
        (f₀ p.val - ε*(1-2*s))) z := heq.mfderiv_eq
  rw [hderiv]
  have hf : MDifferentiableAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
      (bottomEndFamily U (B.D p) ε r δ R₀ R₁ s) z := by
    obtain ⟨q,rfl⟩ := bottomBoxCore_subset_original_box U (B.D p) (B.e p) (B.positive p) hz
    exact (bottom_native_box_smooth U B p ε r δ R₀ R₁ s q).mdifferentiableAt (by simp)
  apply ContinuousLinearMap.ext
  intro v
  have ha := congrArg (fun A => A v)
    (mfderiv_add hf (mdifferentiableAt_const (c := f₀ p.val - ε*(1-2*s))))
  simpa only [TangentSpace, Pi.add_def, mfderiv_const, add_apply, zero_apply,
    add_zero] using ha

/-- Actual native-manifold noncriticality on the original core. It requires no
assumed noncriticality of the corrected function and no changed atlas. -/
theorem bottom_corrected_noncritical (B : BottomFamily U g f₀ a b N) (p)
    (ε r δ R₀ R₁ s : ℝ) (hδ : 0<δ) (hδR : 40*δ<R₁^2-R₀^2)
    (hs : s∈Icc (0:ℝ) 1) (z : CappedCylinder (U : Set P))
    (hz : z ∈ bottomBoxCore U (B.D p) (B.e p)) :
    ¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (fun y => g y + bottomCorrection U B p ε r δ R₀ R₁ (y,s)) z := by
  change mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) _ z ≠ 0
  rw [bottom_corrected_mfderiv U B p ε r δ R₀ R₁ s z hz]
  exact bottom_regular_on_neighborhood U (B.D p) ε r δ R₀ R₁ s hδ hδR hs z
    (bottom_box_subset_neighborhood U (B.D p) (B.e p)
      (bottomBoxCore_subset_original_box U (B.D p) (B.e p) (B.positive p) hz))

/-- The moving critical level, not a time-independent level, corresponds to
the zero level of the actual end profile. -/
theorem bottom_corrected_moving_sublevel (B : BottomFamily U g f₀ a b N) (p)
    (ε r δ R₀ R₁ s : ℝ) (z : CappedCylinder (U : Set P))
    (hz : z ∈ bottomBoxCore U (B.D p) (B.e p)) :
    g z + bottomCorrection U B p ε r δ R₀ R₁ (z,s) ≤ f₀ p.val - ε*(1-2*s) ↔
      bottomEndFamily U (B.D p) ε r δ R₀ R₁ s z ≤ 0 := by
  rw [bottom_corrected_on_core U B p ε r δ R₀ R₁ z hz s]
  constructor <;> intro h <;> linarith

end Poincare4D.ActualCappedCorrectionRegularity
