import I5XClearContours
import Mathlib.Analysis.Calculus.LagrangeMultipliers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology Filter TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

/-- Regular local defining functions for the same level germ have proportional
nonzero derivatives. The implication of level germs suffices. -/
theorem derivative_proportional_of_regular_level_germ {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hdf : fderiv ℝ f x ≠ 0) (hdg : fderiv ℝ g x ≠ 0)
    (hEq : ∀ᶠ z in 𝓝 x, f z = f x → g z = g x) :
    ∃ a : ℝ, a ≠ 0 ∧ fderiv ℝ g x = a • fderiv ℝ f x := by
  have hmin : IsLocalMinOn g {z | f z = f x} x := by
    change ∀ᶠ z in 𝓝[{z | f z = f x}] x, g x ≤ g z
    filter_upwards [hEq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzf
    exact le_of_eq (hz hzf).symm
  obtain ⟨a, b, hab, he⟩ := (show IsLocalExtrOn g {z | f z = f x} x from Or.inl hmin)
    |>.exists_multipliers_of_hasStrictFDerivAt_1d
      (hf.hasStrictFDerivAt (by simp)) (hg.hasStrictFDerivAt (by simp))
  have ha : a ≠ 0 := by
    intro hz
    have hb0 : b • fderiv ℝ g x = 0 := by simpa [hz] using he
    have hb : b = 0 := (smul_eq_zero.mp hb0).resolve_right hdg
    exact hab (by simp [hz, hb])
  have hb : b ≠ 0 := by
    intro hz
    have ha0 : a • fderiv ℝ f x = 0 := by simpa [hz] using he
    exact ha ((smul_eq_zero.mp ha0).resolve_right hdf)
  refine ⟨(-a)/b, div_ne_zero (neg_ne_zero.mpr ha) hb, ?_⟩
  ext v
  have hv := congrArg (fun L : E →L[ℝ] ℝ => L v) he
  change a * fderiv ℝ f x v + b * fderiv ℝ g x v = 0 at hv
  change fderiv ℝ g x v = ((-a)/b) * fderiv ℝ f x v
  calc
    fderiv ℝ g x v = ((-a) * fderiv ℝ f x v) / b :=
      (eq_div_iff hb).mpr (by linarith only [hv, mul_comm (fderiv ℝ g x v) b])
    _ = _ := by ring

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem smooth_in_chart_with_derivative {f : W U → ℝ}
    (hf : ContMDiff nativeModel 𝓘(ℝ) ∞ f) {w : W U}
    (hw : nativeModel.IsInteriorPoint w) :
    ContDiffAt ℝ ∞ (f ∘ (extChartAt nativeModel w).symm) (extChartAt nativeModel w w) ∧
    mfderiv nativeModel 𝓘(ℝ) f w =
      fderiv ℝ (f ∘ (extChartAt nativeModel w).symm) (extChartAt nativeModel w w) := by
  have ho := range_mem_nhds_isInteriorPoint hw
  have h := ((contMDiffAt_iff.mp (hf.contMDiffAt (x := w))).2.contDiffAt ho)
  have h' : ContDiffAt ℝ ∞ (f ∘ (extChartAt nativeModel w).symm) (extChartAt nativeModel w w) := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp] using h
  refine ⟨h', ?_⟩
  unfold mfderiv
  rw [ite_eq_left (hf.mdifferentiableAt (by simp)), fderivWithin_of_mem_nhds ho]
  have hChart : writtenInExtChartAt nativeModel 𝓘(ℝ) w f =
      f ∘ (extChartAt nativeModel w).symm := by
    unfold writtenInExtChartAt
    rw [extChartAt_model_space_eq_id]
    rfl
  rw [hChart]
  apply ContinuousLinearMap.ext
  intro v
  rfl

/-- The signed regular defining function can change away from the support,
but nonvanishing of the pullback derivative on an untouched marked disk
persists there. -/
theorem TradeMove.regular_persists_off_support {B X : Set (W U)} {N : NeatFrontier U X}
    {mode : Mode} (M : TradeMove B X N mode) (Res : M.Result) {f : Disk 2 → W U}
    (hf : ContMDiff 𝓘(ℝ, Disk 2) nativeModel ∞ f) (z : Disk 2)
    (hF : f z ∈ frontier X) (hU : f z ∈ interiorStratum U)
    (hO : f z ∉ closure M.support)
    (hreg : fderiv ℝ (N.ρ ∘ f) z ≠ 0) :
    fderiv ℝ (Res.neat.ρ ∘ f) z ≠ 0 := by
  let w := f z
  have hw : nativeModel.IsInteriorPoint w := by
    apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint w).mpr
    change w ∉ nativeModel.boundary (CappedCylinder (U : Set P))
    rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
    exact hU
  let φ := extChartAt nativeModel w
  have hwφ : φ.symm (φ w) = w := φ.left_inv (mem_extChartAt_source w)
  obtain ⟨hN, hdN⟩ := smooth_in_chart_with_derivative N.smooth hw
  obtain ⟨hM, hdM⟩ := smooth_in_chart_with_derivative Res.neat.smooth hw
  have hF' := (M.frontier_eq_off_closure Res hO).mp hF
  have hNe := N.frontier_subset hF
  have hMe := Res.neat.frontier_subset hF'
  have hn : fderiv ℝ (N.ρ ∘ φ.symm) (φ w) ≠ 0 := by
    rw [← hdN]
    exact N.regular w hNe
  have hm : fderiv ℝ (Res.neat.ρ ∘ φ.symm) (φ w) ≠ 0 := by
    rw [← hdM]
    exact Res.neat.regular w hMe
  have hbase : φ.symm (φ w) ∈ (closure M.support)ᶜ := by
    rw [hwφ]
    exact hO
  have hlocal : ∀ᶠ t in 𝓝 (φ w), φ.symm t ∉ closure M.support :=
    (continuousAt_extChartAt_symm w).preimage_mem_nhds
      (isClosed_closure.isOpen_compl.mem_nhds hbase)
  have hgerm : ∀ᶠ t in 𝓝 (φ w), (N.ρ ∘ φ.symm) t = (N.ρ ∘ φ.symm) (φ w) →
      (Res.neat.ρ ∘ φ.symm) t = (Res.neat.ρ ∘ φ.symm) (φ w) := by
    filter_upwards [hlocal] with t ht
    simp only [Function.comp_apply, hwφ]
    intro hρ
    have hft : φ.symm t ∈ frontier X := by
      rw [neat_frontier_eq N]
      exact hρ.trans hNe
    exact (Res.neat.frontier_subset ((M.frontier_eq_off_closure Res ht).mp hft)).trans hMe.symm
  obtain ⟨a, ha, he⟩ := derivative_proportional_of_regular_level_germ hN hM hn hm hgerm
  have hprop : mfderiv nativeModel 𝓘(ℝ) Res.neat.ρ w =
      a • mfderiv nativeModel 𝓘(ℝ) N.ρ w := by
    rw [hdN, hdM]
    exact he
  have model_derivative (g : Disk 2 → ℝ) :
      mfderiv 𝓘(ℝ, Disk 2) 𝓘(ℝ) g z = fderiv ℝ g z := by
    apply (mfderiv_eq_fderiv (f := g) (x := z)).trans
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have comp_derivative {g : W U → ℝ} (hg : ContMDiff nativeModel 𝓘(ℝ) ∞ g) :
      fderiv ℝ (g ∘ f) z =
        (mfderiv nativeModel 𝓘(ℝ) g w).comp (mfderiv 𝓘(ℝ, Disk 2) nativeModel f z) :=
    (model_derivative (g ∘ f)).symm.trans
      (mfderiv_comp z (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)))
  let L₁ : (Euclidean4 × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    mfderiv nativeModel 𝓘(ℝ) N.ρ w
  let L₂ : (Euclidean4 × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    mfderiv nativeModel 𝓘(ℝ) Res.neat.ρ w
  let d : Disk 2 →L[ℝ] (Euclidean4 × EuclideanSpace ℝ (Fin 1)) :=
    mfderiv 𝓘(ℝ, Disk 2) nativeModel f z
  have hg₁ : fderiv ℝ (N.ρ ∘ f) z = L₁.comp d := comp_derivative N.smooth
  have hg₂ : fderiv ℝ (Res.neat.ρ ∘ f) z = L₂.comp d := comp_derivative Res.neat.smooth
  have hL : L₂ = a • L₁ := hprop
  have hcalc : fderiv ℝ (Res.neat.ρ ∘ f) z = a • fderiv ℝ (N.ρ ∘ f) z := by
    rw [hg₁, hg₂, hL]
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rw [hcalc]
  exact smul_ne_zero ha hreg

end Poincare4D.H1.Handle.I5X
