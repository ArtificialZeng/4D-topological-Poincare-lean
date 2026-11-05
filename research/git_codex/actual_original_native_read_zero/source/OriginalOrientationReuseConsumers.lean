import OriginalOrientationReuseMain
import ActualMorseInputs
import OriginalCountableMorseDecomposition

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularLevelOrientation
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open ActualRegularMiddleLevelSmooth DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Manifold

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]

/-- Literal expanded raw target consumer, with no orientation of X or normal as input. -/
theorem expanded_raw_orientation_consumer
    (oP : DifferentialGeometry.ManifoldOrientation 𝓘(ℝ,Euclidean4) P 4)
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ t : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ t})
    (c : ℝ)
    (hrI : ∀ w : FullLevel U g c, nativeModel.IsInteriorPoint w.val →
      ¬IsCriticalPointAt nativeModel g w.val)
    (hrB : ∀ p : P, g (bottom (U : Set P) p) = c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P => g (bottom (U : Set P) x)) p)
    (hrT : ∀ p : U, g (top (U : Set P) p) = c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U => g (top (U : Set P) x)) p) :
    let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
    let _ := actualFullLevel_isManifold U g hg c hrI hrB hrT
    Nonempty (DifferentialGeometry.ManifoldOrientation (𝓡∂ 4) (FullLevel U g c) 4) :=
  actualRegularLevelOrientationTarget_holds P oP U g hg hsub c hrI hrB hrT

/-- O-P discharges the original puncture orientation, never assuming simply-connected X. -/
theorem exists_actual_full_level_orientation_of_simply_connected [SimplyConnectedSpace P]
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ t : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ t})
    (c : ℝ)
    (hrI : ∀ w : FullLevel U g c, nativeModel.IsInteriorPoint w.val →
      ¬IsCriticalPointAt nativeModel g w.val)
    (hrB : ∀ p : P, g (bottom (U : Set P) p) = c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P => g (bottom (U : Set P) x)) p)
    (hrT : ∀ p : U, g (top (U : Set P) p) = c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U => g (top (U : Set P) x)) p) :
    let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
    let _ := actualFullLevel_isManifold U g hg c hrI hrB hrT
    Nonempty (DifferentialGeometry.ManifoldOrientation (𝓡∂ 4) (FullLevel U g c) 4) := by
  obtain ⟨oP⟩ := exists_manifoldOrientation_of_simply_connected
    (M := P) (by simp [Euclidean4] : Module.finrank ℝ Euclidean4 = 4)
  exact expanded_raw_orientation_consumer oP U g hg hsub c hrI hrB hrT

open CountableMorseSupplier OriginalCountableMorseDecomposition

/-- Original end baselines transport the true three-stratum regularity. -/
theorem original_bottom_regular
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ) (f₀ : P → ℝ) (f₁ : U → ℝ)
    (hb : ∀ p, g (bottom (U : Set P) p) = f₀ p)
    (c : ℝ) (hr : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) c) :
    ∀ p : P, g (bottom (U : Set P) p) = c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P => g (bottom (U : Set P) x)) p := by
  intro p hp
  rw [funext hb]
  exact hr.2.1 p ((hb p).symm.trans hp)

theorem original_top_regular
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ) (f₀ : P → ℝ) (f₁ : U → ℝ)
    (ht : ∀ p, g (top (U : Set P) p) = f₁ p)
    (c : ℝ) (hr : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) c) :
    ∀ p : U, g (top (U : Set P) p) = c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U => g (top (U : Set P) x)) p := by
  intro p hp
  have he : (fun x : U => g (top (U : Set P) x)) = f₁ := funext (fun x => ht x)
  rw [he]
  exact hr.2.2 p ((ht p).symm.trans hp)

/-- Actual original Morse data supplies compact sublevels internally. All remaining
inputs are the actual selected smooth P and a true original regular value. -/
theorem original_morse_orientation_consumer [SimplyConnectedSpace P]
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ) (f₀ : P → ℝ) (f₁ : U → ℝ)
    (D : OriginalMorseData U g f₀ f₁)
    (hb : ∀ p, g (bottom (U : Set P) p) = f₀ p)
    (ht : ∀ p, g (top (U : Set P) p) = f₁ p)
    (c : ℝ) (hr : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) c) :
    let hrI := fun (w : FullLevel U g c) (_ : nativeModel.IsInteriorPoint w.val) =>
      hr.1 w.val w.property
    let hrB := original_bottom_regular U g f₀ f₁ hb c hr
    let hrT := original_top_regular U g f₀ f₁ ht c hr
    let _ := actualFullLevelSmoothChartedSpace U g D.smooth c hrI hrB hrT
    let _ := actualFullLevel_isManifold U g D.smooth c hrI hrB hrT
    Nonempty (DifferentialGeometry.ManifoldOrientation (𝓡∂ 4) (FullLevel U g c) 4) := by
  exact exists_actual_full_level_orientation_of_simply_connected
    U g D.smooth D.sublevels c _ _ _

/-- SAME OriginalRealization, function and native regular level; no hsub input. -/
theorem actual_original_realization_orientation_consumer [SimplyConnectedSpace P]
    (U : Opens P) (R : OriginalRealization U) (c : ℝ)
    (hr : RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) c) :
    let hrI := fun (w : FullLevel U R.function c) (_ : nativeModel.IsInteriorPoint w.val) =>
      hr.1 w.val w.property
    let hrB := original_bottom_regular U R.function R.bottom_function R.top_function
      R.bottom_baseline c hr
    let hrT := original_top_regular U R.function R.bottom_function R.top_function
      R.top_baseline c hr
    let _ := actualFullLevelSmoothChartedSpace U R.function R.data.smooth c hrI hrB hrT
    let _ := actualFullLevel_isManifold U R.function R.data.smooth c hrI hrB hrT
    Nonempty (DifferentialGeometry.ManifoldOrientation (𝓡∂ 4) (FullLevel U R.function c) 4) :=
  original_morse_orientation_consumer U R.function R.bottom_function R.top_function
    R.data R.bottom_baseline R.top_baseline c hr

end Poincare4D.ActualRegularLevelOrientation
