import H1I3PreparedTipPair
import H1I3AuxiliaryModel
import DifferentialGeometry.Topology.Manifold.InteriorAtlas
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I3NativePeriodic
open ProperCobordism DifferentialGeometry.Topology NativeComparisonTransport
open Section10Skeleton OriginalCountableMorseDecomposition
open DifferentialGeometry.Manifold I3Middle
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]

abbrev PhysicalInterior (U : Opens P) :=
  DifferentialGeometry.Manifold.intrinsicInterior nativeModel ∞ (by simp) (M := W U)

abbrev physicalAtlas (U : Opens P) :=
  interiorChartedSpace nativeModel ∞ (M := PhysicalInterior U)

abbrev NativeFive := Euclidean4 × EuclideanSpace ℝ (Fin 1)

def physicalCoordinates : NativeFive ≃L[ℝ] (Fin 5 → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp [NativeFive, Euclidean4, Module.finrank_prod])

abbrev physicalModel :=
  (𝓘(ℝ, NativeFive)).transContinuousLinearEquiv physicalCoordinates

instance physicalModel_boundaryless : physicalModel.Boundaryless where
  range_eq_univ := by
    rw [physicalModel, ModelWithCorners.transContinuousLinearEquiv_range,
      ModelWithCorners.range_eq_univ, image_univ, physicalCoordinates.surjective.range_eq]

theorem physicalInterior_manifold (U : Opens P) :
    let _ := physicalAtlas U
    IsManifold physicalModel ∞ (PhysicalInterior U) := by
  let _ := physicalAtlas U
  let _ : IsManifold 𝓘(ℝ, NativeFive) ∞ (PhysicalInterior U) :=
    interiorIsManifold nativeModel ∞
  dsimp [physicalModel]
  infer_instance

theorem physicalInterior_val_smooth (U : Opens P) :
    let _ := physicalAtlas U
    ContMDiff physicalModel nativeModel ∞ (Subtype.val : PhysicalInterior U → W U) := by
  let _ := physicalAtlas U
  simpa only [physicalModel, ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left]
    using contMDiff_intrinsicInterior_val nativeModel ∞ (by simp) (M := W U)

theorem physicalInterior_curve_smooth {U : Opens P} (g : ℝ → PhysicalInterior U) {V : Set ℝ}
    (hg : ContMDiffOn 𝓘(ℝ) nativeModel ∞ (Subtype.val ∘ g) V) :
    let _ := physicalAtlas U
    ContMDiffOn 𝓘(ℝ) physicalModel ∞ g V := by
  have h₀ : ContMDiffOn 𝓘(ℝ) nativeModel ∞ g V := by
    intro t ht
    have h := hg t ht
    rw [contMDiffWithinAt_iff_target] at h ⊢
    exact ⟨IsInducing.subtypeVal.tendsto_nhds_iff.mpr h.1, h.2⟩
  let _ := physicalAtlas U
  have h₁ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, NativeFive) ∞ g V :=
    (contMDiff_id_interiorAtlas nativeModel ∞ (M := PhysicalInterior U)).comp_contMDiffOn h₀
  simpa only [physicalModel, ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_right]
    using h₁

theorem physicalInterior_curve_regular {U : Opens P} (g : ℝ → PhysicalInterior U) {V : Set ℝ}
    (hV : IsOpen V) (hg : ContMDiffOn 𝓘(ℝ) nativeModel ∞ (Subtype.val ∘ g) V)
    {t : ℝ} (ht : t ∈ V) (hr : mfderiv 𝓘(ℝ) nativeModel (Subtype.val ∘ g) t 1 ≠ 0) :
    let _ := physicalAtlas U
    mfderiv 𝓘(ℝ) physicalModel g t 1 ≠ 0 := by
  let _ := physicalAtlas U
  have h₁ := (physicalInterior_curve_smooth g hg).contMDiffAt (hV.mem_nhds ht)
  have h₂ := (physicalInterior_val_smooth U).contMDiffAt (x := g t)
  change mfderiv 𝓘(ℝ) physicalModel g t 1 ≠ 0
  intro hz
  apply hr
  rw [mfderiv_comp t (h₂.mdifferentiableAt (by simp)) (h₁.mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, hz, map_zero]

end Poincare4D.H1.Handle.I3NativePeriodic
