import InteriorRegularLevelAtlas
import Poincare4D.BasicTopology
import Poincare4D.Freedman.Proper.CappedBoundary

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualInteriorRegularLevel
open ProperCobordism DifferentialGeometry.Topology.Morse
open InteriorRegularLevelAtlas

/-- Canonical finite-dimensional linear reindexings; these affect only model
coordinates and do not change any point or charted-space topology. -/
private def fiveCoordinates : (Euclidean4 × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] MorseModel 5 :=
  (LinearEquiv.ofFinrankEq _ _ (by simp [Euclidean4,MorseModel])).toContinuousLinearEquiv

private def fourCoordinates : Euclidean4 ≃L[ℝ] MorseModel 4 :=
  (LinearEquiv.ofFinrankEq _ _ (by simp [Euclidean4,MorseModel])).toContinuousLinearEquiv

variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] (U : Opens P)
attribute [local instance] CappedBoundary.cappedChartedSpace
    CappedBoundary.isManifold_capped TopologicalSpace.Opens.instChartedSpace

abbrev Native := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
abbrev W := CappedCylinder (U : Set P)

/-- Exactly the original native interior and the original level equation. -/
abbrev LiteralLevel (g : W U → ℝ) (t : ℝ) :=
  {x : W U // Native.IsInteriorPoint x ∧ g x=t}

/-- A nested subtype with the SAME original point and inherited topology. -/
abbrev Level (g : W U → ℝ) (t : ℝ) :=
  InteriorRegularLevelAtlas.Level Native g t

def literalLevelHomeomorph (g : W U → ℝ) (t : ℝ) : LiteralLevel U g t ≃ₜ Level U g t :=
  InteriorRegularLevelAtlas.literalLevelHomeomorph Native g t

/-- The four-dimensional Euclidean atlas is constructed from native smoothness
and actual regularity on the native interior, without a Boundaryless W premise. -/
@[reducible] def levelChartedSpace {g : W U → ℝ} {t : ℝ}
    (hg : ContMDiff Native 𝓘(ℝ,ℝ) ∞ g)
    (hr : ∀ x, Native.IsInteriorPoint x → g x=t → mfderiv Native 𝓘(ℝ,ℝ) g x ≠ 0) :
    ChartedSpace Euclidean4 (Level U g t) :=
  levelEuclideanAtlas Native fiveCoordinates fourCoordinates.symm hg hr

theorem level_isManifold {g : W U → ℝ} {t : ℝ}
    (hg : ContMDiff Native 𝓘(ℝ,ℝ) ∞ g)
    (hr : ∀ x, Native.IsInteriorPoint x → g x=t → mfderiv Native 𝓘(ℝ,ℝ) g x ≠ 0) :
    letI := levelChartedSpace U hg hr
    IsManifold 𝓘(ℝ,Euclidean4) ∞ (Level U g t) :=
  levelEuclidean_isManifold Native fiveCoordinates fourCoordinates.symm hg hr

theorem natural_inclusion_continuous (g : W U → ℝ) (t : ℝ) :
    Continuous (fun x : Level U g t => (x.val : W U)) :=
  continuous_level_inclusion Native g t

theorem natural_inclusion_isEmbedding (g : W U → ℝ) (t : ℝ) :
    IsEmbedding (fun x : Level U g t => (x.val : W U)) :=
  IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal

theorem natural_inclusion_smooth {g : W U → ℝ} {t : ℝ}
    (hg : ContMDiff Native 𝓘(ℝ,ℝ) ∞ g)
    (hr : ∀ x, Native.IsInteriorPoint x → g x=t → mfderiv Native 𝓘(ℝ,ℝ) g x ≠ 0) :
    letI := levelChartedSpace U hg hr
    ContMDiff 𝓘(ℝ,Euclidean4) Native ∞ (fun x : Level U g t => (x.val : W U)) :=
  levelEuclidean_inclusion_smooth Native fiveCoordinates fourCoordinates.symm hg hr

/-- Every chosen chart is an actual open four-dimensional chart around the
same level point; no chart existence is assumed. -/
theorem actual_local_chart {g : W U → ℝ} {t : ℝ}
    (hg : ContMDiff Native 𝓘(ℝ,ℝ) ∞ g)
    (hr : ∀ x, Native.IsInteriorPoint x → g x=t → mfderiv Native 𝓘(ℝ,ℝ) g x ≠ 0)
    (x : Level U g t) :
    letI := levelChartedSpace U hg hr
    ∃ e : OpenPartialHomeomorph (Level U g t) Euclidean4, x ∈ e.source := by
  let := levelChartedSpace U hg hr
  exact ⟨chartAt Euclidean4 x, mem_chart_source Euclidean4 x⟩

end Poincare4D.ActualInteriorRegularLevel
