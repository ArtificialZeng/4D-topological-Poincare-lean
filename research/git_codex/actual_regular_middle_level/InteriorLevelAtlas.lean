import PointwiseLevelCharts
import DifferentialGeometry.Topology.Manifold.Homeomorph.Transport

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevel
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Manifold DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem interiorFunction_level_regular (U : Opens P)
    (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (c : ℝ) (hr : ∀ w : InteriorLevel U g c,
      ¬IsCriticalPointAt nativeModel g w.val) :
    let _ := actualInteriorAtlas U
  let _ : interiorModel.Boundaryless := interiorModel_boundaryless
    ∀ x : ActualInterior U, g x = c →
      mfderiv interiorModel 𝓘(ℝ,ℝ) (fun y : ActualInterior U => g y) x ≠ 0 := by
  let _ := actualInteriorAtlas U
  let _ : interiorModel.Boundaryless := interiorModel_boundaryless
  change ∀ x : ActualInterior U, g x = c →
    mfderiv interiorModel 𝓘(ℝ,ℝ) (fun y : ActualInterior U => g y) x ≠ 0
  intro x hx
  exact interiorFunction_noncritical U g hg x (hr ⟨x.val,hx,x.property⟩)

/-- The reference regular-level atlas is instantiated on the actual OPEN
native interior and pulled back to the literal original subtype. -/
@[instance_reducible]
def interiorLevelMorseChartedSpace (U : Opens P)
    (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (c : ℝ) (hr : ∀ w : InteriorLevel U g c,
      ¬IsCriticalPointAt nativeModel g w.val) :
    ChartedSpace (MorseModel 4) (InteriorLevel U g c) := by
  let _ := actualInteriorAtlas U
  let _ : interiorModel.Boundaryless := interiorModel_boundaryless
  let _ : IsManifold 𝓘(ℝ,Euclidean4 × EuclideanSpace ℝ (Fin 1)) ∞ (ActualInterior U) :=
    interiorIsManifold nativeModel ∞
  let _ := RegularLevel.levelChartedSpace (m := 4) interiorModel
    (interiorFunction_smooth U g hg) (interiorFunction_level_regular U g hg c hr)
  exact Homeomorph.pullbackChartedSpace (H := MorseModel 4) (interiorLevelHomeomorph U g c)

/-- Genuine compatible smooth FOUR-dimensional atlas on the original
interior level, with no boundaryless structure asserted on original W. -/
theorem interiorLevelMorseIsManifold (U : Opens P)
    (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (c : ℝ) (hr : ∀ w : InteriorLevel U g c,
      ¬IsCriticalPointAt nativeModel g w.val) :
    let _ := interiorLevelMorseChartedSpace U g hg c hr
    IsManifold 𝓘(ℝ,MorseModel 4) ∞ (InteriorLevel U g c) := by
  let _ := actualInteriorAtlas U
  let _ : interiorModel.Boundaryless := interiorModel_boundaryless
  let _ : IsManifold 𝓘(ℝ,Euclidean4 × EuclideanSpace ℝ (Fin 1)) ∞ (ActualInterior U) :=
    interiorIsManifold nativeModel ∞
  let _ := RegularLevel.levelChartedSpace (m := 4) interiorModel
    (interiorFunction_smooth U g hg) (interiorFunction_level_regular U g hg c hr)
  let _ := RegularLevel.levelIsManifold (m := 4) interiorModel
    (interiorFunction_smooth U g hg) (interiorFunction_level_regular U g hg c hr)
  exact Homeomorph.instIsManifoldPullback (I := 𝓘(ℝ,MorseModel 4))
    (n := ∞) (interiorLevelHomeomorph U g c)

/-- The compatible four-dimensional level atlas maps smoothly back to the
SAME original W, using the literal subtype inclusion. -/
theorem interiorLevel_inclusion_smooth (U : Opens P)
    (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (c : ℝ) (hr : ∀ w : InteriorLevel U g c,
      ¬IsCriticalPointAt nativeModel g w.val) :
    let _ := interiorLevelMorseChartedSpace U g hg c hr
    ContMDiff 𝓘(ℝ,MorseModel 4) nativeModel ∞
      (Subtype.val : InteriorLevel U g c → CappedCylinder (U : Set P)) := by
  let _ := actualInteriorAtlas U
  let _ : interiorModel.Boundaryless := interiorModel_boundaryless
  let _ : IsManifold 𝓘(ℝ,Euclidean4 × EuclideanSpace ℝ (Fin 1)) ∞ (ActualInterior U) :=
    interiorIsManifold nativeModel ∞
  let _ := RegularLevel.levelChartedSpace (m := 4) interiorModel
    (interiorFunction_smooth U g hg) (interiorFunction_level_regular U g hg c hr)
  let _ := RegularLevel.levelIsManifold (m := 4) interiorModel
    (interiorFunction_smooth U g hg) (interiorFunction_level_regular U g hg c hr)
  have hinc := RegularLevel.contMDiff_level_inclusion (m := 4) interiorModel
    (interiorFunction_smooth U g hg) (interiorFunction_level_regular U g hg c hr)
  have hval : ContMDiff interiorModel nativeModel ∞
      (Subtype.val : ActualInterior U → CappedCylinder (U : Set P)) := by
    simpa only [interiorModel,ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left] using
      (contMDiff_intrinsicInterior_val nativeModel ∞ (by simp)
        (M := CappedCylinder (U : Set P)))
  let _ := interiorLevelMorseChartedSpace U g hg c hr
  change ContMDiff 𝓘(ℝ,MorseModel 4) nativeModel ∞
    (Subtype.val : InteriorLevel U g c → CappedCylinder (U : Set P))
  exact hval.comp (hinc.comp (Homeomorph.contMDiff_pullback
    (I := 𝓘(ℝ,MorseModel 4)) (n := ∞) (interiorLevelHomeomorph U g c)))

end Poincare4D.ActualRegularMiddleLevel
