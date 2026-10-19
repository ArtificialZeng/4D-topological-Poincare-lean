import ActualTubeAmbientSmooth
import ActualFullLevelSmoothFactor

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualSmoothMorseNormalProducts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts
open ActualMorseLevelSpheres ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) {c : ℝ}

section Belt
variable (D : MorseChart 5 2 two_le_five c fiveModel g)
variable
  (hrI : ∀w : FullLevel U g (c+(handleRadius D)^2/2), nativeModel.IsInteriorPoint w.val →
    ¬IsCriticalPointAt nativeModel g w.val)
  (hrB : ∀p : P, g (bottom (U:Set P) p)=c+(handleRadius D)^2/2 →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P=>g (bottom (U:Set P) x)) p)
  (hrT : ∀p : U, g (top (U:Set P) p)=c+(handleRadius D)^2/2 →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U=>g (top (U:Set P) x)) p)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Explicit five-vector-model to ORIGINAL native model conversion. -/
theorem beltTube_native_ambient_smooth :
    ContMDiff NormalProductModel nativeModel ∞ (fun w : NormalSphereProduct (handleRadius D) => (beltTubeMap D w).val) := by
  exact (fiveCoordinates.contMDiff_transContinuousLinearEquiv_right (I:=nativeModel)).mp
    (beltTube_ambient_contMDiff D)

/-- Same original index-two tube map is C∞ INTO the genuine globally
regular full four-dimensional level, not merely ambient-smooth. -/
theorem actual_indexTwo_beltTube_smooth :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c+(handleRadius D)^2/2) hrI hrB hrT
    ContMDiff NormalProductModel (𝓡∂ 4) ∞ (fun w : NormalSphereProduct (handleRadius D) => beltTubeMap D w) := by
  let _ := actualFullLevelSmoothChartedSpace U g hg (c+(handleRadius D)^2/2) hrI hrB hrT
  exact (actualFullLevel_contMDiff_iff U g hg (c+(handleRadius D)^2/2) hrI hrB hrT le_rfl).mpr
    (beltTube_native_ambient_smooth U g D)

/-- The original belt S2 is C∞ in the same actual full regular level. -/
theorem actual_indexTwo_beltSphere_smooth :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c+(handleRadius D)^2/2) hrI hrB hrT
    ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun v : CellBoundary 3 => beltSphereAt D v) := by
  let _ := actualFullLevelSmoothChartedSpace U g hg (c+(handleRadius D)^2/2) hrI hrB hrT
  apply (actualFullLevel_contMDiff_iff U g hg (c+(handleRadius D)^2/2) hrI hrB hrT le_rfl).mpr
  change ContMDiff 𝓘(ℝ,E2) nativeModel ∞ (fun v : CellBoundary 3 => (beltSphereAt D v).val)
  exact (fiveCoordinates.contMDiff_transContinuousLinearEquiv_right (I:=nativeModel)).mp
    (beltSphere_ambient_contMDiff D)
end Belt

section Attaching
variable (D : MorseChart 5 3 three_le_five c fiveModel g)
variable
  (hrI : ∀w : FullLevel U g (c-handleHeight D), nativeModel.IsInteriorPoint w.val →
    ¬IsCriticalPointAt nativeModel g w.val)
  (hrB : ∀p : P, g (bottom (U:Set P) p)=c-handleHeight D →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P=>g (bottom (U:Set P) x)) p)
  (hrT : ∀p : U, g (top (U:Set P) p)=c-handleHeight D →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U=>g (top (U:Set P) x)) p)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem attachingTube_native_ambient_smooth :
    ContMDiff NormalProductModel nativeModel ∞ (fun w : NormalSphereProduct (handleRadius D) => (attachingTubeMap D w).val) := by
  exact (fiveCoordinates.contMDiff_transContinuousLinearEquiv_right (I:=nativeModel)).mp
    (attachingTube_ambient_contMDiff D)

/-- Same original index-three tube map is C∞ into its ACTUAL full regular
level; regularity is kept as a true global assumption at this API. -/
theorem actual_indexThree_attachingTube_smooth :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
    ContMDiff NormalProductModel (𝓡∂ 4) ∞ (fun w : NormalSphereProduct (handleRadius D) => attachingTubeMap D w) := by
  let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
  exact (actualFullLevel_contMDiff_iff U g hg (c-handleHeight D) hrI hrB hrT le_rfl).mpr
    (attachingTube_native_ambient_smooth U g D)

theorem actual_indexThree_attachingSphere_smooth :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
    ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun v : CellBoundary 3 => attachingSphereAt D v) := by
  let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
  apply (actualFullLevel_contMDiff_iff U g hg (c-handleHeight D) hrI hrB hrT le_rfl).mpr
  change ContMDiff 𝓘(ℝ,E2) nativeModel ∞ (fun v : CellBoundary 3 => (attachingSphereAt D v).val)
  exact (fiveCoordinates.contMDiff_transContinuousLinearEquiv_right (I:=nativeModel)).mp
    (attachingSphere_ambient_contMDiff D)
end Attaching

end Poincare4D.ActualSmoothMorseNormalProducts
