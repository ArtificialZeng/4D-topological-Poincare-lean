import NativeTubeDiffeomorphs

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

/-- The canonical ordinary-ball × true-S2 source is an actual C∞ manifold. -/
instance normalSphereProductIsManifold (r : ℝ) :
    IsManifold NormalProductModel ∞ (NormalSphereProduct r) := by
  infer_instance

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) {c : ℝ}

section Belt
variable (D : MorseChart 5 2 two_le_five c fiveModel g)
  (hrI : ∀w : FullLevel U g (c+(handleRadius D)^2/2), nativeModel.IsInteriorPoint w.val →
    ¬IsCriticalPointAt nativeModel g w.val)
  (hrB : ∀p : P, g (bottom (U:Set P) p)=c+(handleRadius D)^2/2 →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P=>g (bottom (U:Set P) x)) p)
  (hrT : ∀p : U, g (top (U:Set P) p)=c+(handleRadius D)^2/2 →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U=>g (top (U:Set P) x)) p)

/-- Its whole equivalence is exactly the OLD original product homeomorphism. -/
theorem actualIndexTwoBeltTubeDiffeomorph_toEquiv :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c+(handleRadius D)^2/2) hrI hrB hrT
    (actualIndexTwoBeltTubeDiffeomorph U g hg D hrI hrB hrT).toEquiv=(beltTubeHomeomorph D).toEquiv := rfl

/-- Actual point formula on the whole original product domain. -/
theorem actualIndexTwoBeltTubeDiffeomorph_apply_val (w : NormalSphereProduct (handleRadius D)) :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c+(handleRadius D)^2/2) hrI hrB hrT
    ((actualIndexTwoBeltTubeDiffeomorph U g hg D hrI hrB hrT) w).val=beltTubeMap D w := rfl

/-- Actual inverse formula is unchanged everywhere on the original open region. -/
theorem actualIndexTwoBeltTubeDiffeomorph_symm_apply (z : beltTubeOpen U g D) :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c+(handleRadius D)^2/2) hrI hrB hrT
    (actualIndexTwoBeltTubeDiffeomorph U g hg D hrI hrB hrT).symm z=beltTubeInverseOnOpen U g D z := rfl

/-- The exact zero section is the ORIGINAL closed-handle S2, parameter by parameter. -/
theorem actualIndexTwoBeltTubeDiffeomorph_zero_section (v : CellBoundary 3) :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c+(handleRadius D)^2/2) hrI hrB hrT
    ((actualIndexTwoBeltTubeDiffeomorph U g hg D hrI hrB hrT) (⟨0,by simpa using beltNormalRadius_pos D⟩,v)).val=
      beltSphereAt D v := beltTube_zero_section D v
end Belt

section Attaching
variable (D : MorseChart 5 3 three_le_five c fiveModel g)
  (hrI : ∀w : FullLevel U g (c-handleHeight D), nativeModel.IsInteriorPoint w.val →
    ¬IsCriticalPointAt nativeModel g w.val)
  (hrB : ∀p : P, g (bottom (U:Set P) p)=c-handleHeight D →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P=>g (bottom (U:Set P) x)) p)
  (hrT : ∀p : U, g (top (U:Set P) p)=c-handleHeight D →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U=>g (top (U:Set P) x)) p)

/-- Its whole equivalence is exactly the OLD original product homeomorphism. -/
theorem actualIndexThreeAttachingTubeDiffeomorph_toEquiv :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
    (actualIndexThreeAttachingTubeDiffeomorph U g hg D hrI hrB hrT).toEquiv=(attachingTubeHomeomorph D).toEquiv := rfl

/-- Actual point formula on the whole original product domain. -/
theorem actualIndexThreeAttachingTubeDiffeomorph_apply_val (w : NormalSphereProduct (handleRadius D)) :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
    ((actualIndexThreeAttachingTubeDiffeomorph U g hg D hrI hrB hrT) w).val=attachingTubeMap D w := rfl

/-- Actual inverse formula is unchanged everywhere on the original open region. -/
theorem actualIndexThreeAttachingTubeDiffeomorph_symm_apply (z : attachingTubeOpen U g D) :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
    (actualIndexThreeAttachingTubeDiffeomorph U g hg D hrI hrB hrT).symm z=attachingTubeInverseOnOpen U g D z := rfl

/-- The exact zero section is the ORIGINAL closed-handle S2, parameter by parameter. -/
theorem actualIndexThreeAttachingTubeDiffeomorph_zero_section (v : CellBoundary 3) :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
    ((actualIndexThreeAttachingTubeDiffeomorph U g hg D hrI hrB hrT) (⟨0,by simpa using beltNormalRadius_pos D⟩,v)).val=
      attachingSphereAt D v := attachingTube_zero_section D v
end Attaching

end Poincare4D.ActualSmoothMorseNormalProducts
