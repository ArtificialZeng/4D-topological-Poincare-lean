import ContinuousTubeNormalSections

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMorseSphereNormalFraming
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport

section EqualMap
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold J 1 X]

/-- Continuous section transport along equality of actual WHOLE sphere maps. -/
theorem equalSphereNormalVectors_continuous {e f : CellBoundary 3→X} (h : e=f)
    (v : (u : CellBoundary 3)→TangentSpace J (e u))
    (hv : Continuous (fun u => (⟨e u,v u⟩ : TangentBundle J X))) :
    Continuous (fun u =>
      (⟨f u,equalSphereNormalVector h u (v u)⟩ : TangentBundle J X)) := by
  cases h
  exact hv
end EqualMap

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

/-- The explicit dT(e_i,0) representative is a globally CONTINUOUS vector
section along the ORIGINAL sphere, in the actual full-level tangent bundle. -/
theorem actualBeltNormalVectors_continuous (i : Fin 2) :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c+(handleRadius D)^2/2) hrI hrB hrT
    let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c+(handleRadius D)^2/2)) :=
      actualFullLevel_isManifold U g hg (c+(handleRadius D)^2/2) hrI hrB hrT
    Continuous (fun u : CellBoundary 3 =>
      (⟨beltSphereAt D u,actualBeltNormalVector U g hg D hrI hrB hrT u i⟩ :
        TangentBundle (𝓡∂ 4) (FullLevel U g (c+(handleRadius D)^2/2)))) := by
  let _ := actualFullLevelSmoothChartedSpace U g hg (c+(handleRadius D)^2/2) hrI hrB hrT
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c+(handleRadius D)^2/2)) :=
    actualFullLevel_isManifold U g hg (c+(handleRadius D)^2/2) hrI hrB hrT
  exact equalSphereNormalVectors_continuous
    (actualBeltZeroSphere_eq U g hg D hrI hrB hrT)
    (fun u => tubeNormalVector (beltNormalRadius_pos D) (beltTubeOpen U g D)
      (actualIndexTwoBeltTubeDiffeomorph U g hg D hrI hrB hrT) u i)
    (tubeNormalVectors_continuous (beltNormalRadius_pos D) (beltTubeOpen U g D)
      (actualIndexTwoBeltTubeDiffeomorph U g hg D hrI hrB hrT) i)
end Belt

section Attaching
variable (D : MorseChart 5 3 three_le_five c fiveModel g)
  (hrI : ∀w : FullLevel U g (c-handleHeight D), nativeModel.IsInteriorPoint w.val →
    ¬IsCriticalPointAt nativeModel g w.val)
  (hrB : ∀p : P, g (bottom (U:Set P) p)=c-handleHeight D →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P=>g (bottom (U:Set P) x)) p)
  (hrT : ∀p : U, g (top (U:Set P) p)=c-handleHeight D →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U=>g (top (U:Set P) x)) p)

/-- The explicit dT(e_i,0) representative is a globally CONTINUOUS vector
section along the ORIGINAL sphere, in the actual full-level tangent bundle. -/
theorem actualAttachingNormalVectors_continuous (i : Fin 2) :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
    let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c-handleHeight D)) :=
      actualFullLevel_isManifold U g hg (c-handleHeight D) hrI hrB hrT
    Continuous (fun u : CellBoundary 3 =>
      (⟨attachingSphereAt D u,actualAttachingNormalVector U g hg D hrI hrB hrT u i⟩ :
        TangentBundle (𝓡∂ 4) (FullLevel U g (c-handleHeight D)))) := by
  let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c-handleHeight D)) :=
    actualFullLevel_isManifold U g hg (c-handleHeight D) hrI hrB hrT
  exact equalSphereNormalVectors_continuous
    (actualAttachingZeroSphere_eq U g hg D hrI hrB hrT)
    (fun u => tubeNormalVector (beltNormalRadius_pos D) (attachingTubeOpen U g D)
      (actualIndexThreeAttachingTubeDiffeomorph U g hg D hrI hrB hrT) u i)
    (tubeNormalVectors_continuous (beltNormalRadius_pos D) (attachingTubeOpen U g D)
      (actualIndexThreeAttachingTubeDiffeomorph U g hg D hrI hrB hrT) i)
end Attaching

end Poincare4D.ActualMorseSphereNormalFraming
