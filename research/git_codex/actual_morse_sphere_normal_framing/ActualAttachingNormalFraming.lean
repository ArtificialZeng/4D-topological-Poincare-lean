import EqualSphereTransport
import NativeTubeDiffeomorphIdentities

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

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) {c : ℝ}

variable (D : MorseChart 5 3 three_le_five c fiveModel g)
  (hrI : ∀w : FullLevel U g (c-handleHeight D), nativeModel.IsInteriorPoint w.val →
    ¬IsCriticalPointAt nativeModel g w.val)
  (hrB : ∀p : P, g (bottom (U:Set P) p)=c-handleHeight D →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P=>g (bottom (U:Set P) x)) p)
  (hrT : ∀p : U, g (top (U:Set P) p)=c-handleHeight D →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U=>g (top (U:Set P) x)) p)

/-- The actual smooth product's zero section is the ORIGINAL sphere map,
as a whole function, with no new chart or normal data selected. -/
theorem actualAttachingZeroSphere_eq :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
    tubeZeroSphere (beltNormalRadius_pos D) (attachingTubeOpen U g D)
      (actualIndexThreeAttachingTubeDiffeomorph U g hg D hrI hrB hrT)=attachingSphereAt D := by
  let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
  exact funext (actualIndexThreeAttachingTubeDiffeomorph_zero_section U g hg D hrI hrB hrT)

/-- Actual original S2 derivative is injective, produced from the real tube
and its actual smooth inverse. Global regularity stays an honest input. -/
theorem actualAttachingSphere_derivative_injective (u : CellBoundary 3) :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
    Injective (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (fun v : CellBoundary 3 => attachingSphereAt D v) u) := by
  let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
  rw [←actualAttachingZeroSphere_eq U g hg D hrI hrB hrT]
  exact tubeZeroSphere_derivative_injective (beltNormalRadius_pos D) (attachingTubeOpen U g D)
    (actualIndexThreeAttachingTubeDiffeomorph U g hg D hrI hrB hrT) u

/-- TRUE normal tangent quotient of the ORIGINAL S2 in its ACTUAL regular
four-dimensional level. Diffeomorphism/rank/framing are NOT input premises. -/
def actualAttachingNormalQuotientEquiv (u : CellBoundary 3) :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
    (TangentSpace (𝓡∂ 4) (attachingSphereAt D u) ⧸
      (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (fun v : CellBoundary 3 => attachingSphereAt D v) u).range) ≃ₗ[ℝ] NormalPlane := by
  let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
  exact equalSphereNormalEquiv (actualAttachingZeroSphere_eq U g hg D hrI hrB hrT) u
    (tubeNormalQuotientEquiv (beltNormalRadius_pos D) (attachingTubeOpen U g D)
      (actualIndexThreeAttachingTubeDiffeomorph U g hg D hrI hrB hrT) u)

/-- The explicit i-th normal tangent vector dT(e_i,0) in the full original level. -/
def actualAttachingNormalVector (u : CellBoundary 3) (i : Fin 2) :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
    TangentSpace (𝓡∂ 4) (attachingSphereAt D u) := by
  let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
  exact equalSphereNormalVector (actualAttachingZeroSphere_eq U g hg D hrI hrB hrT) u
    (tubeNormalVector (beltNormalRadius_pos D) (attachingTubeOpen U g D)
      (actualIndexThreeAttachingTubeDiffeomorph U g hg D hrI hrB hrT) u i)

/-- Their two quotient classes are an actual basis, not a dimension claim. -/
def actualAttachingNormalBasis (u : CellBoundary 3) :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
    Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 4) (attachingSphereAt D u) ⧸
      (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (fun v : CellBoundary 3 => attachingSphereAt D v) u).range) := by
  let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
  exact equalSphereNormalBasis (actualAttachingZeroSphere_eq U g hg D hrI hrB hrT) u
    (tubeNormalBasis (beltNormalRadius_pos D) (attachingTubeOpen U g D)
      (actualIndexThreeAttachingTubeDiffeomorph U g hg D hrI hrB hrT) u)

theorem actualAttachingNormalBasis_apply (u : CellBoundary 3) (i : Fin 2) :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
    actualAttachingNormalBasis U g hg D hrI hrB hrT u i=
      Submodule.Quotient.mk (actualAttachingNormalVector U g hg D hrI hrB hrT u i) := by
  let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
  exact equalSphereNormalBasis_apply (actualAttachingZeroSphere_eq U g hg D hrI hrB hrT) u
    (tubeNormalBasis (beltNormalRadius_pos D) (attachingTubeOpen U g D)
      (actualIndexThreeAttachingTubeDiffeomorph U g hg D hrI hrB hrT) u)
    (tubeNormalVector (beltNormalRadius_pos D) (attachingTubeOpen U g D)
      (actualIndexThreeAttachingTubeDiffeomorph U g hg D hrI hrB hrT) u)
    (tubeNormalBasis_apply (beltNormalRadius_pos D) (attachingTubeOpen U g D)
      (actualIndexThreeAttachingTubeDiffeomorph U g hg D hrI hrB hrT) u) i

/-- Explicit original tube-formula derivative, reindexed ONLY by the true
zero-section equality. This is the promised dT(e_i,0) representative. -/
theorem actualAttachingNormalVector_eq_derivative (u : CellBoundary 3) (i : Fin 2) :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
    actualAttachingNormalVector U g hg D hrI hrB hrT u i=
      equalSphereNormalVector (actualAttachingZeroSphere_eq U g hg D hrI hrB hrT) u
        (mfderiv NormalProductModel (𝓡∂ 4)
          (fun w : NormalSphereProduct (handleRadius D) => attachingTubeMap D w)
          (zeroNormal (beltNormalRadius_pos D) u)
          ((EuclideanSpace.basisFun (Fin 2) ℝ) i,0)) := by
  let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
  exact congrArg (equalSphereNormalVector (actualAttachingZeroSphere_eq U g hg D hrI hrB hrT) u)
    (tubeNormalVector_eq_derivative (beltNormalRadius_pos D) (attachingTubeOpen U g D)
      (actualIndexThreeAttachingTubeDiffeomorph U g hg D hrI hrB hrT) u i)

theorem actualAttachingNormalVectors_linearIndependent (u : CellBoundary 3) :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
    LinearIndependent ℝ (fun i : Fin 2 =>
      (Submodule.Quotient.mk (actualAttachingNormalVector U g hg D hrI hrB hrT u i) :
        TangentSpace (𝓡∂ 4) (attachingSphereAt D u) ⧸
          (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (fun v : CellBoundary 3 => attachingSphereAt D v) u).range)) := by
  let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
  simpa only [←actualAttachingNormalBasis_apply U g hg D hrI hrB hrT u] using
    (actualAttachingNormalBasis U g hg D hrI hrB hrT u).linearIndependent

theorem actualAttachingNormalVectors_span (u : CellBoundary 3) :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
    Submodule.span ℝ (range (fun i : Fin 2 =>
      (Submodule.Quotient.mk (actualAttachingNormalVector U g hg D hrI hrB hrT u i) :
        TangentSpace (𝓡∂ 4) (attachingSphereAt D u) ⧸
          (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (fun v : CellBoundary 3 => attachingSphereAt D v) u).range)))=⊤ := by
  let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
  simpa only [←actualAttachingNormalBasis_apply U g hg D hrI hrB hrT u] using
    (actualAttachingNormalBasis U g hg D hrI hrB hrT u).span_eq

end Poincare4D.ActualMorseSphereNormalFraming
