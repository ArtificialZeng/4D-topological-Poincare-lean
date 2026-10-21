import ActualDETLevelComponent
import ActualGloballyRegularSphereLevels
import ActualNativeLevelSpheres
import DifferentialGeometry.Topology.FundamentalGroup.Sphere

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Poincare4D.ActualDETLevelComponent
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ProperCobordism
open NativeComparisonTransport CountableMorseSupplier ActualRegularMiddleLevelBoundary
open ActualMorseLevelSpheres RegularMorseSphereLevels

/-- Same vectors and inherited topology; no new model of the sphere. -/
def actualSphereTwoHomeomorph : CellBoundary 3 ≃ₜ SphereTwo :=
  Homeomorph.setCongr (by
    ext x
    change (‖x‖=1) ↔ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    exact mem_sphere_zero_iff_norm.symm)

theorem actualSphereTwo_connected : ConnectedSpace (CellBoundary 3) := by
  let _ : SimplyConnectedSpace (CellBoundary 3) :=
    actualSphereTwoHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  infer_instance

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] [SecondCountableTopology P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {c : ℝ}

/-- Original index-two belt S² in a connected actual four-manifold.
The existing original-data producer supplies all three global regularities.
The sphere's old map and closed embedding survive codomain restriction. -/
theorem original_indexTwo_belt_component
    (D : OriginalMorseData U g f₀ f₁)
    (D₀ : MorseChart 5 2 (by omega) c fiveModel g) :
    ∃ S : RegularSphereChart D₀,
      let t := c + (handleRadius S.chart)^2/2
      let b : CellBoundary 3 → FullLevel U g t := beltSphereAt S.chart
      ComponentEnvironment U g t (b spherePoint3) ∧
      ∃ β : C(CellBoundary 3, LevelComponent U g t (b spherePoint3)),
        IsClosedEmbedding β ∧ ∀ u, (β u).val = b u := by
  obtain ⟨S⟩ := exists_original_regular_sphere_chart D D₀
  have hu := regularSphereChart_upper_regular S
  let _ : ConnectedSpace (CellBoundary 3) := actualSphereTwo_connected
  let b : C(CellBoundary 3, FullLevel U g (c + (handleRadius S.chart)^2/2)) :=
    ⟨beltSphereAt S.chart,(isClosedEmbedding_beltSphereAt S.chart).continuous⟩
  refine ⟨S,?_,componentLift b spherePoint3,?_,?_⟩
  · exact actualDETComponentTarget_holds P U g D.smooth _
      (fun w _ => hu.1 w.val w.property) hu.2.1 hu.2.2 (b spherePoint3)
  · exact componentLift_isClosedEmbedding b spherePoint3 (isClosedEmbedding_beltSphereAt S.chart)
  · intro u
    rfl

/-- Original index-three attaching S² has the same connected-ambient
factorization, with its original lower energy and map retained. -/
theorem original_indexThree_attaching_component
    (D : OriginalMorseData U g f₀ f₁)
    (D₀ : MorseChart 5 3 (by omega) c fiveModel g) :
    ∃ S : RegularSphereChart D₀,
      let t := c - handleHeight S.chart
      let a : CellBoundary 3 → FullLevel U g t := attachingSphereAt S.chart
      ComponentEnvironment U g t (a spherePoint3) ∧
      ∃ α : C(CellBoundary 3, LevelComponent U g t (a spherePoint3)),
        IsClosedEmbedding α ∧ ∀ u, (α u).val = a u := by
  obtain ⟨S⟩ := exists_original_regular_sphere_chart D D₀
  have hl := regularSphereChart_lower_regular S
  let _ : ConnectedSpace (CellBoundary 3) := actualSphereTwo_connected
  let a : C(CellBoundary 3, FullLevel U g (c - handleHeight S.chart)) :=
    ⟨attachingSphereAt S.chart,(isClosedEmbedding_attachingSphereAt S.chart).continuous⟩
  refine ⟨S,?_,componentLift a spherePoint3,?_,?_⟩
  · exact actualDETComponentTarget_holds P U g D.smooth _
      (fun w _ => hl.1 w.val w.property) hl.2.1 hl.2.2 (a spherePoint3)
  · exact componentLift_isClosedEmbedding a spherePoint3 (isClosedEmbedding_attachingSphereAt S.chart)
  · intro u
    rfl

end Poincare4D.ActualDETLevelComponent
