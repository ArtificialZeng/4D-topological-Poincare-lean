import ActualDETComponentTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualDETLevelComponent
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open ActualRegularMiddleLevelSmooth DifferentialGeometry.Topology.Morse

section Lifting
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [PreconnectedSpace X] (f : C(X,Y)) (x₀ : X)

/-- A connected source stays in the component of its actual base image. -/
theorem map_mem_image_component (x : X) : f x ∈ connectedComponent (f x₀) := by
  apply f.continuous.mapsTo_connectedComponent x₀
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact mem_univ x

/-- Literal factorization, changing only the codomain subtype. -/
def componentLift : C(X, connectedComponent (f x₀)) :=
  ⟨fun x => ⟨f x,map_mem_image_component f x₀ x⟩,
    f.continuous.subtype_mk _⟩

@[simp] theorem componentLift_val (x : X) :
    (componentLift f x₀ x).val = f x := rfl

/-- Factorization retains a supplied actual closed embedding. -/
theorem componentLift_isClosedEmbedding (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (componentLift f x₀) := by
  exact Topology.IsClosedEmbedding.of_comp Topology.IsEmbedding.subtypeVal hf
end Lifting

section Native
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] [SecondCountableTopology P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ)
  (hrI : ∀ w : FullLevel U g c, nativeModel.IsInteriorPoint w.val →
    ¬IsCriticalPointAt nativeModel g w.val)
  (hrB : ∀ p : P, g (bottom (U : Set P) p)=c →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P => g (bottom (U : Set P) x)) p)
  (hrT : ∀ p : U, g (top (U : Set P) p)=c →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U => g (top (U : Set P) x)) p)

include hg hrI hrB hrT

omit [T2Space P] [SecondCountableTopology P] in
/-- The original level atlas makes its actual components open. -/
theorem actual_level_component_isOpen (v₀ : FullLevel U g c) :
    IsOpen (connectedComponent v₀) := by
  let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
  let _ : LocallyPathConnectedSpace (FullLevel U g c) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) (FullLevel U g c)
  exact isOpen_connectedComponent

/-- Four-dimensional connected working ambient, with the SAME inherited
topology, literal inclusion, and physical boundary. -/
theorem actual_component_environment (v₀ : FullLevel U g c) :
    ComponentEnvironment U g c v₀ := by
  let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g c) :=
    actualFullLevel_isManifold U g hg c hrI hrB hrT
  let _ : LocallyPathConnectedSpace (FullLevel U g c) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) (FullLevel U g c)
  let O : Opens (FullLevel U g c) :=
    ⟨connectedComponent v₀,actual_level_component_isOpen U g hg c hrI hrB hrT v₀⟩
  let _ : LocallyPathConnectedSpace O := O.isOpen.locallyPathConnectedSpace
  let _ : ConnectedSpace O := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let _ : PathConnectedSpace O := PathConnectedSpace.of_locallyPathConnectedSpace
  let _ : ChartedSpace (EuclideanHalfSpace 4) O :=
    TopologicalSpace.Opens.instChartedSpace (s := O)
  let _ : SecondCountableTopology (CappedCylinder (U : Set P)) := inferInstance
  let _ : SecondCountableTopology (FullLevel U g c) :=
    Subtype.secondCountableTopology {w : CappedCylinder (U : Set P) | g w = c}
  have hsc : SecondCountableTopology O := by
    change SecondCountableTopology {x : FullLevel U g c // x ∈ connectedComponent v₀}
    exact Subtype.secondCountableTopology (connectedComponent v₀)
  refine ⟨(inferInstance : PathConnectedSpace O),(inferInstance : T2Space O),hsc,
    (TopologicalSpace.Opens.instChartedSpace (H := EuclideanHalfSpace 4) (s := O)),?_,?_,?_⟩
  · change IsManifold (𝓡∂ 4) ∞ O
    infer_instance
  · exact (actualFullLevel_native_inclusion_smooth U g hg c hrI hrB hrT).comp
      (contMDiff_subtype_val (I := 𝓡∂ 4) (U := O))
  · intro x
    exact (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val (I := 𝓡∂ 4)
      (u := O) (x := x)).trans
        (actualFullLevel_boundary_iff U g hg c hrI hrB hrT x.val)
end Native

/-- Exact raw original-data target, without additional success assumptions. -/
theorem actualDETComponentTarget_holds : actualDETComponentTarget := by
  unfold actualDETComponentTarget
  intro P _ _ _ _ _ U g
  dsimp only
  intro hg c hrI hrB hrT v₀
  exact actual_component_environment U g hg c hrI hrB hrT v₀

end Poincare4D.ActualDETLevelComponent
