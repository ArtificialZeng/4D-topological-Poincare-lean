import ActualLevelSpheres

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualMorseLevelSpheres
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ProperJointHandles ProperCobordism

/-- A literal unit vector gives an actual resident of the reference S². -/
def spherePoint3 : CellBoundary 3 :=
  ⟨EuclideanSpace.single (0:Fin 3) (1:ℝ), by simp [EuclideanSpace.single]⟩

/-- In dimension five an index-two belt is exactly the existing S² model. -/
def indexTwoBeltSphereAt
    {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ (MorseModel 5) H} {f : X→ℝ} {c : ℝ}
    (D : MorseChart 5 2 (by omega) c I f) :
    CellBoundary 3 → {x : X // f x=c+(handleRadius D)^2/2} := beltSphereAt D

/-- In dimension five an index-three attaching sphere is exactly S². -/
def indexThreeAttachingSphereAt
    {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ (MorseModel 5) H} {f : X→ℝ} {c : ℝ}
    (D : MorseChart 5 3 (by omega) c I f) :
    CellBoundary 3 → {x : X // f x=c-handleHeight D} := attachingSphereAt D

theorem indexTwo_belt_level_resident
    {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ (MorseModel 5) H} {f : X→ℝ} {c : ℝ}
    (D : MorseChart 5 2 (by omega) c I f) :
    Nonempty {x : X // f x=c+(handleRadius D)^2/2} :=
  ⟨indexTwoBeltSphereAt D spherePoint3⟩

theorem indexThree_attaching_level_resident
    {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ (MorseModel 5) H} {f : X→ℝ} {c : ℝ}
    (D : MorseChart 5 3 (by omega) c I f) :
    Nonempty {x : X // f x=c-handleHeight D} :=
  ⟨indexThreeAttachingSphereAt D spherePoint3⟩

section Native
variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}
variable (F : JointFamily U g f₀ f₁ a b N)
variable (p : {x : CappedCylinder (U:Set P) | g x∈Icc a b ∧
  IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x})

/-- Actual joint-family attaching sphere, with its physical native level. -/
def jointAttachingSphereAt := attachingSphereAt (F.interior.D p)

/-- Actual joint-family belt sphere, with its physical native level. -/
def jointBeltSphereAt := beltSphereAt (F.interior.D p)

theorem jointAttachingSphere_closedEmbedding [T2Space P] :
    IsClosedEmbedding (jointAttachingSphereAt F p) := isClosedEmbedding_attachingSphereAt _

theorem jointBeltSphere_closedEmbedding [T2Space P] :
    IsClosedEmbedding (jointBeltSphereAt F p) := isClosedEmbedding_beltSphereAt _

theorem jointAttachingSphere_native_interior (u : CellBoundary (F.interior.k p)) :
    ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).IsInteriorPoint (jointAttachingSphereAt F p u).val :=
  F.interior.interior p _ (attachingSphere_mem_chart (F.interior.D p) u)

theorem jointBeltSphere_native_interior (v : CellBoundary (5-F.interior.k p)) :
    ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).IsInteriorPoint (jointBeltSphereAt F p v).val :=
  F.interior.interior p _ (beltSphere_mem_chart (F.interior.D p) v)

theorem jointAttachingSphere_original_band (u : CellBoundary (F.interior.k p)) :
    a<g (jointAttachingSphereAt F p u).val ∧ g (jointAttachingSphereAt F p u).val<b :=
  F.interior.band p _

theorem jointBeltSphere_original_band (v : CellBoundary (5-F.interior.k p)) :
    a<g (jointBeltSphereAt F p v).val ∧ g (jointBeltSphereAt F p v).val<b :=
  F.interior.band p _

theorem joint_indexTwo_belt_dimension (hindex : F.interior.k p=2) :
    5-F.interior.k p=3 := by omega

theorem joint_indexTwo_belt_resident (hindex : F.interior.k p=2) :
    ∃v : CellBoundary (5-F.interior.k p),
      ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).IsInteriorPoint (jointBeltSphereAt F p v).val := by
  let v : CellBoundary (5-F.interior.k p) := by simpa only [hindex] using spherePoint3
  exact ⟨v,jointBeltSphere_native_interior F p v⟩

theorem joint_indexThree_attaching_resident (hindex : F.interior.k p=3) :
    ∃u : CellBoundary (F.interior.k p),
      ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).IsInteriorPoint (jointAttachingSphereAt F p u).val := by
  let u : CellBoundary (F.interior.k p) := by simpa only [hindex] using spherePoint3
  exact ⟨u,jointAttachingSphere_native_interior F p u⟩

end Native
end Poincare4D.ActualMorseLevelSpheres
