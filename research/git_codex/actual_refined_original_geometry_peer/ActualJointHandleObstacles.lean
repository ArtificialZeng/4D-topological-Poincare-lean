import ActualRestrictedNormalProducts

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualNormalTubeObstacleAvoidance
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ActualMorseLevelSpheres ProperMorseHandleCharts ProperJointHandles ProperCobordism

variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}
variable (F : JointFamily U g f₀ f₁ a b N)
variable (p : {x : CappedCylinder (U:Set P) | g x∈Icc a b ∧
  IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x})

/-- ALL other ORIGINAL interior closed handles, indexed by actual distinct points. -/
def otherInteriorHandles : Set (CappedCylinder (U:Set P)) :=
  ⋃q : {q : {x : CappedCylinder (U:Set P) | g x∈Icc a b ∧
    IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x} // q≠p},
    range (closedHandle (F.interior.D q.val))

/-- The obstacle includes complete ORIGINAL end boxes, not merely their cores. -/
def actualHandleObstacle : Set (CappedCylinder (U:Set P)) :=
  otherInteriorHandles F p ∪ endRegion U F.bottom F.top

theorem actualEndHandleObstacle_closed : IsClosed (endRegion U F.bottom F.top) := by
  let := F.bottom.finite.fintype
  let := F.top.finite.fintype
  exact (isClosed_iUnion_of_finite (fun q => (F.bottom.embedding q).isClosed_range)).union
    (isClosed_iUnion_of_finite (fun q => (F.top.embedding q).isClosed_range))

theorem otherInteriorHandles_closed : IsClosed (otherInteriorHandles F p) := by
  let := F.interior.finite.fintype
  exact isClosed_iUnion_of_finite (fun q => (F.interior.embedding q.val).isClosed_range)

theorem actualHandleObstacle_closed : IsClosed (actualHandleObstacle F p) :=
  (otherInteriorHandles_closed F p).union (actualEndHandleObstacle_closed F)

/-- Old disjoint closed handles and the actual chart/end-box separation prove
zero-section avoidance; no new obstacle certificate is assumed. -/
theorem jointBeltSphere_disjoint_obstacle :
    Disjoint (range (fun v : CellBoundary (5-F.interior.k p) =>
      (beltSphereAt (F.interior.D p) v).val)) (actualHandleObstacle F p) := by
  apply disjoint_left.mpr
  rintro z ⟨v,rfl⟩ (hother|hend)
  · obtain ⟨q,hq⟩ := mem_iUnion.mp hother
    exact disjoint_left.mp (F.interior.separated (Ne.symm q.property))
      ⟨beltSphereInclusion _ _ v,rfl⟩ hq
  · exact disjoint_left.mp (F.interior.avoids p)
      (beltSphere_mem_chart (F.interior.D p) v) hend

theorem jointAttachingSphere_disjoint_obstacle :
    Disjoint (range (fun u : CellBoundary (F.interior.k p) =>
      (attachingSphereAt (F.interior.D p) u).val)) (actualHandleObstacle F p) := by
  apply disjoint_left.mpr
  rintro z ⟨u,rfl⟩ (hother|hend)
  · obtain ⟨q,hq⟩ := mem_iUnion.mp hother
    exact disjoint_left.mp (F.interior.separated (Ne.symm q.property))
      ⟨attachingSphereInclusion _ _ u,rfl⟩ hq
  · exact disjoint_left.mp (F.interior.avoids p)
      (attachingSphere_mem_chart (F.interior.D p) u) hend

/-- From the actual original JointFamily alone, an actual smaller belt normal
product avoids EVERY other original closed handle and ALL original end boxes.
There is no closedness, desired radius, tube or avoidance input. -/
theorem exists_joint_belt_protected_product :
    ∃epsilon : ℝ, ∃hp : 0<epsilon, ∃he : epsilon≤handleRadius (F.interior.D p),
      IsOpen (BeltRestrictedTarget (F.interior.D p) epsilon) ∧
      (∀v, (beltRestrictedProduct (F.interior.D p) he (⟨0,by simpa using hp⟩,v)).val=
        beltSphereAt (F.interior.D p) v) ∧
      ∀z : BeltRestrictedTarget (F.interior.D p) epsilon, z.val.val∉actualHandleObstacle F p :=
  exists_belt_protected_product (F.interior.D p) (actualHandleObstacle F p)
    (actualHandleObstacle_closed F p) (jointBeltSphere_disjoint_obstacle F p)

/-- The SAME actual obstacle protection for the OLD attaching sphere/product. -/
theorem exists_joint_attaching_protected_product :
    ∃epsilon : ℝ, ∃hp : 0<epsilon, ∃he : epsilon≤handleRadius (F.interior.D p),
      IsOpen (AttachingRestrictedTarget (F.interior.D p) epsilon) ∧
      (∀u, (attachingRestrictedProduct (F.interior.D p) he (⟨0,by simpa using hp⟩,u)).val=
        attachingSphereAt (F.interior.D p) u) ∧
      ∀z : AttachingRestrictedTarget (F.interior.D p) epsilon, z.val.val∉actualHandleObstacle F p :=
  exists_attaching_protected_product (F.interior.D p) (actualHandleObstacle F p)
    (actualHandleObstacle_closed F p) (jointAttachingSphere_disjoint_obstacle F p)

end Poincare4D.ActualNormalTubeObstacleAvoidance
