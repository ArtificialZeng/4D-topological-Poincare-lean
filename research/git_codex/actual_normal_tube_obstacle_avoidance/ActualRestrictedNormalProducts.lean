import NormalProductRestriction
import ActualNativeBeltNeighborhood
import ActualNativeAttachingNeighborhood

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNormalTubeObstacleAvoidance
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ActualMorseLevelSpheres

variable {n k : ℕ} {hk : k≤n} {c : ℝ}
variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
variable {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}

/-- Original negative Morse coordinate, not a projection defined using a desired image. -/
def beltOriginalProjection (D : MorseChart n k hk c I f) (z : BeltLevel D) :
    EuclideanSpace ℝ (Fin k) := negPart hk (D.χ.symm z.val)

theorem beltOriginalProjection_product (D : MorseChart n k hk c I f) (w : BeltTubeDomain D) :
    beltOriginalProjection D ((beltTubeHomeomorph D) w).val=w.1.val := by
  change negPart hk (D.χ.symm (D.χ (beltModelPoint hk (handleRadius D) w.1.val w.2)))=w.1.val
  rw [D.χ.left_inv (beltModelPoint_mem_source D w),beltModelPoint_negative]

theorem beltOriginalProjection_continuousOn (D : MorseChart n k hk c I f) :
    ContinuousOn (beltOriginalProjection D) (beltTubeSet D) := by
  have hchi : ContinuousOn (fun z : BeltLevel D => D.χ.symm z.val) (beltTubeSet D) :=
    D.χ.symm.continuousOn_toFun.comp continuous_subtype_val.continuousOn (fun _ hz => hz.1)
  exact (continuous_negPart hk).comp_continuousOn hchi

/-- Smaller target in the SAME physical belt level, by original inverse-chart coordinates. -/
abbrev BeltRestrictedTarget (D : MorseChart n k hk c I f) (epsilon : ℝ) :=
  restrictedNormalTarget (beltTubeSet D) (beltOriginalProjection D) epsilon

def beltRestrictedProduct (D : MorseChart n k hk c I f) {epsilon : ℝ}
    (he : epsilon≤handleRadius D) :
    ({x : EuclideanSpace ℝ (Fin k) // ‖x‖<epsilon} × CellBoundary (n-k)) ≃ₜ
      BeltRestrictedTarget D epsilon :=
  restrictedNormalHomeomorph (beltTubeHomeomorph D) (beltOriginalProjection D)
    (beltOriginalProjection_product D) he

theorem beltRestrictedProduct_point (D : MorseChart n k hk c I f) {epsilon : ℝ}
    (he : epsilon≤handleRadius D)
    (w : {x : EuclideanSpace ℝ (Fin k) // ‖x‖<epsilon} × CellBoundary (n-k)) :
    (beltRestrictedProduct D he w).val=beltTubeMap D (smallNormalInclusion he w) := rfl

theorem isOpen_beltRestrictedTarget (D : MorseChart n k hk c I f) (epsilon : ℝ) :
    IsOpen (BeltRestrictedTarget D epsilon) :=
  isOpen_restrictedNormalTarget (beltOriginalProjection D) (isOpen_beltTubeSet D) (beltOriginalProjection_continuousOn D) epsilon

theorem beltRestrictedProduct_zero (D : MorseChart n k hk c I f) {epsilon : ℝ}
    (hp : 0<epsilon) (he : epsilon≤handleRadius D) (v : CellBoundary (n-k)) :
    (beltRestrictedProduct D he (⟨0,by simpa using hp⟩,v)).val=beltSphereAt D v :=
  beltTube_zero_section D v

/-- An ORIGINAL closed obstacle disjoint from the OLD sphere is avoided by an
ACTUAL smaller normal product. No desired smaller map or radius is an input. -/
theorem exists_belt_protected_product (D : MorseChart n k hk c I f)
    (K : Set X) (hK : IsClosed K)
    (hzero : Disjoint (range (fun v : CellBoundary (n-k) => (beltSphereAt D v).val)) K) :
    ∃epsilon : ℝ, ∃hp : 0<epsilon, ∃he : epsilon≤handleRadius D,
      IsOpen (BeltRestrictedTarget D epsilon) ∧
      (∀v, (beltRestrictedProduct D he (⟨0,by simpa using hp⟩,v)).val=beltSphereAt D v) ∧
      ∀z : BeltRestrictedTarget D epsilon, z.val.val∉K := by
  let T : BeltTubeDomain D→X := fun w => (beltTubeMap D w).val
  have hT : Continuous T :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (beltTubeHomeomorph D).continuous)
  have h0 (v : CellBoundary (n-k)) : T (⟨0,by simpa using beltNormalRadius_pos D⟩,v)∉K := by
    change (beltTubeMap D (⟨0,_⟩,v)).val∉K
    rw [beltTube_zero_section D v]
    exact fun hz => disjoint_left.mp hzero ⟨v,rfl⟩ hz
  obtain ⟨epsilon,hp,he,havoid⟩ := exists_uniform_normal_radius (beltNormalRadius_pos D) T hT K hK h0
  refine ⟨epsilon,hp,he,isOpen_beltRestrictedTarget D epsilon,beltRestrictedProduct_zero D hp he,?_⟩
  intro z
  obtain ⟨w,rfl⟩ := (beltRestrictedProduct D he).surjective z
  exact havoid (smallNormalInclusion he w).1 w.1.property.le w.2

/-- Original positive Morse coordinate for the original attaching product. -/
def attachingOriginalProjection (D : MorseChart n k hk c I f) (z : AttachingLevel D) :
    EuclideanSpace ℝ (Fin (n-k)) := posPart hk (D.χ.symm z.val)

theorem attachingOriginalProjection_product (D : MorseChart n k hk c I f) (w : AttachingTubeDomain D) :
    attachingOriginalProjection D ((attachingTubeHomeomorph D) w).val=w.1.val := by
  change posPart hk (D.χ.symm (D.χ (attachingModelPoint hk (attachingNormalScale D) w.1.val w.2)))=w.1.val
  rw [D.χ.left_inv (attachingModelPoint_mem_source D w),attachingModelPoint_positive]

theorem attachingOriginalProjection_continuousOn (D : MorseChart n k hk c I f) :
    ContinuousOn (attachingOriginalProjection D) (attachingTubeSet D) := by
  have hchi : ContinuousOn (fun z : AttachingLevel D => D.χ.symm z.val) (attachingTubeSet D) :=
    D.χ.symm.continuousOn_toFun.comp continuous_subtype_val.continuousOn (fun _ hz => hz.1)
  exact (continuous_posPart hk).comp_continuousOn hchi

abbrev AttachingRestrictedTarget (D : MorseChart n k hk c I f) (epsilon : ℝ) :=
  restrictedNormalTarget (attachingTubeSet D) (attachingOriginalProjection D) epsilon

def attachingRestrictedProduct (D : MorseChart n k hk c I f) {epsilon : ℝ}
    (he : epsilon≤handleRadius D) :
    ({y : EuclideanSpace ℝ (Fin (n-k)) // ‖y‖<epsilon} × CellBoundary k) ≃ₜ
      AttachingRestrictedTarget D epsilon :=
  restrictedNormalHomeomorph (attachingTubeHomeomorph D) (attachingOriginalProjection D)
    (attachingOriginalProjection_product D) he

theorem attachingRestrictedProduct_point (D : MorseChart n k hk c I f) {epsilon : ℝ}
    (he : epsilon≤handleRadius D)
    (w : {y : EuclideanSpace ℝ (Fin (n-k)) // ‖y‖<epsilon} × CellBoundary k) :
    (attachingRestrictedProduct D he w).val=attachingTubeMap D (smallNormalInclusion he w) := rfl

theorem isOpen_attachingRestrictedTarget (D : MorseChart n k hk c I f) (epsilon : ℝ) :
    IsOpen (AttachingRestrictedTarget D epsilon) :=
  isOpen_restrictedNormalTarget (attachingOriginalProjection D) (isOpen_attachingTubeSet D) (attachingOriginalProjection_continuousOn D) epsilon

theorem attachingRestrictedProduct_zero (D : MorseChart n k hk c I f) {epsilon : ℝ}
    (hp : 0<epsilon) (he : epsilon≤handleRadius D) (u : CellBoundary k) :
    (attachingRestrictedProduct D he (⟨0,by simpa using hp⟩,u)).val=attachingSphereAt D u :=
  attachingTube_zero_section D u

theorem exists_attaching_protected_product (D : MorseChart n k hk c I f)
    (K : Set X) (hK : IsClosed K)
    (hzero : Disjoint (range (fun u : CellBoundary k => (attachingSphereAt D u).val)) K) :
    ∃epsilon : ℝ, ∃hp : 0<epsilon, ∃he : epsilon≤handleRadius D,
      IsOpen (AttachingRestrictedTarget D epsilon) ∧
      (∀u, (attachingRestrictedProduct D he (⟨0,by simpa using hp⟩,u)).val=attachingSphereAt D u) ∧
      ∀z : AttachingRestrictedTarget D epsilon, z.val.val∉K := by
  let T : AttachingTubeDomain D→X := fun w => (attachingTubeMap D w).val
  have hT : Continuous T :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (attachingTubeHomeomorph D).continuous)
  have h0 (u : CellBoundary k) : T (⟨0,by simpa using beltNormalRadius_pos D⟩,u)∉K := by
    change (attachingTubeMap D (⟨0,_⟩,u)).val∉K
    rw [attachingTube_zero_section D u]
    exact fun hz => disjoint_left.mp hzero ⟨u,rfl⟩ hz
  obtain ⟨epsilon,hp,he,havoid⟩ := exists_uniform_normal_radius (beltNormalRadius_pos D) T hT K hK h0
  refine ⟨epsilon,hp,he,isOpen_attachingRestrictedTarget D epsilon,attachingRestrictedProduct_zero D hp he,?_⟩
  intro z
  obtain ⟨w,rfl⟩ := (attachingRestrictedProduct D he).surjective z
  exact havoid (smallNormalInclusion he w).1 w.1.property.le w.2

/-- Nonvacuity at the actual index-two sphere: the original zero section stays. -/
theorem indexTwo_beltRestricted_resident
    {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ (MorseModel 5) H} {f : X→ℝ} {c : ℝ}
    (D : MorseChart 5 2 (by decide) c I f) {epsilon : ℝ}
    (hp : 0<epsilon) (he : epsilon≤handleRadius D) :
    Nonempty (BeltRestrictedTarget D epsilon) :=
  ⟨beltRestrictedProduct D he (⟨0,by simpa using hp⟩,spherePoint3)⟩

/-- Nonvacuity at the actual index-three sphere, with the same old zero section. -/
theorem indexThree_attachingRestricted_resident
    {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ (MorseModel 5) H} {f : X→ℝ} {c : ℝ}
    (D : MorseChart 5 3 (by decide) c I f) {epsilon : ℝ}
    (hp : 0<epsilon) (he : epsilon≤handleRadius D) :
    Nonempty (AttachingRestrictedTarget D epsilon) :=
  ⟨attachingRestrictedProduct D he (⟨0,by simpa using hp⟩,spherePoint3)⟩

end Poincare4D.ActualNormalTubeObstacleAvoidance
