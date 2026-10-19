import ClosedHandleRealization
import JointHandleSeparation
import DifferentialGeometry.Topology.Handle.Basic

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualMorseLevelSpheres
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment

variable {n k : ℕ} {hk : k≤n} {c : ℝ}
variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
variable {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}

/-- The original handle attaching sphere lies on the literal lower level. -/
theorem attachingSphere_value (D : MorseChart n k hk c I f) (u : CellBoundary k) :
    f (closedHandle D (attachingSphereInclusion k (n-k) u))=c-handleHeight D := by
  exact handleAttaching_value D (u,closedCellCenter (n-k))

/-- The original handle belt sphere lies on its literal positive level. -/
theorem beltSphere_value (D : MorseChart n k hk c I f) (v : CellBoundary (n-k)) :
    f (closedHandle D (beltSphereInclusion k (n-k) v))=c+(handleRadius D)^2/2 := by
  have h := closedHandle_value D (beltSphereInclusion k (n-k) v)
  simpa [beltSphereInclusion,closedCellCenter,cellBoundaryInclusion,v.property,div_eq_mul_inv,mul_comm] using h

/-- No model or membership certificate is supplied: the actual old closed
handle and existing reference attaching-sphere inclusion define this map. -/
def attachingSphereAt (D : MorseChart n k hk c I f) :
    CellBoundary k → {x : X // f x=c-handleHeight D} :=
  fun u => ⟨closedHandle D (attachingSphereInclusion k (n-k) u),attachingSphere_value D u⟩

/-- The actual belt sphere in the original higher level. -/
def beltSphereAt (D : MorseChart n k hk c I f) :
    CellBoundary (n-k) → {x : X // f x=c+(handleRadius D)^2/2} :=
  fun v => ⟨closedHandle D (beltSphereInclusion k (n-k) v),beltSphere_value D v⟩

theorem attachingSphereAt_val (D : MorseChart n k hk c I f) (u : CellBoundary k) :
    (attachingSphereAt D u).val=closedHandle D (attachingSphereInclusion k (n-k) u) := rfl

theorem beltSphereAt_val (D : MorseChart n k hk c I f) (v : CellBoundary (n-k)) :
    (beltSphereAt D v).val=closedHandle D (beltSphereInclusion k (n-k) v) := rfl

theorem isClosedEmbedding_attachingSphereAt [T2Space X] (D : MorseChart n k hk c I f) :
    IsClosedEmbedding (attachingSphereAt D) := by
  have h := (isClosedEmbedding_closedHandle D).comp (isClosedEmbedding_attachingSphereInclusion k (n-k))
  apply (h.continuous.subtype_mk _).isClosedEmbedding
  intro u v huv
  exact h.injective (congrArg Subtype.val huv)

theorem isClosedEmbedding_beltSphereAt [T2Space X] (D : MorseChart n k hk c I f) :
    IsClosedEmbedding (beltSphereAt D) := by
  have h := (isClosedEmbedding_closedHandle D).comp (isClosedEmbedding_beltSphereInclusion k (n-k))
  apply (h.continuous.subtype_mk _).isClosedEmbedding
  intro u v huv
  exact h.injective (congrArg Subtype.val huv)

theorem attachingSphere_mem_chart (D : MorseChart n k hk c I f) (u : CellBoundary k) :
    (attachingSphereAt D u).val∈D.χ.target :=
  closedHandle_mem_target D _

theorem beltSphere_mem_chart (D : MorseChart n k hk c I f) (v : CellBoundary (n-k)) :
    (beltSphereAt D v).val∈D.χ.target :=
  closedHandle_mem_target D _

end Poincare4D.ActualMorseLevelSpheres
