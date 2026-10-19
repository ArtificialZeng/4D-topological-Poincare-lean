import DifferentialGeometry.Topology.Handle.Attachment.Basic
import DifferentialGeometry.Topology.Handle.Attachment.Comparison
import DifferentialGeometry.Topology.Handle.Pair
import DifferentialGeometry.Topology.FundamentalGroup.Nullhomotopy
import Mathlib.Topology.Homotopy.Contractible

/-!
Actual core-disk fillings in adjunction spaces. The disk is the composite of
the child's actual core map with the adjunction cell map. The boundary formula
is the quotient's attaching relation, and radial contraction supplies the
nullhomotopy. No nullhomotopy is assumed in the data.
-/

noncomputable section

namespace Poincare4D.KinkyGeneratorFilling

open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Homotopy
open ContinuousMap unitInterval

universe u v w

/-- The explicit radial contraction of the boundary of an actual disk map. -/
def radialBoundaryHomotopy {k : ℕ} {Y : Type u} [TopologicalSpace Y]
    (F : C(ClosedCell k, Y)) :
    (F.comp ⟨cellBoundaryInclusion k, continuous_cellBoundaryInclusion k⟩).Homotopy
      (ContinuousMap.const _ (F (closedCellCenter k))) where
  toFun p := F (radialStep k p.1 (cellBoundaryInclusion k p.2))
  continuous_toFun := F.continuous.comp ((continuous_radialStep k).comp
    (continuous_fst.prodMk ((continuous_cellBoundaryInclusion k).comp continuous_snd)))
  map_zero_left s := by simp
  map_one_left s := by simp

/-- An immersed child core suffices: its composition with the actual quotient
map is already an actual continuous filling disk in the attached space. -/
def adjunctionCoreFilling {A : Type u} {Child : Type v} {X : Type w}
    [TopologicalSpace Child] [TopologicalSpace X]
    (i : A → Child) (φ : A → X) {k : ℕ} (core : C(ClosedCell k, Child)) :
    C(ClosedCell k, AdjunctionSpace i φ) :=
  (⟨adjunctionCell i φ, continuous_adjunctionCell i φ⟩ :
    C(Child, AdjunctionSpace i φ)).comp core

@[simp]
theorem adjunctionCoreFilling_apply {A : Type u} {Child : Type v} {X : Type w}
    [TopologicalSpace Child] [TopologicalSpace X]
    (i : A → Child) (φ : A → X) {k : ℕ} (core : C(ClosedCell k, Child))
    (d : ClosedCell k) :
    adjunctionCoreFilling i φ core d = adjunctionCell i φ (core d) := rfl

/-- The old attaching loop, viewed in the actual next adjunction space. -/
def attachedBoundary {A : Type u} {Child : Type v} {X : Type w}
    [TopologicalSpace A] [TopologicalSpace Child] [TopologicalSpace X]
    (i : A → Child) (φ : C(A, X)) {k : ℕ} (a : C(CellBoundary k, A)) :
    C(CellBoundary k, AdjunctionSpace i φ) :=
  (⟨adjunctionLower (i := i) φ, continuous_adjunctionLower i φ⟩ :
    C(X, AdjunctionSpace i φ)).comp (φ.comp a)

/-- The filling's boundary is exactly the old attaching loop, by the actual
adjunction relation. The input concerns the core's boundary parametrization,
not the existence of a filling or a homotopy. -/
theorem adjunctionCoreFilling_boundary
    {A : Type u} {Child : Type v} {X : Type w}
    [TopologicalSpace A] [TopologicalSpace Child] [TopologicalSpace X]
    (i : A → Child) (φ : C(A, X)) {k : ℕ} (core : C(ClosedCell k, Child))
    (a : C(CellBoundary k, A))
    (hboundary : ∀ s, core (cellBoundaryInclusion k s) = i (a s))
    (s : CellBoundary k) :
    adjunctionCoreFilling i φ core (cellBoundaryInclusion k s) =
      attachedBoundary i φ a s := by
  change adjunctionCell i φ (core (cellBoundaryInclusion k s)) =
    adjunctionLower φ (φ (a s))
  rw [hboundary]
  exact adjunction_coherence i φ (a s)

/-- The explicit disk contraction gives the nullhomotopy of the old loop after
attachment, including when the child core is immersed. -/
def adjunctionCoreNullhomotopy
    {A : Type u} {Child : Type v} {X : Type w}
    [TopologicalSpace A] [TopologicalSpace Child] [TopologicalSpace X]
    (i : A → Child) (φ : C(A, X)) {k : ℕ} (core : C(ClosedCell k, Child))
    (a : C(CellBoundary k, A))
    (hboundary : ∀ s, core (cellBoundaryInclusion k s) = i (a s)) :
    (attachedBoundary i φ a).Homotopy
      (ContinuousMap.const _ (adjunctionCoreFilling i φ core (closedCellCenter k))) :=
  (radialBoundaryHomotopy (adjunctionCoreFilling i φ core)).cast
    (ContinuousMap.ext (adjunctionCoreFilling_boundary i φ core a hboundary)) rfl

theorem attachedBoundary_nullhomotopic
    {A : Type u} {Child : Type v} {X : Type w}
    [TopologicalSpace A] [TopologicalSpace Child] [TopologicalSpace X]
    (i : A → Child) (φ : C(A, X)) {k : ℕ} (core : C(ClosedCell k, Child))
    (a : C(CellBoundary k, A))
    (hboundary : ∀ s, core (cellBoundaryInclusion k s) = i (a s)) :
    (attachedBoundary i φ a).Nullhomotopic :=
  ⟨_, ⟨adjunctionCoreNullhomotopy i φ core a hboundary⟩⟩

/-- The actual lower inclusion kills every fundamental-group class coming
from this attaching core circle. This is induced by the explicit child core
filling, rather than by a prescribed homomorphism or nullhomotopy. -/
theorem adjunction_kills_attaching_core_class
    {A : Type u} {Child : Type v} {X : Type w}
    [TopologicalSpace A] [TopologicalSpace Child] [TopologicalSpace X]
    (i : A → Child) (φ : C(A, X)) (core : C(ClosedCell 2, Child))
    (a : C(CellBoundary 2, A))
    (hboundary : ∀ s, core (cellBoundaryInclusion 2 s) = i (a s))
    (s : CellBoundary 2) (g : FundamentalGroup (CellBoundary 2) s) :
    FundamentalGroup.map
      (⟨adjunctionLower (i := i) φ, continuous_adjunctionLower i φ⟩ :
        C(X, AdjunctionSpace i φ)) (φ (a s))
      (FundamentalGroup.map (φ.comp a) s g) = 1 := by
  apply CategoryTheory.End.ext
  exact (Path.Homotopic.Quotient.map_comp).symm.trans
    (congrArg CategoryTheory.End.asHom
      (fundamentalGroup_map_eq_one_of_nullhomotopic (attachedBoundary i φ a)
        (attachedBoundary_nullhomotopic i φ core a hboundary) s g))

/-- The actual core of an ordinary four-dimensional two-handle. -/
def ordinaryCoreFilling {X : Type u} [TopologicalSpace X]
    (φ : Handle.AttachingRegion 2 2 → X) :
    C(ClosedCell 2, Handle.AdjunctionSpace 2 2 φ) :=
  adjunctionCoreFilling (Handle.attachingInclusion 2 2) φ
    (Handle.coreDiskInclusionContinuousMap 2 2)

/-- The old attaching core circle in the actual space after ordinary handle
attachment. This is the loop that the child's core disk fills. -/
def ordinaryAttachingCoreLoop {X : Type u} [TopologicalSpace X]
    (φ : C(Handle.AttachingRegion 2 2, X)) :
    C(CellBoundary 2, Handle.AdjunctionSpace 2 2 φ) :=
  attachedBoundary (Handle.attachingInclusion 2 2) φ
    ⟨Handle.attachingSphereInclusionAttachingRegion 2 2,
      Handle.continuous_attachingSphereInclusionAttachingRegion 2 2⟩

theorem ordinaryCoreFilling_boundary {X : Type u} [TopologicalSpace X]
    (φ : C(Handle.AttachingRegion 2 2, X)) (s : CellBoundary 2) :
    ordinaryCoreFilling φ (cellBoundaryInclusion 2 s) =
      Handle.lower φ (φ (s, closedCellCenter 2)) := by
  exact adjunctionCoreFilling_boundary (Handle.attachingInclusion 2 2) φ
    (Handle.coreDiskInclusionContinuousMap 2 2)
    ⟨Handle.attachingSphereInclusionAttachingRegion 2 2,
      Handle.continuous_attachingSphereInclusionAttachingRegion 2 2⟩
    (fun _ => rfl) s

theorem ordinaryAttachingCoreLoop_nullhomotopic {X : Type u} [TopologicalSpace X]
    (φ : C(Handle.AttachingRegion 2 2, X)) :
    (ordinaryAttachingCoreLoop φ).Nullhomotopic :=
  attachedBoundary_nullhomotopic (Handle.attachingInclusion 2 2) φ
    (Handle.coreDiskInclusionContinuousMap 2 2)
    ⟨Handle.attachingSphereInclusionAttachingRegion 2 2,
      Handle.continuous_attachingSphereInclusionAttachingRegion 2 2⟩ (fun _ => rfl)

/-- An actual ordinary child two-handle kills the class of its marked attaching
core circle under the actual lower inclusion. -/
theorem ordinary_attachment_kills_core_class {X : Type u} [TopologicalSpace X]
    (φ : C(Handle.AttachingRegion 2 2, X)) (s : CellBoundary 2)
    (g : FundamentalGroup (CellBoundary 2) s) :
    FundamentalGroup.map (⟨Handle.lower φ, Handle.continuous_lower φ⟩ :
      C(X, Handle.AdjunctionSpace 2 2 φ)) (φ (s, closedCellCenter 2))
      (FundamentalGroup.map (φ.comp
        ⟨Handle.attachingSphereInclusionAttachingRegion 2 2,
          Handle.continuous_attachingSphereInclusionAttachingRegion 2 2⟩) s g) = 1 :=
  adjunction_kills_attaching_core_class (Handle.attachingInclusion 2 2) φ
    (Handle.coreDiskInclusionContinuousMap 2 2)
    ⟨Handle.attachingSphereInclusionAttachingRegion 2 2,
      Handle.continuous_attachingSphereInclusionAttachingRegion 2 2⟩ (fun _ => rfl) s g

/-- For a core-projection attaching map, this concrete filling is precisely the
upstream thickening of the attached cell. -/
theorem ordinaryCoreFilling_eq_thicken {X : Type u} [TopologicalSpace X]
    (ψ : CellBoundary 2 → X) (d : ClosedCell 2) :
    ordinaryCoreFilling (Handle.coreProjectionAttachingMap 2 2 ψ) d =
      Handle.thicken 2 2 ψ (adjunctionCell (cellBoundaryInclusion 2) ψ d) :=
  (Handle.thicken_cell (l := 2) ψ d).symm

end Poincare4D.KinkyGeneratorFilling
