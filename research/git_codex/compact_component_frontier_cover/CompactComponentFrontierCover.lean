import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Compactness.Compact

noncomputable section
set_option autoImplicit false
open Set

namespace Poincare4D.CompactComponentFrontierCover

variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
  {U C : Set X}

/-- A compact subset of an open set is covered by finitely many ACTUAL
components of that open set, with every representative chosen in C. -/
theorem exists_finset_component_cover (hU : IsOpen U) (hC : IsCompact C)
    (hCU : C⊆U) :
    ∃s : Finset X,(∀x∈s,x∈C) ∧ C⊆⋃x∈s,connectedComponentIn U x := by
  classical
  have hcover : C⊆⋃x∈C,connectedComponentIn U x := by
    intro x hx
    exact mem_iUnion_of_mem x (mem_iUnion_of_mem hx (mem_connectedComponentIn (hCU hx)))
  obtain ⟨S,hSC,hSfin,hScov⟩ := hC.elim_finite_subcover_image
    (b:=C) (c:=fun x=>connectedComponentIn U x)
    (fun _ _=>hU.connectedComponentIn) hcover
  refine ⟨hSfin.toFinset,?_,?_⟩
  · intro x hx
    exact hSC (by simpa only [Set.Finite.mem_toFinset] using hx)
  · simpa only [Set.Finite.mem_toFinset] using hScov

/-- Every actual component meeting C equals a component represented by this
same finite cover. This uses component equality at a common actual point. -/
theorem exists_finset_component_representatives (hU : IsOpen U) (hC : IsCompact C)
    (hCU : C⊆U) :
    ∃s : Finset X,(∀x∈s,x∈C) ∧ C⊆⋃x∈s,connectedComponentIn U x ∧
      ∀y : X,((connectedComponentIn U y)∩C).Nonempty →
        ∃x∈s,connectedComponentIn U y=connectedComponentIn U x := by
  obtain ⟨s,hsC,hcover⟩ := exists_finset_component_cover hU hC hCU
  refine ⟨s,hsC,hcover,?_⟩
  intro y hy
  obtain ⟨z,hzy,hzC⟩ := hy
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hcover hzC)
  obtain ⟨hxs,hzx⟩ := mem_iUnion.mp hx
  exact ⟨x,hxs,(connectedComponentIn_eq hzy).trans (connectedComponentIn_eq hzx).symm⟩

end Poincare4D.CompactComponentFrontierCover
