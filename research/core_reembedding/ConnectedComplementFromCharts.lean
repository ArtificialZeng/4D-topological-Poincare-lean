import Mathlib.Topology.Connected.LocallyPathConnected

/-! The complement's global path connectedness is deduced from the actual
local normal-complement charts. It is not added as a global hypothesis. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.CoreReembedding.ConnectedComplementFromCharts

open Set Topology

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]

theorem closure_component_inter_subset {U : Set X} (hU : IsOpen U)
    {x y : X} (hy : y ∈ U) (hc : y ∈ closure (pathComponentIn U x)) :
    y ∈ pathComponentIn U x := by
  obtain ⟨z, hzQ, hzP⟩ := (mem_closure_iff.mp hc)
    (pathComponentIn U y) (hU.pathComponentIn y) (mem_pathComponentIn_self hy)
  exact hzP.trans hzQ.symm

/-- A closed surface with connected local punctured charts does not split
a connected, locally path connected ambient space.  This applies both to
regular charts and transverse normal-crossing charts. -/
theorem pathConnected_dense_open [ConnectedSpace X] {U : Set X}
    (hU : IsOpen U) (hdense : Dense U)
    (hlocal : ∀ z : X, ∃ V : Set X, IsOpen V ∧ z ∈ V ∧ IsPathConnected (U ∩ V)) :
    IsPathConnected U := by
  obtain ⟨x, hx⟩ := hdense.nonempty
  let P := pathComponentIn U x
  have hclopen : IsOpen (closure P) := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨V, hV, hzV, hUV⟩ := hlocal z
    obtain ⟨w, hwV, hwP⟩ := (mem_closure_iff.mp hz) V hV hzV
    have hsub : U ∩ V ⊆ P := by
      intro v hv
      exact hwP.trans ((hUV.joinedIn w ⟨pathComponentIn_subset hwP, hwV⟩ v hv).mono
        inter_subset_left)
    have hVcl : V ⊆ closure P :=
      (hdense.open_subset_closure_inter hV).trans
        (closure_mono (by simpa only [inter_comm V U] using hsub))
    exact Filter.mem_of_superset (hV.mem_nhds hzV) hVcl
  have hwhole : closure P = univ :=
    (show IsClopen (closure P) from ⟨isClosed_closure, hclopen⟩).eq_univ
      ⟨x, subset_closure (mem_pathComponentIn_self hx)⟩
  refine ⟨x, hx, fun y hy => ?_⟩
  apply closure_component_inter_subset hU hy
  change y ∈ closure P
  rw [hwhole]
  trivial

/-- During an open-chart exhaustion, the overlap remains path connected
because it contains the dense connected local complement. -/
theorem pathConnected_enlarged_overlap {U V W : Set X}
    (hdense : Dense U) (hV : IsOpen V) (hW : IsOpen W) (hUW : U ⊆ W)
    (hUV : IsPathConnected (U ∩ V)) : IsPathConnected (W ∩ V) := by
  apply ((hW.inter hV).isConnected_iff_isPathConnected).mp
  apply hUV.isConnected.subset_closure
  · exact inter_subset_inter_left V hUW
  · intro x hx
    have he := hdense.open_subset_closure_inter hV hx.2
    simpa only [inter_comm V U] using he

end Poincare4D.CoreReembedding.ConnectedComplementFromCharts
