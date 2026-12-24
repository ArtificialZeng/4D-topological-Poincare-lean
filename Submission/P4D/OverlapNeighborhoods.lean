import Submission.P4D.Port436
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Sets.Opens

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Topology Filter

namespace LashofOverlapNeighborhoods
variable {M : Type*} [TopologicalSpace M] [NormalSpace M] {X Y W : Set M}

/-- Adapter for Mathlib's existing closed-neighborhood intersection identity.
This is API plumbing, not a new normal separation argument. -/
theorem exists_pair (hX : IsClosed X) (hY : IsClosed Y) (hW : IsOpen W)
    (hXY : X ∩ Y ⊆ W) (U0 V0 : TopologicalSpace.Opens M)
    (hX0 : X ⊆ U0) (hY0 : Y ⊆ V0) :
    ∃ U V : TopologicalSpace.Opens M, X ⊆ U ∧ Y ⊆ V ∧
      U ≤ U0 ∧ V ≤ V0 ∧ (U : Set M) ∩ V ⊆ W := by
  have hn := hW.mem_nhdsSet.mpr hXY
  rw [hX.nhdsSet_inter_eq hY] at hn
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_inf_iff_superset.mp hn
  obtain ⟨U,hU,hXU,hUA⟩ := mem_nhdsSet_iff_exists.mp hA
  obtain ⟨V,hV,hYV,hVB⟩ := mem_nhdsSet_iff_exists.mp hB
  refine ⟨⟨U ∩ U0,hU.inter U0.isOpen⟩,⟨V ∩ V0,hV.inter V0.isOpen⟩,
    (fun _ hx => ⟨hXU hx,hX0 hx⟩),(fun _ hy => ⟨hYV hy,hY0 hy⟩),
    (fun _ hx => hx.2),(fun _ hy => hy.2),?_⟩
  intro x hx
  exact hAB ⟨hUA hx.1.1,hVB hx.2.1⟩

end LashofOverlapNeighborhoods
#print axioms LashofOverlapNeighborhoods.exists_pair
