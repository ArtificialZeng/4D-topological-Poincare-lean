import InstantPushClopenLocus

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.RetainedClosedComponents
universe u v
variable {X : Type u} [TopologicalSpace X]

/-- Keep exactly the points in A whose actual ambient A-component is noncompact. -/
def retained (A : Set X) : Set X :=
  {x | x∈A ∧ ¬IsCompact (connectedComponentIn A x)}

theorem retained_subset (A : Set X) : retained A⊆A := fun _ hx=>hx.1

/-- Retention is saturated by the original components. No instant push or
local-connectedness hypothesis is needed for this statement. -/
theorem component_subset_retained {A : Set X} {x : X} (hx : x∈retained A) :
    connectedComponentIn A x⊆retained A := by
  intro y hy
  refine ⟨connectedComponentIn_subset A x hy,?_⟩
  rw [←connectedComponentIn_eq hy]
  exact hx.2

/-- At every retained point, the retained-set component is literally the SAME
old A-component. This is independent of any instant push or local topology. -/
theorem component_after_retaining {A : Set X} {x : X} (hx : x∈retained A) :
    connectedComponentIn (retained A) x=connectedComponentIn A x := by
  apply Subset.antisymm
  · exact connectedComponentIn_mono x (retained_subset A)
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx.1) (component_subset_retained hx)

variable [LocallyConnectedSpace X] {A B : Set X}
variable (hA : IsClosed A) (hB : IsOpen B) (hBA : B⊆A)
  (H : C(unitInterval × A,A))
  (h0 : ∀z : A,H (0,z)=z)
  (hpos : ∀s : unitInterval,0<(s:ℝ)→∀z : A,(H (s,z):X)∈B)
include hA hB hBA H h0 hpos

/-- The actual retained locus is clopen in A, by taking the complement of
DS116's proved compact-component locus. A itself is not assumed locally connected. -/
theorem isClopen_preimage_retained :
    IsClopen ((Subtype.val : A→X) ⁻¹' retained A) := by
  have hc := (InstantPushClopenLocus.isClopen_compact_component_locus_of_instant_push
    hA hB hBA H h0 hpos).compl
  convert hc using 1
  ext z
  simp [retained]

/-- The retained union is closed in the original ambient space, not just in A. -/
theorem isClosed_retained : IsClosed (retained A) := by
  have hc := (isClopen_preimage_retained hA hB hBA H h0 hpos).1
  have hi := hA.isClosedMap_subtype_val _ hc
  have he : (Subtype.val : A→X) '' ((Subtype.val : A→X) ⁻¹' retained A)=retained A := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hx
      exact ⟨⟨x,hx.1⟩,hx,rfl⟩
  rwa [he] at hi

/-- In the actual open region B, retention is locally open even in X:
retained A intersect B is open. No local connectedness of A is inferred. -/
theorem isOpen_retained_inter : IsOpen (retained A∩B) := by
  let f : B→A := fun z=>⟨z,hBA z.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hp : IsOpen ((Subtype.val : B→X) ⁻¹' retained A) :=
    (isClopen_preimage_retained hA hB hBA H h0 hpos).2.preimage hf
  have hi := hB.isOpenMap_subtype_val _ hp
  have he : (Subtype.val : B→X) '' ((Subtype.val : B→X) ⁻¹' retained A)=retained A∩B := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz,z.property⟩
    · intro hx
      exact ⟨⟨x,hx.2⟩,hx.1,rfl⟩
  rwa [he] at hi

/-- Deleting the compact components creates no frontier in B: every retained
frontier point lies on the original boundary region A minus B. -/
theorem frontier_retained_subset : frontier (retained A)⊆A\B := by
  have hc := isClosed_retained hA hB hBA H h0 hpos
  have ho := isOpen_retained_inter hA hB hBA H h0 hpos
  intro x hx
  have hxr : x∈retained A := hc.frontier_subset hx
  refine ⟨hxr.1,?_⟩
  intro hxB
  exact hx.2 (interior_maximal inter_subset_left ho ⟨hxr,hxB⟩)

/-- Any actual continuous map from a level subset (or another space) into A
pulls retention back to a clopen set. The map is ordinary geometric input,
not a clopen or component certificate. -/
theorem isClopen_retained_preimage {Y : Type v} [TopologicalSpace Y] (f : C(Y,A)) :
    IsClopen {y : Y | (f y:X)∈retained A} :=
  (isClopen_preimage_retained hA hB hBA H h0 hpos).preimage f.continuous

end Poincare4D.RetainedClosedComponents
