import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Sets.Opens

/-! A compact new core can be separated from a closed previously protected
core, retaining a genuine open overlap on which the two original maps agree. -/
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LashofChartHandleAssembly

variable {M : Type*} [TopologicalSpace M] [RegularSpace M]

/-- The old source is trimmed only in the new carrier. The two resulting OPEN
sources overlap inside the prescribed genuine agreement neighborhood. -/
theorem exists_protected_spatial_pair {K D : Set M}
    (U T O : TopologicalSpace.Opens M)
    (hK : IsCompact K) (hD : IsClosed D) (hDU : D ⊆ U)
    (hKT : K ⊆ T) (hKD : K ∩ D ⊆ O) :
    ∃ N W : TopologicalSpace.Opens M,
      K ⊆ N ∧ closure (N : Set M) ⊆ T ∧ D ⊆ W ∧ W ≤ U ∧
      N ⊓ W ≤ O ∧
      (∀ x : M, x ∉ T → (x ∈ W ↔ x ∈ U)) ∧
      (∀ x : M, x ∉ T → (x ∈ N ⊔ W ↔ x ∈ U)) := by
  let A : Set M := (T : Set M) \ (D \ (O : Set M))
  have hA : IsOpen A := T.isOpen.sdiff (hD.sdiff O.isOpen)
  have hKA : K ⊆ A := by
    intro x hx
    exact ⟨hKT hx, fun hbad => hbad.2 (hKD ⟨hx,hbad.1⟩)⟩
  obtain ⟨N,hNo,hKN,hNA⟩ :=
    hK.exists_isOpen_closure_subset (hA.mem_nhdsSet.mpr hKA)
  let NN : TopologicalSpace.Opens M := ⟨N,hNo⟩
  have hNT : closure N ⊆ T := fun _ hx => (hNA hx).1
  let W : TopologicalSpace.Opens M :=
    ⟨(U : Set M) \ (closure N \ (O : Set M)),
      U.isOpen.sdiff (isClosed_closure.sdiff O.isOpen)⟩
  have hDW : D ⊆ W := by
    intro x hx
    refine ⟨hDU hx,?_⟩
    rintro ⟨hN,hO⟩
    exact (hNA hN).2 ⟨hx,hO⟩
  have hWU : W ≤ U := fun _ hx => hx.1
  have hNW : NN ⊓ W ≤ O := by
    intro x hx
    by_contra hO
    exact hx.2.2 ⟨subset_closure hx.1,hO⟩
  have hWout : ∀ x : M, x ∉ T → (x ∈ W ↔ x ∈ U) := by
    intro x hx
    refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
    exact fun hbad => hx (hNT hbad.1)
  refine ⟨NN,W,hKN,hNT,hDW,hWU,hNW,hWout,?_⟩
  intro x hx
  change (x ∈ N ∪ (W : Set M) ↔ x ∈ U)
  refine ⟨?_,fun h => Or.inr ((hWout x hx).mpr h)⟩
  rintro (hN | hW)
  · exact False.elim (hx (hNT (subset_closure hN)))
  · exact hWU hW

end LashofChartHandleAssembly
