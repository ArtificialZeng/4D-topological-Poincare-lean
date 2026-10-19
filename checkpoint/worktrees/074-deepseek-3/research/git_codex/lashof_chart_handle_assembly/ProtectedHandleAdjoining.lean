import ProtectedSpatialSeparation
import NeighborhoodHandleLifting
import RegularFamilyUnion

/-! Actual one-handle adjoining on the SAME physical source. The local regular
family is produced by the proven handle lift, then pasted to the original
family on a constructed open neighborhood of the old protected core. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open LashofHandleContract (RegularFamily Cube front AgreeNear)
open LashofNeighborhoodLiftTransport

namespace LashofChartHandleAssembly

variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]

/-- Exact spatial one-step conclusion, including literal domain and value
preservation outside the current carrier. This is an output specification;
the four physical terminals below actually produce its family. -/
def ProtectedAdjoiningOn (K X : Set M) : Prop :=
  ∀ (k : ℕ) (U T : TopologicalSpace.Opens M) (D : Set M),
    IsClosed D → D ⊆ U → X ⊆ D → K ∩ D ⊆ X → K ⊆ T →
    ∀ (f : RegularFamily (Cube k) M Q)
      (g : RegularFamily (Cube k × unitInterval) U Q),
    (∀ (p : Cube k) (x : U), g.eval ((p,0),x) = f.eval (p,x.val)) →
    ∃ (N W : TopologicalSpace.Opens M) (_hKN : K ⊆ N)
      (_hNT : closure (N : Set M) ⊆ T) (_hDW : D ⊆ W) (hWU : W ≤ U),
      (∀ x : M, x ∉ T → (x ∈ W ↔ x ∈ U)) ∧
      (∀ x : M, x ∉ T → (x ∈ N ⊔ W ↔ x ∈ U)) ∧
      ∃ F : RegularFamily (Cube k × unitInterval) ↥(N ⊔ W) Q,
        (∀ (p : Cube k) (x : ↥(N ⊔ W)),
          F.eval ((p,0),x) = f.eval (p,x.val)) ∧
        (∀ (p : Cube k × unitInterval) (x : W),
          F.eval (p,⟨x.val,Or.inr x.property⟩) =
            g.eval (p,⟨x.val,hWU x.property⟩)) ∧
        AgreeNear D F.eval g.eval ∧
        (∀ (p : Cube k × unitInterval) (x : M) (hxU : x ∈ U),
          x ∉ T → ∃ hxZ : x ∈ N ⊔ W,
            F.eval (p,⟨x,hxZ⟩) = g.eval (p,⟨x,hxU⟩))

/-- Compact-core separation and the actual local lift supply a genuine
spatial extension, retaining every old value on a neighborhood of D. -/
theorem protected_adjoining [RegularSpace M] {K X : Set M}
    (hK : IsCompact K) (hlift : NeighborhoodLiftOn M Q K X) :
    ProtectedAdjoiningOn (Q := Q) K X := by
  intro k U T D hD hDU hXD hKD hKT f g hfront
  let ftop := f.restrict ⊤
  have hfg : AgreeNear X ftop.eval (g.along (front k)) := by
    refine ⟨U,hXD.trans hDU,le_top,le_rfl,?_⟩
    intro p x
    exact (hfront p x).symm
  obtain ⟨L,hKL,_hLtop,F,hFfront,hgerm⟩ :=
    hlift ⊤ (subset_univ _) k U ftop g hfg
  obtain ⟨O,hXO,hOL,hOU,heq⟩ := hgerm
  have hKLT : K ⊆ L ⊓ T := fun _ hx => ⟨hKL hx,hKT hx⟩
  have hKDO : K ∩ D ⊆ O := fun _ hx => hXO (hKD hx)
  obtain ⟨N,W,hKN,hNLT,hDW,hWU,hNW,hWout,hZoutLT⟩ :=
    exists_protected_spatial_pair U (L ⊓ T) O hK hD hDU hKLT hKDO
  have hNL : N ≤ L := fun _ hx => (hNLT (subset_closure hx)).1
  have hNT : closure (N : Set M) ⊆ T := fun _ hx => (hNLT hx).2
  let Fn := LashofSpatialPasting.restrictOpen F hNL
  let Gw := LashofSpatialPasting.restrictOpen g hWU
  have hjoin : ∀ (p : Cube k × unitInterval) (x : M) (hxN : x ∈ N)
      (hxW : x ∈ W), Fn.eval (p,⟨x,hxN⟩) = Gw.eval (p,⟨x,hxW⟩) := by
    intro p x hxN hxW
    exact heq p ⟨x,hNW ⟨hxN,hxW⟩⟩
  obtain ⟨H,hHn,hHw⟩ := LashofSpatialPasting.exists_glue_union N W Fn Gw hjoin
  have hWoutT : ∀ x : M, x ∉ T → (x ∈ W ↔ x ∈ U) := by
    intro x hx
    exact hWout x (fun h => hx h.2)
  have hZoutT : ∀ x : M, x ∉ T → (x ∈ N ⊔ W ↔ x ∈ U) := by
    intro x hx
    exact hZoutLT x (fun h => hx h.2)
  refine ⟨N,W,hKN,hNT,hDW,hWU,hWoutT,hZoutT,H,?_,?_,?_,?_⟩
  · intro p x
    rcases x.property with hx | hx
    · exact (hHn (p,0) ⟨x.val,hx⟩).trans (hFfront p ⟨x.val,hNL hx⟩)
    · exact (hHw (p,0) ⟨x.val,hx⟩).trans (hfront p ⟨x.val,hWU hx⟩)
  · exact hHw
  · exact ⟨W,hDW,le_sup_right,hWU,hHw⟩
  · intro p x hxU hxT
    have hxW := (hWoutT x hxT).mpr hxU
    exact ⟨Or.inr hxW,hHw p ⟨x,hxW⟩⟩

private theorem compact_zero_core : IsCompact LashofZeroHandle.core := by
  have heq : LashofZeroHandle.core =
      Metric.closedBall (0 : LashofZeroHandle.Space) 1 := by
    ext x
    simp [LashofZeroHandle.core,Prod.norm_def]
  rw [heq]
  exact isCompact_closedBall _ _

private theorem compact_one_core : IsCompact LashofHandleContract.handleCore := by
  rw [← LashofPhysicalCoreCompression.one_core]
  exact LashofPhysicalCoreCompression.oneCoordinates.isCompact_preimage.mpr
    (isCompact_closedBall _ _)

/-- Genuine index-zero physical adjoining; its attaching set is empty by the
actual zero-dimensional side model. -/
theorem index_zero (Q : Type*) [TopologicalSpace Q] :
    ProtectedAdjoiningOn (Q := Q) LashofZeroHandle.core LashofZeroHandle.attaching :=
  protected_adjoining compact_zero_core (LashofNeighborhoodHandles.index_zero Q)

/-- The actual original p1 Euclidean4 model, with arbitrary Hausdorff target. -/
theorem index_one (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    ProtectedAdjoiningOn (Q := Q) LashofHandleContract.handleCore
      LashofHandleContract.attaching :=
  protected_adjoining compact_one_core (LashofNeighborhoodHandles.index_one Q)

/-- The actual Euclidean2 × Euclidean2 physical handle, without replacing its
spheres by coordinate cube boundaries. -/
theorem index_two (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    ProtectedAdjoiningOn (Q := Q) LashofTwoHandleGeometry.core
      LashofTwoHandleGeometry.attaching :=
  protected_adjoining LashofTwoHandleGeometry.isCompact_core
    (LashofNeighborhoodHandles.index_two Q)

/-- The literal Euclidean3 × Euclidean1 physical handle. -/
theorem index_three (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    ProtectedAdjoiningOn (Q := Q) LashofThreeHandleGeometry.core
      LashofThreeHandleGeometry.attaching :=
  protected_adjoining LashofThreeHandleGeometry.isCompact_core
    (LashofNeighborhoodHandles.index_three Q)

end LashofChartHandleAssembly
