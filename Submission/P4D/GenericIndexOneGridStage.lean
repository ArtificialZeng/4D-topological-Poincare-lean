import Submission.P4D.Port436
import Submission.P4D.GridProcessing
import Submission.P4D.GenericIndexOneIncomingExtension
import Submission.P4D.GenericIndexOneFiniteCharts
import Submission.P4D.FiniteParameterFamilyPasting

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Function Poincare4D LashofHandleContract LashofCubicalGrid
open LashofHandleContract (RegularFamily Cube AgreeNear front)
open LashofFiniteGridAssembly
open LashofCubicalIncoming LashofGenericIndexOneFiniteCharts LashofSourceTransport
open scoped ContinuousMap

namespace LashofGenericIndexOneGridAssembly

variable {Q : Type*} [TopologicalSpace Q]

/-- An actual already constructed partial family. This is an induction output,
not an additional hypothesis of the final model extension theorem. -/
structure Stage {k N : ℕ}
    (g : RegularFamily (Cube k × unitInterval) collar Q)
    (f : RegularFamily (Cube k) expanded Q) (s : Finset (GridIndex k N)) where
  D : TopologicalSpace.Opens Euclidean4
  core_subset : handleCore ⊆ D
  expanded_subset : D ≤ expanded
  family : RegularFamily (processed s) D Q
  original_front : ∀ (p : Cube k) (x : D),
    family.eval (⟨(p,0),front_mem_processed s p⟩,x) =
      f.eval (p,⟨x.val,expanded_subset x.property⟩)
  A : TopologicalSpace.Opens Euclidean4
  attaching_subset : attaching ⊆ A
  germ_source : A ≤ D
  germ_collar : A ≤ collar
  original_germ : ∀ (u : processed s) (x : A),
    family.eval (u,⟨x.val,germ_source x.property⟩) =
      g.eval (u.val,⟨x.val,germ_collar x.property⟩)

theorem exists_initial_stage {k N : ℕ}
    (g : RegularFamily (Cube k × unitInterval) collar Q)
    (f : RegularFamily (Cube k) expanded Q)
    (A : TopologicalSpace.Opens Euclidean4) (hXA : attaching ⊆ A)
    (hAE : A ≤ expanded) (hAC : A ≤ collar)
    (hfront : ∀ (p : Cube k) (x : A),
      f.eval (p,⟨x.val,hAE x.property⟩) = g.eval ((p,0),⟨x.val,hAC x.property⟩)) :
    Nonempty (Stage (N := N) g f ∅) := by
  let b : C(processed (∅ : Finset (GridIndex k N)),Cube k) :=
    ⟨fun u => u.val.1,continuous_subtype_val.fst⟩
  refine ⟨{
    D := expanded
    core_subset := core_subset_expanded
    expanded_subset := le_rfl
    family := f.reparam b
    original_front := fun _ _ => rfl
    A := A
    attaching_subset := hXA
    germ_source := hAE
    germ_collar := hAC
    original_germ := ?_ }⟩
  intro u x
  have hu : u.val ∈ range (front k) := by
    simpa only [processed_empty] using u.property
  obtain ⟨p,hp⟩ := hu
  change f.eval (u.val.1,⟨x.val,hAE x.property⟩) =
    g.eval (u.val,⟨x.val,hAC x.property⟩)
  rw [←hp]
  exact hfront p x

/-- One actual closed cell is attached to the exact previously processed prefix.
The incoming extension and closed-parameter regular pasting are both constructed. -/
theorem exists_insert_stage {k N : ℕ} (hN : 0 < N)
    (g : RegularFamily (Cube k × unitInterval) collar Q)
    (f : RegularFamily (Cube k) expanded Q)
    (s : Finset (GridIndex k N)) (a : GridIndex k N)
    (hprev : ∀ b, b ∈ s ↔ Earlier b a)
    (c : FixedChart g)
    (hc : parameterCell a ⊆ c.V) (st : Stage g f s) :
    Nonempty (Stage g f (insert a s)) := by
  classical
  let q := parameterCellHomeomorph hN a
  have hprevS : processed s = range (front k) ∪
      {u | ∃ b : GridIndex k N, Earlier b a ∧ u ∈ parameterCell b} := by
    ext u
    simp only [processed,mem_union,mem_iUnion,mem_ofPred_eq]
    simp_rw [hprev]
    aesop
  have hinc (u : lowerFaces (incomingIndices a)) : (q u.val).val ∈ processed s := by
    rw [hprevS]
    exact (parameterCellHomeomorph_incoming hN a u.val).mpr u.property
  let b : C(lowerFaces (incomingIndices a),processed s) :=
    ⟨fun u => ⟨(q u.val).val,hinc u⟩,
      (continuous_subtype_val.comp (q.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  let ac : C(Cube k × unitInterval,c.V) :=
    ⟨fun u => ⟨(q u).val,hc (q u).property⟩,
      (continuous_subtype_val.comp q.continuous).subtype_mk _⟩
  let fi : RegularFamily (lowerFaces (incomingIndices a)) st.D Q :=
    st.family.reparam b
  have hmatch (u : lowerFaces (incomingIndices a)) (x : st.A) :
      fi.eval (u,⟨x.val,st.germ_source x.property⟩) =
        g.eval ((ac u.val).val,⟨x.val,st.germ_collar x.property⟩) :=
    st.original_germ (b u) x
  obtain ⟨D,hMD,hDst,H,hHi,hHgerm⟩ :=
    LashofGenericIndexOneChartIncoming.exists_fixed_chart_incoming_extension
      g c.V c.tau c.tau_isLocalHomeomorph c.R c.continuous_forward c.continuous_inverse
      c.L (fun x hx => c.window_subset (attaching_subset_window hx)) c.source_subset
      c.tau_factorization k (incomingIndices a) ac st.D st.A st.core_subset
      st.expanded_subset st.attaching_subset st.germ_source st.germ_collar fi hmatch
  let Hc : RegularFamily (parameterCell a) D Q :=
    H.reparam ⟨q.symm,q.symm.continuous⟩
  obtain ⟨B,hXB,hBD,hBC,hB⟩ := hHgerm
  have hHc (u : parameterCell a) (x : B) :
      Hc.eval (u,⟨x.val,hBD x.property⟩) =
        g.eval (u.val,⟨x.val,hBC x.property⟩) := by
    have hh := hB (q.symm u) x
    change H.eval (q.symm u,⟨x.val,hBD x.property⟩) =
      g.eval ((q (q.symm u)).val,⟨x.val,hBC x.property⟩) at hh
    change H.eval (q.symm u,⟨x.val,hBD x.property⟩) =
      g.eval (u.val,⟨x.val,hBC x.property⟩)
    simpa only [q.apply_symm_apply] using hh
  let Z := processed (insert a s)
  let S : Set Z := {u | u.val ∈ processed s}
  let T : Set Z := {u | u.val ∈ parameterCell a}
  have hS : IsClosed S := (isClosed_processed s).preimage continuous_subtype_val
  have hT : IsClosed T := (isClosed_parameterCell a).preimage continuous_subtype_val
  have hcover (u : Z) : u ∈ S ∨ u ∈ T := by
    have hu := u.property
    change u.val ∈ processed (insert a s) at hu
    rw [processed_insert] at hu
    exact hu
  let gs := pullOpen (Homeomorph.refl Euclidean4) D st.D hDst st.family
  let rS : C(S,processed s) :=
    ⟨fun u => ⟨u.val.val,u.property⟩,continuous_subtype_val.subtype_val.subtype_mk _⟩
  let rT : C(T,parameterCell a) :=
    ⟨fun u => ⟨u.val.val,u.property⟩,continuous_subtype_val.subtype_val.subtype_mk _⟩
  let fs := gs.reparam rS
  let ft := Hc.reparam rT
  have hseam (u : Z) (hs : u ∈ S) (ht : u ∈ T) (x : D) :
      fs.eval (⟨u,hs⟩,x) = ft.eval (⟨u,ht⟩,x) := by
    let z : parameterCell a := ⟨u.val,ht⟩
    have hq : (q (q.symm z)).val = u.val := congrArg Subtype.val (q.apply_symm_apply z)
    have hui : q.symm z ∈ lowerFaces (incomingIndices a) := by
      apply (parameterCellHomeomorph_incoming hN a (q.symm z)).mp
      rw [hq,←hprevS]
      exact hs
    have he := hHi ⟨q.symm z,hui⟩ x
    have hb : b ⟨q.symm z,hui⟩ = ⟨u.val,hs⟩ := Subtype.ext hq
    change st.family.eval (⟨u.val,hs⟩,⟨x.val,hDst x.property⟩) = H.eval (q.symm z,x)
    simpa only [fi,RegularFamily.reparam_eval,hb] using he.symm
  obtain ⟨F,hFS,hFT⟩ := LashofFiniteParameterPasting.exists_paste_pair
    S T hS hT hcover fs ft hseam
  refine ⟨{
    D := D
    core_subset := hMD
    expanded_subset := hDst.trans st.expanded_subset
    family := F
    original_front := ?_
    A := st.A ⊓ B
    attaching_subset := fun x hx => ⟨st.attaching_subset hx,hXB hx⟩
    germ_source := fun x hx => hBD hx.2
    germ_collar := fun x hx => hBC hx.2
    original_germ := ?_ }⟩
  · intro p x
    let u : Z := ⟨(p,0),front_mem_processed (insert a s) p⟩
    exact (hFS ⟨u,front_mem_processed s p⟩ x).trans
      (st.original_front p ⟨x.val,hDst x.property⟩)
  · intro u x
    rcases hcover u with hs|ht
    · exact (hFS ⟨u,hs⟩ ⟨x.val,hBD x.property.2⟩).trans
        (st.original_germ ⟨u.val,hs⟩ ⟨x.val,x.property.1⟩)
    · exact (hFT ⟨u,ht⟩ ⟨x.val,hBD x.property.2⟩).trans
        (hHc ⟨u.val,ht⟩ ⟨x.val,x.property.2⟩)

end LashofGenericIndexOneGridAssembly
