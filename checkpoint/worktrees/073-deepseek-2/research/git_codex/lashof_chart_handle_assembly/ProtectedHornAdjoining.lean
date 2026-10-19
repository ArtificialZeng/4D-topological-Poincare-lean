import ProtectedHandleAdjoining
import HornHandleTransport

/-! The actual parameter pair homeomorphism transfers the protected spatial
step to the WHOLE original horn. No spatial reparametrization is performed. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofHandleContract (RegularFamily Cube front AgreeNear)
open LashofSimplexHornPair

namespace LashofChartHandleAssembly

variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]

/-- The entire prescribed horn and the entire old family near D are retained,
and every original domain/value outside the actual carrier is unchanged. -/
def ProtectedHornAdjoiningOn (K X : Set M) : Prop :=
  ∀ (m : ℕ) (i : Fin (m+2)) (U T : TopologicalSpace.Opens M) (D : Set M),
    IsClosed D → D ⊆ U → X ⊆ D → K ∩ D ⊆ X → K ⊆ T →
    ∀ (f : RegularFamily (horn m i) M Q)
      (g : RegularFamily (Simplex m) U Q),
    (∀ (p : horn m i) (x : U), g.eval (p.val,x) = f.eval (p,x.val)) →
    ∃ (N W : TopologicalSpace.Opens M) (_hKN : K ⊆ N)
      (_hNT : closure (N : Set M) ⊆ T) (_hDW : D ⊆ W) (hWU : W ≤ U),
      (∀ x : M, x ∉ T → (x ∈ W ↔ x ∈ U)) ∧
      (∀ x : M, x ∉ T → (x ∈ N ⊔ W ↔ x ∈ U)) ∧
      ∃ F : RegularFamily (Simplex m) ↥(N ⊔ W) Q,
        (∀ (p : horn m i) (x : ↥(N ⊔ W)),
          F.eval (p.val,x) = f.eval (p,x.val)) ∧
        (∀ (p : Simplex m) (x : W),
          F.eval (p,⟨x.val,Or.inr x.property⟩) =
            g.eval (p,⟨x.val,hWU x.property⟩)) ∧
        AgreeNear D F.eval g.eval ∧
        (∀ (p : Simplex m) (x : M) (hxU : x ∈ U),
          x ∉ T → ∃ hxZ : x ∈ N ⊔ W,
            F.eval (p,⟨x,hxZ⟩) = g.eval (p,⟨x,hxU⟩))

/-- This is real parameter transport of the already produced spatial step.
In particular it does not assume a global horn filler. -/
theorem horn_of_cubical {K X : Set M}
    (hc : ProtectedAdjoiningOn (Q := Q) K X) :
    ProtectedHornAdjoiningOn (Q := Q) K X := by
  intro m i U T D hD hDU hXD hKD hKT f g hfront
  obtain ⟨e,hpair⟩ := exists_front_to_simplex_horn m i
  have hjmem (p : Cube m) : e (p,0) ∈ horn m i := by
    rw [← hpair]
    exact ⟨(p,0),⟨p,rfl⟩,rfl⟩
  let j : C(Cube m,horn m i) :=
    ⟨fun p => ⟨e (p,0),hjmem p⟩,
      (e.continuous.comp (front m).continuous).subtype_mk hjmem⟩
  have ht (z : horn m i) : (e.symm z.val).2 = 0 := by
    have hz : z.val ∈ e '' Set.range (front m) := by
      rw [hpair]
      exact z.property
    obtain ⟨v,⟨p,rfl⟩,he⟩ := hz
    have he' := congrArg e.symm he
    simpa [front] using (congrArg Prod.snd he').symm
  have hinv (z : horn m i) : e.symm z.val = ((e.symm z.val).1,0) :=
    Prod.ext rfl (ht z)
  have hj (z : horn m i) : j (e.symm z.val).1 = z := by
    apply Subtype.ext
    change e ((e.symm z.val).1,0) = z.val
    rw [← hinv z]
    exact e.apply_symm_apply z.val
  let fc := f.reparam j
  let gc := g.reparam ⟨e,e.continuous⟩
  have hfc : ∀ (p : Cube m) (x : U), gc.eval ((p,0),x) = fc.eval (p,x.val) := by
    intro p x
    exact hfront (j p) x
  obtain ⟨N,W,hKN,hNT,hDW,hWU,hWout,hZout,Hc,hHfront,hHw,hgerm,houtside⟩ :=
    hc m U T D hD hDU hXD hKD hKT fc gc hfc
  let H := Hc.reparam ⟨e.symm,e.symm.continuous⟩
  refine ⟨N,W,hKN,hNT,hDW,hWU,hWout,hZout,H,?_,?_,?_,?_⟩
  · intro z x
    change Hc.eval (e.symm z.val,x) = _
    rw [hinv z]
    simpa only [fc,RegularFamily.reparam_eval,hj] using hHfront (e.symm z.val).1 x
  · intro p x
    have h := hHw (e.symm p) x
    change Hc.eval (e.symm p,⟨x.val,Or.inr x.property⟩) =
      g.eval (e (e.symm p),⟨x.val,hWU x.property⟩) at h
    change Hc.eval (e.symm p,⟨x.val,Or.inr x.property⟩) = _
    simpa only [e.apply_symm_apply] using h
  · obtain ⟨O,hDO,hOZ,hOU,heq⟩ := hgerm
    refine ⟨O,hDO,hOZ,hOU,?_⟩
    intro p x
    have h := heq (e.symm p) x
    change Hc.eval (e.symm p,⟨x.val,hOZ x.property⟩) =
      g.eval (e (e.symm p),⟨x.val,hOU x.property⟩) at h
    change Hc.eval (e.symm p,⟨x.val,hOZ x.property⟩) = _
    simpa only [e.apply_symm_apply] using h
  · intro p x hxU hxT
    obtain ⟨hxZ,heq⟩ := houtside (e.symm p) x hxU hxT
    refine ⟨hxZ,?_⟩
    change Hc.eval (e.symm p,⟨x,hxZ⟩) = g.eval (e (e.symm p),⟨x,hxU⟩) at heq
    change Hc.eval (e.symm p,⟨x,hxZ⟩) = _
    simpa only [e.apply_symm_apply] using heq

theorem horn_index_zero (Q : Type*) [TopologicalSpace Q] :
    ProtectedHornAdjoiningOn (Q := Q) LashofZeroHandle.core LashofZeroHandle.attaching :=
  horn_of_cubical (index_zero Q)

theorem horn_index_one (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    ProtectedHornAdjoiningOn (Q := Q) LashofHandleContract.handleCore
      LashofHandleContract.attaching :=
  horn_of_cubical (index_one Q)

theorem horn_index_two (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    ProtectedHornAdjoiningOn (Q := Q) LashofTwoHandleGeometry.core
      LashofTwoHandleGeometry.attaching :=
  horn_of_cubical (index_two Q)

theorem horn_index_three (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    ProtectedHornAdjoiningOn (Q := Q) LashofThreeHandleGeometry.core
      LashofThreeHandleGeometry.attaching :=
  horn_of_cubical (index_three Q)

end LashofChartHandleAssembly
