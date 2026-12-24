import Submission.P4D.Port436
import Submission.P4D.SimplexHornPair
import Submission.P4D.ParameterBaseChange

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Lashof p313: actual simplex-horn transport of relative regular-family
lifting. The geometric pair homeomorphism is constructed by the imported
producer; the remaining cubical extension premise is explicit. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open LashofHandleContract (RegularFamily Cube front AgreeNear)
open LashofSimplexHornPair
open scoped ContinuousMap

namespace LashofHornHandleTransport

/-- Whole horn and same original attaching germ are preserved under the actual
parameter pair homeomorphism. All regularity is total-family regularity. -/
theorem exists_horn_extension
    {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
    (m : ℕ) (i : Fin (m+2))
    (E U : TopologicalSpace.Opens M) (K X : Set M)
    (hlift : ∀ (f : RegularFamily (Cube m) E Q)
      (g : RegularFamily (Cube m × unitInterval) U Q),
      AgreeNear X f.eval (g.along (front m)) →
      ∃ (N : TopologicalSpace.Opens M) (_hKN : K ⊆ N)
        (hNE : N ≤ E) (F : RegularFamily (Cube m × unitInterval) N Q),
        (∀ (p : Cube m) (x : N), F.eval ((p,0),x) =
          f.eval (p,⟨x.val,hNE x.property⟩)) ∧ AgreeNear X F.eval g.eval)
    (f : RegularFamily (horn m i) E Q)
    (g : RegularFamily (Simplex m) U Q)
    (hfg : AgreeNear X f.eval
      (g.along ⟨Subtype.val,continuous_subtype_val⟩)) :
    ∃ (N : TopologicalSpace.Opens M) (_hKN : K ⊆ N)
      (hNE : N ≤ E) (F : RegularFamily (Simplex m) N Q),
      (∀ (z : horn m i) (x : N), F.eval (z.val,x) =
        f.eval (z,⟨x.val,hNE x.property⟩)) ∧ AgreeNear X F.eval g.eval := by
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
  have hfront : AgreeNear X fc.eval (gc.along (front m)) := by
    obtain ⟨A,hXA,hAE,hAU,he⟩ := hfg
    refine ⟨A,hXA,hAE,hAU,?_⟩
    intro p x
    exact he (j p) x
  obtain ⟨N,hKN,hNE,Fc,hFc,hgc⟩ := hlift fc gc hfront
  let F := Fc.reparam ⟨e.symm,e.symm.continuous⟩
  refine ⟨N,hKN,hNE,F,?_,?_⟩
  · intro z x
    change Fc.eval (e.symm z.val,x) = _
    rw [hinv z]
    simpa only [fc,RegularFamily.reparam_eval,hj] using hFc (e.symm z.val).1 x
  · obtain ⟨A,hXA,hAN,hAU,he⟩ := hgc
    refine ⟨A,hXA,hAN,hAU,?_⟩
    intro s x
    have h := he (e.symm s) x
    change Fc.eval (e.symm s,⟨x.val,hAN x.property⟩) =
      g.eval (e (e.symm s),⟨x.val,hAU x.property⟩) at h
    change Fc.eval (e.symm s,⟨x.val,hAN x.property⟩) =
      g.eval (s,⟨x.val,hAU x.property⟩)
    simpa only [Homeomorph.apply_symm_apply] using h

end LashofHornHandleTransport
