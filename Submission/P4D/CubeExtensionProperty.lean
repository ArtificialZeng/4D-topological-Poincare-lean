import Submission.P4D.Port436
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Sets.Opens

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap

namespace LashofCubeExtension

variable (E P : Type*) [TopologicalSpace E] [TopologicalSpace P]

/-- The explicit induction predicate for ambient extension at a distinguished
parameter. This definition alone makes no extension assertion. -/
def ExtensionProperty (p₀ : P) : Prop :=
  ∀ (Ω U : TopologicalSpace.Opens E) (hUΩ : U ≤ Ω)
    (f : C(P × U,E))
    (_hinj : ∀ p, Injective (fun x : U => f (p,x)))
    (_hvalues : ∀ p x, f (p,x) ∈ Ω)
    (_hzero : ∀ x : U, f (p₀,x) = x.val)
    (C : Set E), IsCompact C → C ⊆ U →
    ∃ S : Set Ω, IsCompact S ∧ ∃ R : P → Ω ≃ₜ Ω,
      Continuous (fun z : P × Ω => R z.1 z.2) ∧
      Continuous (fun z : P × Ω => (R z.1).symm z.2) ∧
      R p₀ = Homeomorph.refl Ω ∧
      (∀ p x, x ∉ S → R p x = x) ∧
      ∃ N : TopologicalSpace.Opens E, C ⊆ N ∧
        ∃ hNU : (N : Set E) ⊆ U, ∀ p (x : N),
          (R p ⟨x.val,hUΩ (hNU x.property)⟩).val =
            f (p,⟨x.val,hNU x.property⟩)

variable {E P}

/-- The zero-dimensional parameter case is the literal identity extension. -/
theorem extensionProperty_of_subsingleton [Subsingleton P] (p₀ : P) :
    ExtensionProperty E P p₀ := by
  intro Ω U hUΩ f _hi _hv hzero C _hC hCU
  refine ⟨∅,isCompact_empty,fun _ => Homeomorph.refl Ω,
    continuous_snd,continuous_snd,rfl,fun _ _ _ => rfl,U,hCU,le_rfl,?_⟩
  intro p x
  change x.val = f (p,x)
  rw [Subsingleton.elim p p₀]
  exact (hzero x).symm

/-- Transport actual ambient families through a genuine parameter
homeomorphism; the source neighborhood and compact support are unchanged. -/
theorem ExtensionProperty.transport {Q : Type*} [TopologicalSpace Q]
    {p₀ : P} (h : ExtensionProperty E P p₀) (e : P ≃ₜ Q) :
    ExtensionProperty E Q (e p₀) := by
  intro Ω U hUΩ f hi hv hzero C hC hCU
  let g : C(P × U,E) := ⟨fun z => f (e z.1,z.2),
    f.continuous.comp ((e.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  obtain ⟨S,hS,R,hR,hRi,hRzero,hRfix,N,hCN,hNU,hagree⟩ :=
    h Ω U hUΩ g (fun p => hi (e p)) (fun p => hv (e p)) hzero C hC hCU
  refine ⟨S,hS,fun q => R (e.symm q),
    hR.comp ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd),
    hRi.comp ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd),
    ?_,fun q => hRfix (e.symm q),N,hCN,hNU,?_⟩
  · simpa only [e.symm_apply_apply] using hRzero
  · intro q x
    simpa only [g,ContinuousMap.coe_mk,e.apply_symm_apply] using hagree (e.symm q) x

end LashofCubeExtension
