import Submission.P4D.Port436
import Mathlib.Topology.IsLocalHomeomorph

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! A genuine parameter-preserving total local homeomorphism has local
homeomorphism fibers. Joint continuity alone is not used as regularity. -/

open Set Topology Function

variable {P M N : Type*} [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace N]

/-- Openness of a parameter-preserving total map implies openness of every
fiber. The parameter singleton need not be open. -/
theorem IsOpenMap.fiber_of_prod {f : P × M → N}
    (hf : IsOpenMap (fun z : P × M => (z.1,f z))) (p : P) :
    IsOpenMap (fun x => f (p,x)) := by
  intro S hS
  have he : (fun x => f (p,x)) '' S =
      (fun y => (p,y)) ⁻¹' ((fun z : P × M => (z.1,f z)) '' (univ ×ˢ S)) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(p,x),⟨mem_univ _,hx⟩,rfl⟩
    · rintro ⟨⟨q,x⟩,hx,hy⟩
      have hqp : q = p := congrArg Prod.fst hy
      subst q
      exact ⟨x,hx.2,congrArg Prod.snd hy⟩
  rw [he]
  exact (hf _ (isOpen_univ.prod hS)).preimage (continuous_const.prodMk continuous_id)

/-- Actual local homeomorphism of a fiber follows from the original regular
total map, without a Hausdorff or manifold hypothesis on the parameter. -/
theorem IsLocalHomeomorph.fiber_of_prod {f : P × M → N}
    (hf : IsLocalHomeomorph (fun z : P × M => (z.1,f z))) (p : P) :
    IsLocalHomeomorph (fun x => f (p,x)) := by
  have hc : Continuous (fun x => f (p,x)) :=
    hf.continuous.snd.comp (continuous_const.prodMk continuous_id)
  have ho : IsOpenMap (fun x => f (p,x)) := hf.isOpenMap.fiber_of_prod p
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  obtain ⟨S,hS,hx,hSi⟩ := hf.isLocallyInjective (p,x)
  let T : Set M := (fun y => (p,y)) ⁻¹' S
  have hT : IsOpen T := hS.preimage (continuous_const.prodMk continuous_id)
  refine ⟨T,hT.mem_nhds hx,.of_continuous_injective_isOpenMap
    (hc.comp continuous_subtype_val) ?_ (ho.comp hT.isOpenMap_subtype_val)⟩
  intro a b hab
  exact Subtype.ext (congrArg Prod.snd (hSi a.property b.property (Prod.ext rfl hab)))
