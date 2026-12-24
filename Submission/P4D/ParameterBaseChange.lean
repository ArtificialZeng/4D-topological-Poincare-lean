import Submission.P4D.Port436
import Submission.P4D.RegularFamilyOperations
import Mathlib.Topology.Constructions.SumProd

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap

namespace LashofRegularTimePasting

variable {P P' M Q : Type*} [TopologicalSpace P] [TopologicalSpace P']
  [TopologicalSpace M] [TopologicalSpace Q]

/-- Openness of a parameter-preserving map survives actual continuous base change. -/
theorem isOpenMap_parameterPullback {f : P × M → Q}
    (hf : IsOpenMap (fun z : P × M => (z.1, f z))) (r : C(P', P)) :
    IsOpenMap (fun z : P' × M => (z.1, f (r z.1, z.2))) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨p,x⟩, hx, rfl⟩
  obtain ⟨V,W,hV,hW,hp,hxW,hsub⟩ := isOpen_prod_iff.mp hU p x hx
  let a : P' × Q → P × Q := fun z => (r z.1,z.2)
  have ha : Continuous a := (r.continuous.comp continuous_fst).prodMk continuous_snd
  let O : Set (P' × Q) := (V ×ˢ univ) ∩ a ⁻¹' ((fun z : P × M => (z.1,f z)) '' (univ ×ˢ W))
  have hO : IsOpen O := (hV.prod isOpen_univ).inter
    ((hf _ (isOpen_univ.prod hW)).preimage ha)
  apply Filter.mem_of_superset (hO.mem_nhds ?_) ?_
  · exact ⟨⟨hp,mem_univ _⟩,⟨(r p,x),⟨mem_univ _,hxW⟩,rfl⟩⟩
  · rintro ⟨q,y⟩ ⟨hq,⟨⟨p',x'⟩,hx',he⟩⟩
    have hp' : p' = r q := congrArg Prod.fst he
    subst p'
    refine ⟨(q,x'),hsub ⟨hq.1,hx'.2⟩,?_⟩
    exact Prod.ext rfl (congrArg (fun z : P × Q => z.2) he)

/-- Local injectivity and openness are both produced from the original regular
TOTAL map. No regularity of a mere jointly continuous family is assumed. -/
theorem localHomeomorph_parameterPullback {f : P × M → Q}
    (hf : IsLocalHomeomorph (fun z : P × M => (z.1,f z))) (r : C(P',P)) :
    IsLocalHomeomorph (fun z : P' × M => (z.1,f (r z.1,z.2))) := by
  have hc : Continuous (fun z : P' × M => (z.1,f (r z.1,z.2))) :=
    continuous_fst.prodMk (hf.continuous.snd.comp
      ((r.continuous.comp continuous_fst).prodMk continuous_snd))
  have ho := isOpenMap_parameterPullback hf.isOpenMap r
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  rintro ⟨p,x⟩
  obtain ⟨S,hS,hx,hSi⟩ := hf.isLocallyInjective (r p,x)
  let a : P' × M → P × M := fun z => (r z.1,z.2)
  have ha : Continuous a := (r.continuous.comp continuous_fst).prodMk continuous_snd
  let T : Set (P' × M) := a ⁻¹' S
  have hT : IsOpen T := hS.preimage ha
  refine ⟨T,hT.mem_nhds hx,.of_continuous_injective_isOpenMap
    (hc.comp continuous_subtype_val) ?_ (ho.comp hT.isOpenMap_subtype_val)⟩
  intro u v he
  have hp : u.val.1 = v.val.1 := congrArg (fun z : P' × Q => z.1) he
  have hs : a u.val = a v.val := hSi u.property v.property
    (Prod.ext (congrArg r hp) (congrArg (fun z : P' × Q => z.2) he))
  exact Subtype.ext (Prod.ext hp (congrArg (fun z : P × M => z.2) hs))

end LashofRegularTimePasting

namespace LashofHandleContract.RegularFamily

variable {P P' M Q : Type*} [TopologicalSpace P] [TopologicalSpace P']
  [TopologicalSpace M] [TopologicalSpace Q]

/-- Arbitrary continuous parameter pullback retains actual total regularity. -/
def reparam (f : LashofHandleContract.RegularFamily P M Q) (r : C(P',P)) :
    LashofHandleContract.RegularFamily P' M Q where
  eval := f.along r
  regular := LashofRegularTimePasting.localHomeomorph_parameterPullback f.regular r

@[simp] theorem reparam_eval (f : LashofHandleContract.RegularFamily P M Q)
    (r : C(P',P)) (p : P') (x : M) : (f.reparam r).eval (p,x) = f.eval (r p,x) := rfl

/-- A whole time slice is itself regular on P×M; this is stronger than taking
individual spatial fibers and follows from the actual base-change producer. -/
def atTime (f : LashofHandleContract.RegularFamily (P × unitInterval) M Q)
    (t : unitInterval) : LashofHandleContract.RegularFamily P M Q :=
  f.reparam ⟨fun p => (p,t),continuous_id.prodMk continuous_const⟩

@[simp] theorem atTime_eval
    (f : LashofHandleContract.RegularFamily (P × unitInterval) M Q)
    (t : unitInterval) (p : P) (x : M) : (f.atTime t).eval (p,x) = f.eval ((p,t),x) := rfl

end LashofHandleContract.RegularFamily
