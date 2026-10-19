import Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.LashofHandleContract

/-!
# Canonical regular-family parameter pullback (RECOVERY-PULLBACK)

Lashof, Aarhus 1970, printed pp.310--311 (regular families). The base-change
lemma is elementary topology. The two total-map lemmas below are ported, with
attribution, from the Codex file
`research/parallel_codex/regular_family_time_pasting/ParameterBaseChange.lean`
(`LashofRegularTimePasting.isOpenMap_parameterPullback`,
`localHomeomorph_parameterPullback`); here they are restated against the
canonical `LashofHandleContract`, not the provisional flat modules.

No injectivity, openness or manifold assumption is made on `r` or the spaces.
This is not a proof of Lashof B, smoothing, DET, Casson standardness or Poincare.
-/

noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap

namespace LashofCanonicalParameterPullback

variable {P P' M Q : Type*} [TopologicalSpace P] [TopologicalSpace P']
  [TopologicalSpace M] [TopologicalSpace Q]

/-- Openness of a parameter-preserving map survives arbitrary continuous base change. -/
theorem isOpenMap_total_pullback {f : P × M → Q}
    (hf : IsOpenMap (fun z : P × M => (z.1, f z))) (r : C(P', P)) :
    IsOpenMap (fun z : P' × M => (z.1, f (r z.1, z.2))) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨p, x⟩, hx, rfl⟩
  obtain ⟨V, W, hV, hW, hp, hxW, hsub⟩ := isOpen_prod_iff.mp hU p x hx
  let a : P' × Q → P × Q := fun z => (r z.1, z.2)
  have ha : Continuous a := (r.continuous.comp continuous_fst).prodMk continuous_snd
  let O : Set (P' × Q) := (V ×ˢ univ) ∩ a ⁻¹' ((fun z : P × M => (z.1, f z)) '' (univ ×ˢ W))
  have hO : IsOpen O := (hV.prod isOpen_univ).inter
    ((hf _ (isOpen_univ.prod hW)).preimage ha)
  apply Filter.mem_of_superset (hO.mem_nhds ?_) ?_
  · exact ⟨⟨hp, mem_univ _⟩, ⟨(r p, x), ⟨mem_univ _, hxW⟩, rfl⟩⟩
  · rintro ⟨q, y⟩ ⟨hq, ⟨⟨p', x'⟩, hx', he⟩⟩
    have hp' : p' = r q := congrArg Prod.fst he
    subst p'
    refine ⟨(q, x'), hsub ⟨hq.1, hx'.2⟩, ?_⟩
    exact Prod.ext rfl (congrArg (fun z : P × Q => z.2) he)

/-- Local injectivity and openness both come from the original regular TOTAL map;
no regularity of a merely jointly continuous family is assumed. -/
theorem isLocalHomeomorph_total_pullback {f : P × M → Q}
    (hf : IsLocalHomeomorph (fun z : P × M => (z.1, f z))) (r : C(P', P)) :
    IsLocalHomeomorph (fun z : P' × M => (z.1, f (r z.1, z.2))) := by
  have hc : Continuous (fun z : P' × M => (z.1, f (r z.1, z.2))) :=
    continuous_fst.prodMk (hf.continuous.snd.comp
      ((r.continuous.comp continuous_fst).prodMk continuous_snd))
  have ho := isOpenMap_total_pullback hf.isOpenMap r
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  rintro ⟨p, x⟩
  obtain ⟨S, hS, hx, hSi⟩ := hf.isLocallyInjective (r p, x)
  let a : P' × M → P × M := fun z => (r z.1, z.2)
  have ha : Continuous a := (r.continuous.comp continuous_fst).prodMk continuous_snd
  let T : Set (P' × M) := a ⁻¹' S
  have hT : IsOpen T := hS.preimage ha
  refine ⟨T, hT.mem_nhds hx, .of_continuous_injective_isOpenMap
    (hc.comp continuous_subtype_val) ?_ (ho.comp hT.isOpenMap_subtype_val)⟩
  intro u v he
  have hp : u.val.1 = v.val.1 := congrArg (fun z : P' × Q => z.1) he
  have hs : a u.val = a v.val := hSi u.property v.property
    (Prod.ext (congrArg r hp) (congrArg (fun z : P' × Q => z.2) he))
  exact Subtype.ext (Prod.ext hp (congrArg (fun z : P × M => z.2) hs))

/-- Canonical pullback of a regular family along an arbitrary continuous parameter map.
Its evaluation is definitionally `f.along r`. -/
def pullback (f : LashofHandleContract.RegularFamily P M Q) (r : C(P', P)) :
    LashofHandleContract.RegularFamily P' M Q where
  eval := f.along r
  regular := isLocalHomeomorph_total_pullback f.regular r

theorem pullback_eval_eq_along (f : LashofHandleContract.RegularFamily P M Q)
    (r : C(P', P)) : (pullback f r).eval = f.along r := rfl

@[simp] theorem pullback_eval
    (f : LashofHandleContract.RegularFamily P M Q) (r : C(P', P)) (p : P') (x : M) :
    (pullback f r).eval (p, x) = f.eval (r p, x) := rfl

-- For arbitrary spaces E and Q, the SAME common open attaching germ is retained.
theorem agreeNear_pullback
    {P P' E Q : Type*} [TopologicalSpace P] [TopologicalSpace P']
    [TopologicalSpace E] [TopologicalSpace Q]
    {A : Set E} {U V : TopologicalSpace.Opens E}
    (f : LashofHandleContract.RegularFamily P U Q)
    (g : LashofHandleContract.RegularFamily P V Q)
    (hfg : LashofHandleContract.AgreeNear A f.eval g.eval) (r : C(P', P)) :
    LashofHandleContract.AgreeNear A (pullback f r).eval (pullback g r).eval := by
  obtain ⟨W, hAW, hWU, hWV, he⟩ := hfg
  exact ⟨W, hAW, hWU, hWV, fun p x => he (r p) x⟩

/-! Nonvacuity witnesses: identity parameter maps and identity regular families. -/

theorem pullback_id_eval (f : LashofHandleContract.RegularFamily P M Q) (z : P × M) :
    (pullback f (ContinuousMap.id P)).eval z = f.eval z := rfl

theorem pullback_identity_eval (r : C(P', P)) (p : P') (x : M) :
    (pullback (LashofHandleContract.RegularFamily.identity P M) r).eval (p, x) = x := rfl

end LashofCanonicalParameterPullback
