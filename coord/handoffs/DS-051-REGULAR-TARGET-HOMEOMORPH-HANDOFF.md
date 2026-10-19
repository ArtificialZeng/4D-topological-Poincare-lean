# DS-051 COMPLETE — regular germs under an actual target homeomorphism

**Scope**: `research/git_deepseek/DS-051-regular-target-homeomorph/RegularTargetHomeomorph.lean`,
namespace `DS051RegularTargetHomeomorph`, with the packet's `environment.json`/`compile.py` and own
receipts.  Imports `RegularGermSSet` and `RegularFamilyOperations`; the producer
`LashofGoodPosition.postcompose` is used directly and not reproved; source side, open representative
domains and both topologies are untouched.

## Actual compiler result

```
python3 …/DS-051-regular-target-homeomorph/compile.py …/RegularTargetHomeomorph.lean RegularTargetHomeomorph
→ exit_code 0, source SHA256 577aeabec612acb435fd9c8108835d6f6af267ac62519889ff5ffc5e9c23a6f7
```

## Delivered terminals

```lean
noncomputable def targetFamily (e : Q ≃ₜ Q') (F : RegularFamily P M Q) : RegularFamily P M Q'
theorem targetFamily_eval : (targetFamily e F).eval z = e (F.eval z)

noncomputable def targetRepresentative (e) (f : Representative P M Q X) : Representative P M Q' X
@[simp] theorem targetRepresentative_domain : (targetRepresentative e f).domain = f.domain
theorem targetRepresentative_eval (z : P × f.domain) :
    (targetRepresentative e f).family.eval z = e (f.family.eval z)

theorem agreeNear_target (h : AgreeNear X f.family.eval g.family.eval) :
    AgreeNear X (targetRepresentative e f).family.eval (targetRepresentative e g).family.eval

noncomputable def targetGerm (e : Q ≃ₜ Q') (f : Germ P M Q X) : Germ P M Q' X
theorem targetGerm_germ : targetGerm e (germ f) = germ (targetRepresentative e f)
theorem targetGerm_reparam : targetGerm e (reparam f r) = reparam (targetGerm e f) r
theorem targetGerm_restrict : targetGerm e (restrict hXK f) = restrict hXK (targetGerm e f)
theorem targetGerm_symm : targetGerm e.symm (targetGerm e f) = f
theorem targetGerm_symm_apply : targetGerm e (targetGerm e.symm f) = f
theorem targetGerm_refl : targetGerm (Homeomorph.refl Q) f = f
```

(The `refl`/`symm` statements are stated with their Homeomorph arguments exactly as in the packet;
the two auxiliary domain lemmas `targetRepresentative_reparam_domain` and
`reparam_targetRepresentative_domain` are also included.)

## Axiom audit (`#print axioms`, same run)

All ten terminals: `[propext, Classical.choice, Quot.sound]` — no sorry/admit/sorryAx, no custom
axioms, no input hypotheses for the equalities.

## Proof method

* `targetFamily` is the thin adapter of `LashofGoodPosition.postcompose F e e.isLocalHomeomorph`
  (total parameter-preserving composition with `id_P × e`), whose evaluation is definitionally
  `e ∘ F.eval`.
* `targetRepresentative` keeps `domain := f.domain` and `contains := f.contains` definitionally
  (`rfl`), so the point-value formula needs no domain/chart cast.
* `agreeNear_target` keeps the very same common open neighbourhood `W` with its original source
  inclusions and composes the uniform equality with `e`.
* `targetGerm` is `Quotient.map` of the original germ setoid along the representative action and the
  proved relation compatibility; every algebraic law is reduced to a representative-level
  `AgreeNear` with the same open domain, closed by `Homeomorph.symm_apply_apply` /
  `apply_symm_apply` / `rfl` after the `reparam_eval` and `postcompose` reductions.

## Boundary

No simplicial natural transformation, category isomorphism, formal/model/source-chart/tangent-bundle/
fibration or comparison theorem; no evaluation function on arbitrary germs is introduced; no new
categorical isomorphism is assigned.  Codex owns the `formal_target_homeomorph` consumer and the
genuine differential square.  This proves the regular interface only — not S2, smoothing, DET or the
original four-dimensional topological Poincaré theorem.

## Attribution

`RegularFamily`, `AgreeNear`, `LashofGoodPosition.postcompose`: the cited pinned project modules,
imported unchanged.  `Representative`/`germ`/`reparam`/`restrict`: `RegularFamilyGerms` and
`LocalGermRestrictionLifting`, unchanged.  This task is the target action only.
