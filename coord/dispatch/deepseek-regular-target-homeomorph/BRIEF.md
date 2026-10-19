# DS-051 — regular germs under an actual target homeomorphism

Owner: existing DeepSeek Desktop, branch `agent/deepseek`.
Exclusive new scope:
`/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-051-regular-target-homeomorph/`.
Use module `RegularTargetHomeomorph.lean`, namespace `DS051RegularTargetHomeomorph`.
Status: prepared contract; root records and dispatches it. No new process,
model, worktree, permission change or public push is required.

## Consumer and exact boundary

Codex is implementing `formal_target_homeomorph`. It needs the actual regular
family/representative/germ map along `e : Q ≃ₜ Q'`, including a representative
point-value formula, to prove the genuine differential square. A separate
Codex packet owns simplicial natural transformations/category isomorphisms.
**Do not implement those or any formal, model, source-chart, tangent-bundle,
fibration, or new comparison theorem.** This task changes only the target of
existing regular families/germs; the source and the open representative domain
must remain literally the originals, and neither topology is replaced.

The mathematical input is elementary invariance of a total local
homeomorphism under postcomposition by `id_P × e`, and descent of a uniform
neighborhood equivalence relation. The regular-family and germ meanings are
those of Lashof's parameter-family/germ definitions (Aarhus pp.291–292), as
already fixed in the cited project definitions.

## Existing producer — do not reprove it

`LashofGoodPosition.postcompose` already supplies the actual family:

```lean
LashofGoodPosition.postcompose
  (F : LashofHandleContract.RegularFamily P M Q)
  (e : Q → Q') e.isLocalHomeomorph
```

Its output is `RegularFamily P M Q'`. Its regularity is obtained by composition
of the **total** parameter-preserving local homeomorphism with `id_P × e`.
This is stronger than separate slice regularity and requires no new premise.
Use it directly for a thin `targetFamily e F` adapter; do not recreate its
local-homeomorphism proof. This exact producer and its evaluation type have
passed this packet's actual type smoke.

The source-chart code found in the bounded deduplication read changes source
domains and is a different operation; do not extend or rewrite it. No existing
target action on the actual regular germ quotient was found in the relevant
family/germ/restriction sources read for this task.

## Precise operations and results

Import `RegularGermSSet` and `RegularFamilyOperations` (both tested). Use the
existing namespaces `LashofHandleContract`, `LashofRegularGerms`, and
`LashofLocalGermRestriction`; do not introduce a substitute `Germ` definition.
All spaces carry their existing `TopologicalSpace` instances. No compactness,
Hausdorffness, manifold, or Euclidean hypothesis is needed for this task.

1. `targetFamily (e : Q ≃ₜ Q') (F : RegularFamily P M Q) : RegularFamily P M Q'`
   is the thin adapter of existing `postcompose` above. Prove
   `targetFamily_eval (e) (F) (z : P × M)`:
   `(targetFamily e F).eval z = e (F.eval z)`.

2. `targetRepresentative (e : Q ≃ₜ Q') (f : Representative P M Q X) :
   Representative P M Q' X` keeps `domain := f.domain`, `contains := f.contains`
   and uses the target family on `f.family`. Require
   `targetRepresentative_domain : (targetRepresentative e f).domain = f.domain`.
   The domain should be definitionally unchanged, not merely homeomorphic.
   Provide `targetRepresentative_eval (e) (f) (z : P × f.domain)`:
   `(targetRepresentative e f).family.eval z = e (f.family.eval z)`.
   With the specified literal domain, this is a well-typed statement without
   chart/domain casts and is needed by the differential consumer.

3. Prove the actual uniform `AgreeNear` relation is respected on these
   representatives. Use the original common open neighborhood and its original
   source inclusions; compose its equality with `e`. This justifies a
   quotient map, without selecting or changing representatives.

4. `targetGerm (e : Q ≃ₜ Q') (f : Germ P M Q X) : Germ P M Q' X` is the induced
   map of the **original** quotient. Provide:

```lean
targetGerm_germ (e) (f : Representative P M Q X) :
  targetGerm e (germ f) = germ (targetRepresentative e f)

targetGerm_reparam (e) (f : Germ P M Q X) (r : C(P',P)) :
  targetGerm e (LashofRegularGerms.reparam f r) =
    LashofRegularGerms.reparam (targetGerm e f) r

targetGerm_restrict (e) (hXK : X ⊆ K) (f : Germ P M Q K) :
  targetGerm e (LashofLocalGermRestriction.restrict hXK f) =
    LashofLocalGermRestriction.restrict hXK (targetGerm e f)

targetGerm_symm (e) (f : Germ P M Q X) :
  targetGerm e.symm (targetGerm e f) = f

targetGerm_symm_apply (e) (f : Germ P M Q' X) :
  targetGerm e (targetGerm e.symm f) = f

targetGerm_refl (f : Germ P M Q X) :
  targetGerm (Homeomorph.refl Q) f = f
```

These are required actual equalities; do not take any of them as input
hypotheses. Representative-level naturality may be added as local support if
useful, but no new categorical isomorphism is assigned. The existing germ
setoid, reparameterization and restriction definitions give the exact intended
routes. Do not manufacture an evaluation function on arbitrary germs: only
representatives have the above literal point-value formula.

## Exact read-only source paths

- Actual `RegularFamily`, its total map and `AgreeNear`:
  `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/proper_flow_review/resume-003/LashofHandleContract.lean`
  (structure around lines 23–28; uniform relation around line 128).
- Existing total-regular postcomposition:
  `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/parallel_codex/lashof_good_position_gluing/RegularFamilyOperations.lean`
  (`LashofGoodPosition.postcompose`).
- Original representative, setoid, germ, and parameter map:
  `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/regular_family_germs/RegularFamilyGerms.lean`.
- Original spatial restriction and representative restriction:
  `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/handle_neighborhood_lifting/LocalGermRestrictionLifting.lean`
  (`restrictRepresentative`, `restrict`, `restrict_germ`, first 38 lines).
- Actual simplicial consumer definitions for reference only:
  `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/germ_simplicial/RegularGermSSet.lean`.

Read these bounded files, not the whole project. Their exact source hashes and
Git revisions are in `source-manifest.json`; inherited objects are already
available in the supplied environment.

## Compile, audit, deliver

Copy this packet's `environment.json` and `compile.py` to your new scope.
Write the actual module, then run:

```sh
python3 /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-051-regular-target-homeomorph/compile.py /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-051-regular-target-homeomorph/RegularTargetHomeomorph.lean RegularTargetHomeomorph
```

The official 4.35 environment is reused from Codex's
`three_equator_restriction_fibration`. Only DS051 `objects/` and `evidence/`
are build destinations. Do not rebuild producers or mutate inherited banks.
`TypeSmoke.lean` has actually compiled exit 0; its local signature variables
serve only to check proposed expressions and are **not mathematical proofs**.

Audit all new terminal declarations with `#print axioms`, allowing only
`propext`, `Classical.choice`, `Quot.sound`; no sorry/admit/custom axiom. Commit
source and compact evidence, then a separate handoff with the exact proof SHA
and these APIs. Root may consume the author-compiled result immediately; no
routine wait/review/status-only loop. This task supplies target naturality,
not the full smoothing or Freedman theorem.

## First delivery priority

The formal consumer is already compiled and waiting for the real germ/evaluation
interface. If useful, first commit the actual `targetFamily`, representative,
well-defined `targetGerm`, their evaluation/germ formulas and `targetGerm_reparam`
with successful compilation and axiom evidence. Send that SHA immediately, then
continue restriction/inverse/identity laws under this same exclusive contract
without waiting for a routine review. Mark the partial delivery accurately;
do not replace any missing laws by axioms or sorry.
