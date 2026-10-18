# DS-027 progress

## Proved and compiling (receipt `DS-027-PART1`, 5 declarations, standard three axioms)

`IsotopyPullback.lean`:

```lean
theorem domain_invariance (hCU : C ⊆ F.domain) (hKC : K ⊆ C)
    (hC : ∀ t, Ht t '' C = C) (hfix : ∀ t x, x ∉ K → Ht t x = x) :
    ∀ (t : unitInterval) (x : M), x ∈ F.domain → Ht t x ∈ F.domain

def Jmap ... : C((P × unitInterval) × F.domain, P × F.domain)
```

The domain statement is the packet's key simplification: inside `C` use `hC`/`hCU`, outside `K` use
`hfix`, and `K ⊆ C` covers the rest — so **the common spatial domain is exactly `F.domain`**, with no
new premise and no compact-parameter tube lemma.  `Jmap` moves only the spatial point
(`((p,t),x) ↦ (p, Ht t x)`).

## Plus (receipt `DS-027-TOTALMAP`, 5 declarations, standard three axioms)

`TotalMap.lean`:

```lean
def Lmap ... : C(FamilyTotal (P × unitInterval) M F.domain, FamilyTotal P M F.domain)
-- value: (((p, Ht t x), (Ht t x, Ht t y)), rfl)
```

the total-space map moving **both** physical tangent coordinates, with its continuity proved
componentwise (`z.val.1.1.1`, `z.val.1.1.2`, `z.val.1.2.val`, `z.val.2.2`).

## Remaining

* ~~the section and projection formulas for `Lmap`~~ **DONE** as `Lmap_section` and `Lmap_projection` (receipt `DS-027-FORMULAS`, commit with this note);
* `G : FormalRepresentative (P×I) M Q X` with `domain = U`, `contains = F.contains`,
  `base = F.base.comp Jmap`, `map = {source := L ⁻¹' F.map.source, toFun := F.map.toFun ∘ L, …}` and
  all eight `BundleMapRepresentative` fields (open source, section membership, continuityOn,
  `map_section`, `projection_eq`, and `fibre_injective` via `F.map.fibre_injective` followed by
  `(Ht t).injective`);
* the endpoint conclusions: `UniformlyAgree (G.reparam atZero) F` and the germ equality, then the
  relative `UniformlyAgree (restrictRepresentative hAX G) ((restrictRepresentative hAX F).reparam
  forgetTime)` on the single spatial `U ⊓ O`;
* the actual DS026 instantiation with `C = (derivedNeighborhoodCell R s).space`,
  `A = lowerTrace R s`, retaining the endpoint shell inclusion.

No geometric premise beyond the packet's inputs is used; the response no longer claims any
task-unrelated review or estate work.

## `G` construction state (round 199)

`Gdef` (scratch) is written with `domain := F.domain`, `contains := F.contains`,
`base := F.base.comp Jmap`, and the map fields: `source := Lmap ⁻¹' F.map.source`,
`open_source`, `section_mem_source` (via `Lmap_section`), `toFun := F.map.toFun ∘ Lmap`,
`continuousOn_toFun`, `map_section` (via `Lmap_section`), `projection_eq` (via `Lmap_projection`).

The only residual is `fibre_injective`: the proof needs `Lmap_injective_on_fibre` (proved in the
same file) fed by F's own fibre injectivity at `Jmap b`.  The probe `Probe9` confirms that
`F.map.fibre_injective` has exactly the expected type `∀ b : P × F.domain, InjOn F.map.toFun
(F.map.source ∩ FamilyBundle.projection ⁻¹' {b})`, so the field is the right lemma; the call's
subgoal order is what remains to be fixed.  No mathematical content is missing.

## CORE COMPLETE (receipt `DS-027-CORE`, 6 declarations, standard three axioms)

`GBundle.lean` + `Representative.lean`:

```lean
def Gbundle … : BundleMapRepresentative (FamilyBundle (P × I) M F.domain)
    (tangentMicrobundle (E := E) (M := Q)) (F.base.comp (Jmap …))
  -- all eight fields, including fibre_injective

def Gdef … : FormalRepresentative (E := E) (P × unitInterval) M Q X
  -- domain = F.domain, contains = F.contains, base = F.base.comp Jmap, map = Gbundle

theorem Gdef_source_eq … : (Gdef …).map.source = (Lmap …) ⁻¹' F.map.source
theorem Gdef_toFun_eq … : (Gdef …).map.toFun z = F.map.toFun (Lmap … z)
theorem Gdef_domain … : domain = F.domain ∧ contains = F.contains
```

The elaboration obstacle is **resolved**: the field proof uses the `intro`-style from Codex's
`RebaseRepresentative` together with the explicit `show`-typed fibre membership, and
`Lmap_injective_on_fibre` is stated in the same file.

## Remaining

* time-zero: **DONE** — `UniformlyAgree F ((Gdef …).reparam atZero)` is proved (receipt
  `DS-027-ZEROAGREE`, 2 declarations) together with
  `Lmap_parameterTotal_atZero : Lmap (parameterTotal atZero z) = z`, which is the key identity.
  The germ equality `germ ((Gdef …).reparam atZero) = germ F` is **also DONE** (receipt
  `DS-027-GERM0`) via `germ_eq_iff` and the symmetry of `UniformlyAgree`.  The packet's
  orientation is the same statement;
* relative: **DONE** — `Gdef_relative_agree` (receipt `DS-027-RELATIVE`, 3 declarations) proves
  `UniformlyAgree (restrictRepresentative hAX (Gdef …)) ((restrictRepresentative hAX F).reparam
  forgetTime)` with the single spatial witness `U ⊓ O` and the open source `S` (both coordinates in
  `O` and membership in the pulled-back actual sources).  The tools are drafted: `Lmap_eq_of_mem_open` (the total-space map is
  the identity when both physical coordinates lie in the fixed open set `O`) and `forgetTime :
  C(P × I, P)`.  The remaining clause comparison needs
  `parameterTotal forgetTime F.domain z = Lmap … z` on the `O`-region (both have the same spatial
  base and fibre point there, `parameterTotal` keeps the fibre point by construction); that
  identity, the open witness `S` (both coordinates in `O` and in the two pulled-back sources) and
  the `totalInclusion` bookkeeping are the remaining steps.  The identity is now stated correctly as
  `Lmap_eq_parameterTotal : Lmap … z = parameterTotal forgetTime F.domain z` (both are P-totals):
  the values are `((p, Ht t x), (Ht t x, Ht t y))` versus `((p, x), (m, y))` with `m = x` from the
  pullback property, so on the `O`-region the equality is `hfixO` plus `rebasePoint_val`.  The
  remaining work was the dependent rewrite; it is now **DONE**: `Lmap_eq_parameterTotal` is proved
  (receipt `DS-027-OPENREGION`, 3 declarations), with the pair equality built before the subtype
  packaging.  The earlier note below describes the pre-fix state.  The relative agreement's draft
  (`RelativeAgree`, scratch) now has the witness `W = F.domain ⊓ O` and the explicit open set
  `S = {both coordinates in O} ∩ totalInclusion ⁻¹' Gdef.map.source`; the three residuals are
  elaboration-only: (a) `Continuous.isOpen_preimage` needs the set supplied through
  `IsOpen.preimage` rather than the ambiguous `_`; (b) the section-membership uses the
  `(F.domain ⊓ O)`-bundle's section, so the base map must be composed with the inclusion before
  `Jmap`; (c) the value clause must unfold the **reparametrised** source
  (`((restrict F).reparam forgetTime).map.source`) — the mathematical content of all three is
  already the proved `Lmap_eq_parameterTotal`.  Round 211 fixed (b) (the section membership now
  uses `totalInclusion_section` and `baseInclusion (P := P × I)`) ; after the fixes two residuals
  remain: (a) the `IsOpen` proof of `S` (a `TopologicalSpace` metavariable in the intersection
  chain — the fix is to state `S` by `Set.preimage` and use `isOpen_iInter`-free explicit
  intersections), and (c) the value clause, where after unfolding the reparam's `toFun` with
  `reparam_apply` the two sides are `F.map.toFun (Lmap …)` and `F.map.toFun (parameterTotal …)`
  and the rewrite needs the argument coerced to the same `F.domain` total (the error is a type
  mismatch between the two `FamilyTotal` spellings, not a mathematical one).  Round 212 progress:
  the `TopologicalSpace` metavariable was `totalInclusion`'s implicit parameter (fixed by
  `(P := P × I)`), `S` is now an explicit intersection of four preimages, and the remaining
  residual is only the **membership bookkeeping** for that intersection (the `show … ∈ S` goal is
  the nested `And` of the four preimages, so the section and clause bullets need
  `Set.mem_inter_iff`-unfolding before `refine`).  The remaining work (`rw [hx']` fails because the coordinate occurs in the
  subtype proof), for which the standard fix is to build the equality by `Subtype.ext` and prove
  the pair equality with the `O`-values substituted **before** the `Subtype` packaging (e.g. via
  `Prod.ext` on the raw pairs and `dif`-free rewriting), not by rewriting inside the packed term;
* the actual DS026 instantiation retaining the endpoint shell inclusion.

## Historical: concrete obstacle reached (round 200)

The construction is written end to end except `BundleMapRepresentative.fibre_injective` for the
pulled-back map.  The mathematical content is complete: `Lmap_injective_on_fibre` (proved) gives
injectivity of the total-space map on one fixed fibre of the pullback projection, and F's own
`fibre_injective` supplies the injectivity of `F.map.toFun` on the corresponding F-fibre at
`Jmap b`.

The obstacle is **elaboration only**: in the `fibre_injective` field the typeclass-free projections
of the *pulled-back* microbundle (`FamilyBundle (P × I) M U`) are not pinned by the structure
literal, so `F.map.fibre_injective b` is elaborated with `b` expected at the *tangent* base `M`
rather than at `P × U`.  A standalone `Gbundle` definition with the return type spelling out the two
microbundles (`Gmap2.lean`, scratch) hits the same elaboration, so the issue is in how the field's
implicit `ξ`/`η`/`f` are inferred from the field notation, not in the structure's design.  The probe
`Probe9` shows that with the expected type stated as
`∀ b : P × F.domain, InjOn F.map.toFun (F.map.source ∩ (FamilyBundle ...).projection ⁻¹' {b})`
the very same term `F.map.fibre_injective` is accepted; the remaining work is to force that
expected type at the field, e.g. by stating the field through an explicit `@BundleMapRepresentative.
fibre_injective` application with all six arguments, or by defining the bundle map through an
`Equiv`-free `mk` with explicit `ξ η f` binders before the fields.

Per the task text ("完成该终端或遇到具体首个障碍就 Git handoff"), this is handed off with the
obstacle recorded; every other field and both formula lemmas are proved and audited.
