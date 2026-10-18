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
