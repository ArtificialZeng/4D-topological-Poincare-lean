# DS-030 handoff — actual simplicial homotopy equivalence under an isomorphism square

**Source**: `research/git_deepseek/DS-030-sset-iso-transport/SSetIsoHomotopyTransport.lean`
**Receipt**: `DS-030-SSETISO` (8 declarations, `AUTHOR_KERNEL_PASS_PENDING_PEER`, standard three
axioms, no sorry)
**Environment**: `coord/handoffs/DS-030-environment.json` (the Codex `kan_homotopy_join` objects plus
the recorded `manifold_equivalence` environment).

## What is proved

```lean
def whiskerRight (H : SSet.Homotopy f g) (b : Y ⟶ Z) : SSet.Homotopy (f ≫ b) (g ≫ b)
def transportHomotopyA (a : A ≅ A') (H : SSet.Homotopy f g) :
    SSet.Homotopy (a.hom ≫ f ≫ a.inv) (a.hom ≫ g ≫ a.inv)
def transportHomotopyB (b : B ≅ B') (H : SSet.Homotopy f g) :
    SSet.Homotopy (b.hom ≫ f ≫ b.inv) (b.hom ≫ g ≫ b.inv)

theorem exists_transport (a : A ≅ A') (b : B ≅ B') (d : A ⟶ B) (d' : A' ⟶ B')
    (hsq : d ≫ b.hom = a.hom ≫ d') (r' : B' ⟶ A')
    (H0 : SSet.Homotopy (d' ≫ r') (𝟙 A')) (H1 : SSet.Homotopy (r' ≫ d') (𝟙 B')) :
    ∃ r : B ⟶ A, Nonempty (SSet.Homotopy (d ≫ r) (𝟙 A)) ∧
      Nonempty (SSet.Homotopy (r ≫ d) (𝟙 B))

theorem nonempty_transport … (H0 : Nonempty (SSet.Homotopy (d' ≫ r') (𝟙 A')))
    (H1 : Nonempty (SSet.Homotopy (r' ≫ d') (𝟙 B'))) : …
```

The inverse map is exactly `r := b.hom ≫ r' ≫ a.inv`, as required.  The two triangles are
`d ≫ r = a.hom ≫ (d' ≫ r') ≫ a.inv` (using `hsq`) and
`r ≫ d = b.hom ≫ (r' ≫ d') ≫ b.inv` (using `hsq` plus `a.inv ≫ d = d' ≫ b.inv`), and the
homotopies are the whiskered transports `transportHomotopyA a H0` / `transportHomotopyB b H1`
composed with the identifications `𝟙 A = a.hom ≫ 𝟙 A' ≫ a.inv` and
`𝟙 B = b.hom ≫ 𝟙 B' ≫ b.inv`.

## Assumptions (exact)

No `KanComplex`, no new inverse maps, no source/target path data, and no desired transferred
conclusion is assumed; the only inputs are the two isomorphisms, the commuting square and the two
actual interval homotopies.  The right-whisker helper was not in the named API and is proved here
(`whiskerRight`); the left whisker is reused from `LashofKanHomotopyJoin.whiskerLeft`.

## Consumer and limits

Consumer: transporting the proved Euclidean point differential equivalence to arbitrary manifold
source points through Codex's chart isomorphisms and the differential square.  This abstract lemma
alone is **not** S2 and no original-theorem claim follows.  No acceptance claimed.

## Compile record

Six compile attempts were used (bounded as instructed): the module, five elaborations of the
whisker and triangle proofs, and the final terminal axiom audit — all in the recorded environment,
official Lean 4.35, standard three axioms.
