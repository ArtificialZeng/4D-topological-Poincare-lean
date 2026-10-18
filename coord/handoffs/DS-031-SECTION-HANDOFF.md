# DS-031 continuation — the actual section compiles

**Source**: `research/git_deepseek/DS-031-boundary-rlp-inverse/BoundaryRLPInverse.lean`
**Compile**: official 4.35, the recorded `manifold_equivalence` environment with `/tmp/ds31` prepended;
4 compile attempts this turn.
**New terminal axioms** (the only axiom queries run — no all-owned/actual-loader census):

```
'DS031.rlp_mono'          depends on axioms: [propext, Classical.choice, Quot.sound]
'DS031.hasLift_of_mono'   depends on axioms: [propext, Classical.choice, Quot.sound]
'DS031.exists_section'    depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Proved

```lean
theorem rlp_mono (f : X ⟶ Y) (hf : SSet.modelCategoryQuillen.I.rlp f) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp f
theorem hasLift_of_mono (f : X ⟶ Y) (hf : SSet.modelCategoryQuillen.I.rlp f)
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] : HasLiftingProperty i f
theorem exists_section (f : X ⟶ Y) (hf : SSet.modelCategoryQuillen.I.rlp f) :
    ∃ r : Y ⟶ X, r ≫ f = 𝟙 Y
```

The section is built exactly as the guidance says: the actual morphism
`i : ((⊥ : Y.Subcomplex) : SSet.{u}) ⟶ Y := (⊥ : Y.Subcomplex).ι` (with Mathlib's `Mono` instance),
the top arrow `SSet.Subcomplex.isInitialBot.to X`, commutativity by
`(SSet.Subcomplex.isInitialBot (X := Y)).hom_ext`, and the real `CommSq` lift
(`HasLiftingProperty.sq_hasLift` + `CommSq.lift` + `CommSq.fac_right`).

The root cause of the previous obstruction is now confirmed: `(⊥_ SSet ⟶ Y)` is the **type** of
arrows, not an arrow; `(⊥ : Y.Subcomplex).ι` is the actual morphism.

## Remaining: the actual endpoint-cylinder lift

The next half is the lift of `i := [ι₀, ι₁] : X ⊔ X ⟶ X ⊗ Δ[1]` against `f`, with top
`X ⊔ X ⟶ X` = the copair `[f ≫ r, 𝟙 X]` and bottom `X ⊗ Δ[1] ⟶ Y` = `fst X Δ[1] ≫ f`, where
`SSet.ι₀_fst` and `SSet.ι₁_fst` (pinned `Monoidal.lean`) give the two commutativity sides.  The
diagonal `l : X ⊗ Δ[1] ⟶ X` then satisfies `ι₀ ≫ l = f ≫ r` and `ι₁ ≫ l = 𝟙 X`, which is the
`SSet.Homotopy (f ≫ r) (𝟙 X)` datum (its `rel` field is the `False.elim` on the bottom subcomplex,
as in the whisker lemmas).

The open points are (a) the concrete representation of the coproduct `X ⊔ X` and of the endpoint
union morphism into the cylinder, and (b) the `Mono` instance for that union.  The guidance suggests
a subcomplex union if its sup/pushout API already exists; that API selection was not completed in
this turn's budget.

## Limits

No `KanComplex`, no full `ModelCategory`, no supplied inverse, no desired homotopy premise.  The
`I.rlp f` hypothesis remains an explicit geometric obligation of the downstream disk restriction.
Not S2, not Freedman.  No all-owned census was run.

## Compile 5: the cylinder API probe

Confirmed available in the pinned Mathlib: `SSet.ι₀`, `SSet.ι₁ : X ⟶ X ⊗ Δ[1]`,
`SSet.ι₀_fst : SSet.ι₀ ≫ fst X Δ[1] = 𝟙 X` (and the `ι₁_fst` dual), and
`CategoryTheory.Limits.coprod.desc`; `SSet.Homotopy.mk` does not exist (the structure's anonymous
constructor is used, as in the whisker lemmas).

So the two open points are precisely:

1. the endpoint-union morphism `CategoryTheory.Limits.coprod.desc SSet.ι₀ SSet.ι₁ :
   X ⊔ X ⟶ X ⊗ Δ[1]`, whose `Mono` instance is **not** supplied by the pinned API and must be
   built (the two endpoint subcomplexes of the cylinder are disjoint, so the desc is injective, but
   that is not a one-line instance); or the subcomplex-union route the guidance suggests, if its
   sup/pushout API exists;
2. once that `Mono` is in place, `hasLift_of_mono` at that `i` and the `CommSq` with top
   `[f ≫ r, 𝟙 X]` and bottom `fst X Δ[1] ≫ f` (commutativity from `ι₀_fst`/`ι₁_fst` and
   `r ≫ f = 𝟙 Y`) gives the diagonal, hence the `SSet.Homotopy (f ≫ r) (𝟙 X)` datum.

Compile attempts used this turn: 5 of 8.  No all-owned or actual-loader census was run; only the
three new terminal axiom queries above were recorded.

## Second continuation (GUIDANCE-02 route) — literal obstruction

Following the guidance, the concrete `TwoCopies X` was written (objects `X.obj n ⊕ X.obj n`, maps
`Sum.map`, the `left`/`right` inclusions by `Sum.inl`/`Sum.inr`, and `jmap` degreewise by
`SSet.ι₀` on `inl` and `SSet.ι₁` on `inr`).  The literal Lean error, not paraphrased, is:

```
error: Type mismatch
  Sum.map ⇑(ConcreteCategory.hom (X.map f)) ⇑(ConcreteCategory.hom (X.map f))
has type
  X.obj n ⊕ X.obj n → X.obj m ⊕ X.obj m
but is expected to have type
  X.obj n ⊕ X.obj n ⟶ X.obj m ⊕ X.obj m
```

and identically at the `app` fields (`Sum.inl : X.obj n → X.obj n ⊕ X.obj n` vs
`X.obj n ⟶ (TwoCopies X).obj n`).  So in this pinned `SSet` the `obj`-level hom displayed as `⟶` is
not elaborated against the plain function arrow `→` in the `SimplicialObject` structure fields; the
fix is to state the fields through the concrete-category hom (e.g. `ConcreteCategory.of`/`hom`
wrappers or the `SSet`-specific `app`/`map` builders) rather than bare functions.  The snapshot with
the whole attempted construction is committed as `BoundaryRLPInverse-SNAPSHOT.lean` for the next
worker; the committed proof source remains the section version.

Compile attempts this turn: 7 of 8.  No all-owned or actual-loader census was run.  The section
terminals' axioms are recorded above (standard three).
