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
