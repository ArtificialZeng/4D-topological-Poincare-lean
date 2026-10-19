# DS-036 handoff — relative cylinder lift (bounded attempt, measured)

**Source**: `research/git_deepseek/DS-036-relative-cylinder/RelativeCylinderLift.lean`
(namespace `DS036`).
**Measured UTC window**: started 2026-10-19T03:34:29Z; compiles at
03:34:52–03:34:52Z, 03:35:07–03:35:08Z, 03:35:12Z, 03:35:14Z, 03:35:16–03:35:18Z, 03:35:26–03:35:27Z
(6 compile attempts, each 1–10 s; ~58 s of measured compile time inside the 30-minute bound).
**Budget**: 6 of 24 compiles used; the **30-minute bound was not exhausted** and is not claimed to be.
**Environment**: the ac11fad2 recorded official435 LEAN_PATH (`/tmp/ds36` prefixed for own objects),
its `tool` path, cwd for the compile either the worktree root or `/tmp/ds36`.

## What is delivered

The exact contract's statement is written verbatim in `RelativeCylinderLift.lean`:

```lean
theorem exists_relative_cylinder_lift
    (A : X.Subcomplex) (p : Y ⟶ Z) [Fibration p]
    (f : A ⟶ Y) (u : X ⟶ Y) (g : X ⟶ Z) (hu : u ≫ p = g)
    (H : SSet.Homotopy f (A.ι ≫ u))
    (hH : H.h ≫ p = SemiCartesianMonoidalCategory.fst (A : SSet.{u}) Δ[1] ≫ A.ι ≫ g) :
    ∃ v : X ⟶ Y, A.ι ≫ v = f ∧ v ≫ p = g ∧
      ∃ Ht : SSet.Homotopy v u,
        (A.ι ▷ (Δ[1] : SSet)) ≫ Ht.h = H.h ∧
        Ht.h ≫ p = SemiCartesianMonoidalCategory.fst X Δ[1] ≫ g
```

It is a **skeleton** (the body is `sorry`): the exact statement, hypotheses and conclusions from the
packet, with no supplied lift, no desired RLP and no new Kan assumption.  **No proof is claimed.**

## Precise diagnostics (the two statement-level blockers)

1. `[Fibration p]` fails to elaborate in the statement context with

   ```
   error: Application type mismatch: the argument Y has type SSet
   ```

   The pinned declaration is
   `@Fibration : {C : Type u_2} → [Category C] → {X Y : C} → (X ⟶ Y) → [CategoryWithFibrations C] → Prop`,
   and the `CategoryWithFibrations SSet` instance in `CategoryWithFibrations.lean` is a **scoped**
   instance (`scoped instance : CategoryWithFibrations SSet.{u}`), so the binder needs that scope
   opened (e.g. `open scoped` the module's scope, or a local `letI`/`haveI` of that instance)
   before `[Fibration p]` can elaborate.  This is a pure scope/instance-placement issue.
2. `SemiCartesianMonoidalCategory.fst` is only in scope through the `Monoidal`/`Homotopy` import
   set (as it is used in DS032's compiled `reflHomotopy`); the probe in a narrower import context
   reported it unknown, confirming the import set matters for the statement's spelling.

## Mathematical route (unchanged, from the packet)

Glue `H` on `A × Δ[1]` to `u` on `X × {1}` (they agree on `A × {1}` by `H.h₁`); their projection is
the constant-base cylinder of `g` by `hH` and `hu`; the inclusion
`(A × Δ[1]) ∪ (X × {1}) → X × Δ[1]` is anodyne (mono × endpoint-horn pushout-product, pinned
`anodyneExtensions_unionProd_ι`/`anodyneExtensions_pushoutObjObjι`); lift against `p` via
`fibration_pullbackObjObjπ`; evaluate the lifted cylinder at 0 and 1 and keep its equation on all of
`A × Δ[1]`.  The remaining work is the general-subcomplex version of the union (the pinned
`unionProd` API is stated for standard simplices `Λ[m+1,l]`/`∂Δ[n]`) plus the glue map's
construction and the endpoint extraction.

## Limits

No DS035/DS033/L5/PointAmbient/Theorem C redo, no Codex source edit, no geometry-to-simplicial
bridge (separate gap), no S2/disk-equivalence/smoothing claim.  The old 256-round Goal, accounts,
model and permissions were untouched; no overlapping worker was launched.  No library rebuild or
hash census.
