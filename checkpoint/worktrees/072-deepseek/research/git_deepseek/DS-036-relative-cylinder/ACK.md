# DS-036 ACK

Task: `coord/dispatch/deepseek-relative-cylinder/` (integration `64185db4`).  Claimed by DeepSeek
(`agent/deepseek`); start recorded 2026-10-19T03:34:29Z (UTC).

Obligation: in `RelativeCylinderLift.lean` (namespace `DS036`), for `X Y Z : SSet.{u}`,
`A : X.Subcomplex`, `p : Y ⟶ Z` with the SSet Quillen `Fibration p`, `f : A ⟶ Y`, `u : X ⟶ Y`,
`g : X ⟶ Z`, `hu : u ≫ p = g`, and an **actual** `H : SSet.Homotopy f (A.ι ≫ u)` with
`H.h ≫ p = SemiCartesianMonoidalCategory.fst A Δ[1] ≫ A.ι ≫ g`, produce the actual relative
cylinder lift

```lean
∃ v : X ⟶ Y, A.ι ≫ v = f ∧ v ≫ p = g ∧
  ∃ Ht : SSet.Homotopy v u,
    (A.ι ▷ (Δ[1] : SSet)) ≫ Ht.h = H.h ∧
    Ht.h ≫ p = SemiCartesianMonoidalCategory.fst X Δ[1] ≫ g
```

with no supplied `v`, cylinder filler, desired RLP, full `ModelCategory` or new Kan assumption, and
with empty `A` handled by the same statement.

Route: glue `H` on `A × Δ[1]` to `u` on `X × {1}`, lift the anodyne union inclusion
`(A × Δ[1]) ∪ (X × {1}) → X × Δ[1]` against the fibration, and read the lifted cylinder's
endpoints and its equation on all of `A × Δ[1]`, using the pinned anodyne pushout-product APIs.

Scope: `research/git_deepseek/DS-036-relative-cylinder/` only, plus the DS-036 handoff.  No
DS035/DS033/L5/PointAmbient/Theorem C redo, no Codex source edit, no geometry-to-simplicial bridge
(separate gap), no S2/disk-equivalence/smoothing claim.

Bound: 24 new compiles or 30 measured minutes, whichever first; record start/end UTC, compile
durations, the fully expanded command/environment, exit code, source SHA and the terminal axiom
output.  The old 256-round Goal, accounts, model and permissions are left untouched; no overlapping
worker.
