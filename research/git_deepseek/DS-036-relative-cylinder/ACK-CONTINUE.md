# DS-036 ACK — guided continuation

Acknowledged `coord/dispatch/deepseek-relative-cylinder/CONTINUE.md` (integration `fb27660c`).
Start recorded 2026-10-19T04:17:40Z (UTC).

Adopted facts: `e7817fe2` stays UNPROVED (skeleton, not a candidate); the actual first error is the
missing coercion `(f : (A : SSet.{u}) ⟶ Y)`; `ContractProbe.lean` is the full statement (no sorry);
`CylinderAPIStarter.lean`'s two general-subcomplex helpers (`exists_union_lift` and the anodyne union
with endpoint horn) compile with the standard three axioms; `SSet.anodyneExtensions_unionProd_ι` is
the general (non-standard-simplex) API.

Plan (same exclusive DS036 scope, no new worker): `B := SSet.horn 1 1`, glue `fst X B ≫ u` and
`H.h` through `SSet.Subcomplex.unionProd.isPushout A B`, build the commuting square over
`fst X Δ[1] ≫ g` by pushout `hom_ext` with `hH`/`hu`, apply `exists_union_lift`, evaluate at 0 and 1
for `v`/`u`, and keep the whole `A ⊗ Δ[1]` restriction.  No supplied lift/RLP/ModelCategory/Kan; empty
`A` stays in the same statement; geometry-to-simplicial conversion remains separate.

Bounds: at most 18 additional compiles or 30 measured active minutes; raw per-command receipts are
persisted (no guessed totals).  Old 256-round Goal, accounts, model and permissions unchanged; no
overlapping worker; no full-library rebuild.
