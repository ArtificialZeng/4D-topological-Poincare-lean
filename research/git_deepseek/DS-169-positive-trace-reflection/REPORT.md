# DS169 positive-depth trace reflects the original finite-region equivalence

Mathematical author DeepSeek, under the DS169 contract. The real consumer is
Claude's `CL-ACTUAL-4D-BOUNDARY-TRACE`, which will instantiate these generic
lemmas at the literal inclusion `BoundarySphere(rootN) → RootHandle` after
proving its original pointwise cap/node boundary geometry. This scope supplies
only the positive-depth set-theoretic reflection lemmas; it does not construct,
assume, or prove the actual cap/node trace, and it does not prove the original
4D theorem.

Module: `RegionsPositiveTrace` (file `source/RegionsPositiveTrace.lean`).
Namespace: `Poincare4D.RegionsPositiveTrace`.
Imported canonical module, unmodified:
`Poincare4D.Freedman.Casson.TreeRealization.NestedDecomposition`.

## Exact statements formalized

All four declarations keep the original `width : ℕ → ℕ` and
`parent : ∀ n, Fin (width (n+1)) → Fin (width n)`, and use the canonical
`CassonDecompositionEnds.Regions` structure and its original `Related` /
`limitSet` definitions. The only typeclass context is
`[TopologicalSpace A]` and, where needed, `[TopologicalSpace B]`; no `T2Space`,
compactness, continuity, shrinking, recognition, or extra nonemptiness
hypothesis is added.

1. `related_iff_positive (S : Regions parent A) (x y : A)`:

   ```lean
   S.Related x y ↔
     x = y ∨ ∀ n, 0 < n → ∃ v : Fin (width n),
       x ∈ S.region n v ∧ y ∈ S.region n v
   ```

2. `limitSet_iff_positive (S : Regions parent A) (x : A)`:

   ```lean
   x ∈ S.limitSet ↔ ∀ n, 0 < n → ∃ v : Fin (width n), x ∈ S.region n v
   ```

3. `related_iff_of_positive_trace`
   `(S : Regions parent A) (R : Regions parent B) (e : A → B)`
   `(he : Function.Injective e)`
   `(htrace : ∀ n, 0 < n → ∀ v : Fin (width n),`
   `  e ⁻¹' (R.region n v) = S.region n v) (x y : A)`:

   ```lean
   R.Related (e x) (e y) ↔ S.Related x y
   ```

4. `preimage_limitSet_of_positive_trace` under the same `htrace`
   (injectivity is not an input):

   ```lean
   e ⁻¹' R.limitSet = S.limitSet
   ```

## Mathematical content and proof method

The original `Related` relation has a stage-`0` clause, while a positive-depth
trace starts at stage `1`. The lemmas do **not** replace stage `0` by a trace
equality. Instead, the common stage-`1` region supplied by the positive trace,
together with the original nesting field `S.nested 0`, gives a stage-`0`
region containing both points. This is the exact reconstruction used in
theorems 1 and 2, and it is reused through theorem 1 in theorem 3.

- The forward direction of theorem 1 simply restricts the original universal
  stage quantifier to positive stages. The reverse direction splits on
  `n = 0` versus `n = n' + 1`; at `n = 0` it uses `h 1` and `nested 0`, and at
  positive stages it uses `h` directly.
- Theorem 2 is the same stage-`1` reconstruction after unfolding
  `limitSet = ⋂ n, ⋃ v, region n v`.
- Theorem 3 is proved through theorem 1 in both directions. A positive-level
  common `R`-region is pulled back to an `S`-region by the literal preimage
  equality, and conversely an `S`-region is pushed into an `R`-region. The
  equality branch reflects via `he`; no depth-`0` trace equality is assumed.
- Theorem 4 reduces both `limitSet`s by theorem 2 and transports the positive
  witnesses across `htrace` level by level. `e` need not be injective and no
  continuity of `e` is used.

There is no nonempty-level or no-leaves assumption. If a later `width n` is
`0`, the positive trace at that level is over `Fin 0`; the statements remain
correct and only the equality branch can hold. Empty `A` and `B` are valid,
as are finite leaves of the canonical decomposition.

## Consumer interface

Claude should import `RegionsPositiveTrace` and instantiate:

- `S` with the original 3D `rootActualRegions` region structure;
- `R` with the canonical 4D region structure whose regions are the literal
  preimages under the inclusion `e : BoundarySphere(rootN) → RootHandle`;
- `htrace` with the actual positive-depth pointwise equality proved from the
  original cap/node boundary geometry (the only conditional hypothesis);
- `he` with injectivity of the literal inclusion for
  `related_iff_of_positive_trace`.

Then `related_iff_of_positive_trace` yields the original `Related` reflection,
with stage `0` reconstructed internally, and
`preimage_limitSet_of_positive_trace` yields the unconditional-looking set
equality `e ⁻¹' R.limitSet = S.limitSet` from the same positive-depth
`htrace`. Neither declaration assumes or produces a depth-`0` trace equality,
a supplied `Related` iff, a quotient map, or actual recursive coface geometry.
Claude owns the actual `htrace` production and its discharge.

## Build and gate

- `python3 environment/build.py RegionsPositiveTrace` produced
  `build/RegionsPositiveTrace-001.json`, exit code `0`, with an empty log
  `build/RegionsPositiveTrace-001.log` (log SHA-256 is the empty-string hash).
- `python3 environment/build.py Audit` produced `build/Audit-001.json`,
  exit code `0`, and the single all-owned safety gate
  `build/Audit-001.log`.
- The gate scans every declaration owned by module `RegionsPositiveTrace`
  (including generated declarations), rejects owned axioms, unsafe, partial,
  and `implementedBy` declarations, and requires every dependency to lie in
  `{propext, Classical.choice, Quot.sound}`. It found 7 owned declarations,
  all clean, and 0 owned axioms.
- The audit log prints the terminal types and `#print axioms` results for all
  four protected declarations above; each depends only on the standard triple
  `[propext, Classical.choice, Quot.sound]`.
- No failed build receipt exists in this scope; the successful receipts are
  the only receipts.

## Scope limits

This scope is a conditional transport/reflection helper only. It does not
prove the cap/node boundary iff, does not construct the actual boundary trace,
does not instantiate the original region structures, and makes no Casson,
design, DET, or original-theorem completion claim. Root owns Git/Engine. The
accompanying `READY_FOR_COMMIT.json` lists only repo-relative files, excludes
`objects/`, `.gitignore`, and caches, and copies the two successful receipts
without alteration so their absolute `cwd`, `command`, `log_path`,
`olean_path`, and hash fields are preserved exactly.
