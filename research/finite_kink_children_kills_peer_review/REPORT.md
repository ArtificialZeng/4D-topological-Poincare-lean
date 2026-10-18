# Independent review: finite-child attachment kills the parent group map

**PASS. No mathematical defect or proof-source correction required.**

Reviewer `supported_avoidance` read the entire source and the relevant actual
circle-nullity, based-generator, and nullhomotopic-map APIs. This source was
written by root; the reviewer did not author or edit it. No frozen or canonical
proof source was modified.

## Frozen source and verification

`research/finite_kink_children_kills/FiniteKinkChildrenKills.lean`

SHA256: `260232962cb2126d2f9ea2e08e83ec858201c4eae8f90107c3a311cf32d55634`.

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
The complete source freshly compiled into this review's `objects/` with exit 0,
empty diagnostics and zero warnings. All **5** public declarations were queried
and depend only on `propext`, `Classical.choice`, `Quot.sound`. No forbidden
proof tokens or unresolved imports were found. The freeze hash matched.

Actual import-header closure: **5136 source files**. Including project/package
configurations, **5169 hashes** were tracked before/after and all were unchanged.
The compiler search path was this review's fresh object directory plus the
canonical290/official package base. No author research object was imported.
Commands, full closure/configuration hashes, declarations, logs and exact search
paths are recorded under `evidence/`; the final result is
`evidence/verification.json`.

During preparation the reviewer noticed that the author's verifier still had
old expected-run/source-count values (8/7 rather than 2/1). Root corrected the
checker, retained its earlier failed metadata result, and reran the author gate
to PASS without changing the frozen proof. This independent checker also uses
the correct one-source, two-run, five-query expectations. The earlier counter
mismatch was not a failed Lean proof and was not silently counted as PASS.

## Semantic checks

1. **The input circle nullity is genuine.**
   `attached_canonicalCircle_nullhomotopic` is the canonical290 theorem proved
   from the actual independently sized child core disks and the positive
   actual tube/core free homotopy. The present source does not take circle
   nullity, a desired group kernel, or target simple connectivity as an input.
2. **Moving basepoints are handled by the correct theorem.**
   The reference `fundamentalGroup_map_eq_one_of_nullhomotopic` proves the
   image of any based loop class is trivial for a nullhomotopic continuous
   map; its proof uses the actual free-loop-to-fixed-endpoint path-nullity
   criterion. It does not assume the free nullhomotopy fixes the circle's
   basepoint. The present proof applies it to the actual composite circle
   map at circle parameter zero and the positively parameterized standard
   circle loop.
3. **The displayed conjugator cancels in the correct direction.**
   The canonical actual based loop is literally
   `connector . (standardCircleLoop.map canonicalCircle) . connector^-1`.
   Applying the actual parent inclusion maps all three paths and preserves
   their endpoints. The mapped middle path is shown trivial at its own image
   basepoint, using the official `End.asHom` representation. After expanding
   `map_trans` and `map_symm`, the class is `beta . refl . beta^-1`, reduced by
   `trans_refl` and `trans_symm`. This keeps the actual connector and does not
   confuse a free-circle homotopy with a common-fixed-basepoint identity.
4. **Every free generator and every parent class are covered.**
   `freeGroupEquivActual_canonical_based_loop` identifies each `FreeGroup.of k`
   under the already proved actual isomorphism with precisely that actual
   canonical based loop. `FreeGroup.ext_hom` therefore proves the composite
   homomorphism is the trivial homomorphism. For an arbitrary parent class,
   the actual isomorphism's surjectivity supplies a word whose image is that
   class. Evaluation of the homomorphism equality kills that word, and
   `MonoidHom.ext` yields the stated full parent group-map equality. There is
   no assumed generation property or unproved basis surjectivity.
5. **Zero count and varying children.**
   Parent zero count has no generators, so `FreeGroup.ext_hom` has the correct
   empty generator case; the actual zero-rank isomorphism still covers all
   parent classes. No positive parent-count premise is inserted. The function
   `count : Fin n -> Nat` and each dependent `childSign k : Fin (count k) -> Bool`
   remain arbitrary throughout; a child's own count may be zero because its
   actual disk-filling theorem already handles that case. No uniform child
   count or sign has been substituted.

## Exact terminal scope

`Poincare4D.FiniteKinkActualChildren.parent_fundamentalGroup_hom_eq_one`
proves that the actual parent inclusion into the actual simultaneous finite-
family child attachment induces the trivial fundamental-group homomorphism at
the stated actual parent basepoint. It does **not** prove the entire parent
continuous map is nullhomotopic, the new space is simply connected or
contractible, or any framing, manifold-atlas, infinite Casson-handle, or final
Poincare recognition statement. The source makes no such inference.

Reproduce: `python3 research/finite_kink_children_kills_peer_review/verify.py`.
