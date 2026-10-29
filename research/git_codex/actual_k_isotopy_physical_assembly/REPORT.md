# Conditional actual K isotopy physical assembly

Task: CX-ACTUAL-K-ISOTOPY-PHYSICAL-ASSEMBLY.

`kIsotopyPhysicalAssemblyTarget_holds` proves the frozen conditional assembler
for the exact existing `FootProductIsotopy E K V`. This is an assembly theorem;
its literal native K-family smoothness/zero/derivative/endpoint hypotheses remain
explicit inputs and are supplied separately. This scope does not import or
claim the separate native producer, original all-branch specialization, or the
original Poincare theorem.

The raw target compiled successfully with zero warnings/std3 and was frozen in
exact-scope commit `a21232713` before the producer was written. Input
`FootIsotopyTarget.lean` remains byte-identical to freeze `358bfbc85`.

## Exact inputs and output

Inputs are actual E, K and J:KZeroJetData E K, caller V open containing the old
closed foot's zero product, and these properties of SAME `kIsotopy K.K center`:

* joint smoothness on `univ × ball center J.expanded × ball 0 K.radius`;
* fixed zeros, invertible slice zero derivatives and exact horizontal derivative
  for every real time and every point in the expanded source ball;
* exact identity and SAME K endpoints on that expanded product.

Output supplies EVERY field of the original frozen FootProductIsotopy E K V,
with one common open source base, positive radius and open time room containing
Icc 0 1. It retains literal family, endpoints, horizontal derivative, actual
native embeddings/invertible derivatives, caller control, old full-foot domain,
physical F.H embeddings, and original d zero values.

## Actual uniform supplier and caller

The proof uses already compiled `ActualUniformZeroFamilyRoom` supplier
`uniformZeroFamilyRoomTarget_holds` from `ZeroFamilyRoomCore`, proof commit
`912a2fb1b`. The compact source is the original closedBall center r; its inclusion
in ball center J.expanded follows J.expanded_gt. J.expanded_in retains the actual
old K.base. The generic caller is exactly `V ∩ footDomain E`. Its openness
comes from V and actual E.room.base_open; its zero-foot inclusion uses original
E.room.foot_inside and positive old normal radius. Generic injectivity and uniform
embedding are supplied by the genuine compact-time room proof, with no successful
embedding or old residual-room premise added.

## Genuine physical embedding

For each time, the new native embedding maps into footDomain E by the produced
caller's second component. E.room.product_in_tube then places it in the original
E.room.footTube whole-product domain. `IsOpenEmbedding.of_comp` cod-restricts the
new native map to this open old product. Composing with the already existing
footTube.open_embedding proves actual `F.H (kIsotopy(...))` is an open embedding
on the ENTIRE new source product.

Physical zero follows the produced fixed-zero formula and the original
footTube.zero, with actual source inclusion through R.base_old, J.expanded_in,
K.base_subset and E.room.base_tube. No physical-success hypothesis was assumed.
The physical map remains literal F.H throughout.

## Validation

See VERIFICATION.json and the final AuditKIsotopyPhysicalAssembly receipt.
All owned declarations and generated/private constants are checked for only
propext/Classical.choice/Quot.sound and absence of unsafe/partial/implementedBy or
new unproved axioms. The actual proof closure requires generic uniform supplier,
actual E.room/footTube fields, J's expanded bounds, genuine subtype/open-embedding
composition, and compact-time injection/tube suppliers. The producer type is
literally equal to the frozen raw target constant.

Official inherited Lean 4.35 source-bound builds and exact source/env/snapshot/
wrapper/log/object hashes are retained. Own objects and the already compiled
uniform supplier objects are prefixed before the unchanged inherited parent
provider order. This single added compiled dependency is recorded explicitly;
its four validated source/object receipts and proof-commit sources are bound.
No alias or inherited source is modified. Core-001 accepted the proofs but had
five unused T2Space-assumption warnings; its exact bytes/log remain preserved.
Core-002 removes the unused helper assumption and has zero warnings.

Remaining inputs: root must supply literal native hypotheses from the separate
native zero-jet producer, specialize to actual original branches, consume the
separately proved annular certificate, and retain the original ledger/forget
map. Independent semantic review remains pending. The conditional assembler
alone is not completion of the original full-foot isotopy or Poincare theorem.
