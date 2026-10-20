# Connelly local adjoined collar

Frozen author proof packet for CX-CONNELLY-LOCAL-ADJOINED-COLLAR. Three mathematical modules have final official Lean 4.35.0 exit-0 receipts with empty logs. ONE final audit covers ALL33 owned declarations: 25 named declarations and 8 generated/internal declarations, private count 0. Every transitive axiom dependency is confined to propext, Classical.choice, Quot.sound. The audit rejects new owned axioms, unsafe, partial and implementedBy declarations. Independent acceptance and Git integration belong to root.

## Exact geometric input

B and X are arbitrary topological spaces. Input e : C(B,X), with IsClosedEmbedding e; a closed patch K : Set B; h : C(K × unitInterval,X), with IsClosedEmbedding h; hzero : h(b,0) = e b.val; and the genuine local-collar boundary law h(q) in range e iff q.2 = 0. These are local-collar data, not the desired global collar or the desired extended-map embedding. Neither compactness of K nor Hausdorffness of MappingCylinder e is assumed.

The construction uses the EXISTING DG MappingCylinder e literally. No replacement adjunction relation or quotient is introduced. SignedInterval is Icc (-1:real) 1. adjoinedCollar e h hzero is an actual continuous map from K × SignedInterval to MappingCylinder e, whose underlying adjoinedMap is

    t ≤ 0: mappingCylinderProduct e (b.val, negativeClock t)
    t ≥ 0: mappingCylinderOriginal e (h(b, positiveClock t)).

negativeClock t is max(-t,0), positiveClock t is max(t,0), valued in the actual unitInterval. On their respective half-intervals these are exactly -t and t. The zero seam is proved from the existing mappingCylinder_seam and the supplied hzero. The negativePoint/positivePoint reparametrizations and both adjoinedMap_*Point theorems expose the exact signed half-interval formulas, including zero.

## Proven conclusions

1. continuous_adjoinedMap and the C-valued adjoinedCollar are actual proofs of continuity by closed-halfline pasting.
2. injective_adjoinedMap uses only IsEmbedding e, injectivity of h, the seam and the original boundary law. Same-side equality is detected by the existing product/original embeddings; cross equality would force a positive h-clock to be zero.
3. isClosedMap_adjoinedMap is proved for arbitrary closed S. image_adjoinedMap writes its image as the union of the closed image of negativePoint-preimage S under the existing product branch and the closed image of positivePoint-preimage S under the existing original/h branch. The K-inclusion is a closed embedding because K is closed; composition with the existing product and original closed embeddings gives both branches. Therefore isClosedEmbedding_adjoinedCollar follows from continuity, injectivity and this closed-map proof. No mapping-cylinder T2 argument is used.
4. height_adjoinedCollar is the exact global formula: the REAL value of mappingCylinderHeight at H(b,t) is max(-t,0). Thus the negative height is -t and the nonnegative-side height is zero.
5. marker_adjoinedCollar: for ANY E : Set X, if original h-fiber membership h(q) in E iff e(q.base) in E, then H(q) belongs to mappingCylinderRetract e preimage E iff e(q.base) belongs to E. It requires no closedness of E and preserves the actual marker, rather than an abstract substitute.

## Genuine optional open-image result

OpenAdjoinedCollar also proves the requested optional enhancement. isOpen_adjoinedCollar_patch takes U : Set B with IsOpen U and U subset K, plus IsOpen of the ORIGINAL h-image

    h '' {q : K × unitInterval | q.base.val in U and q.clock < 1}.

Its conclusion is openness in the SAME MappingCylinder e of

    H '' {q : K × SignedInterval | q.base.val in U and q.signedClock < 1}.

This is precisely the relative signed interval [-1,1): the lower endpoint -1 is included and the upper endpoint 1 is excluded. The original h-open-image input is essential and explicit; it is not inferred from closed embedding. Internally the proof shows e preimage of that original image is exactly U, identifies both existing mapping-cylinder inclusion preimages, and uses the actual quotient topology. No openness certificate for the desired H-image is an input.

The compact one-sided-collar author has independently supplied a matching actual openPart theorem. This packet does not rewrite or duplicate that supplier or its ambient-strip calculation.

## API and validation

Namespace Poincare4D.ConnellyLocalAdjoinedCollar. Import OpenAdjoinedCollar for the complete API, or LocalAdjoinedCollar for the continuous/injective/closed-embedding, height and marker conclusions. The underlying map source is never shrunk or changed between these results.

Final primaries: AdjoinedCollarMap-002, LocalAdjoinedCollar-002, OpenAdjoinedCollar-002, each exit 0 with an empty log. The only all-owned audit is Audit-001: module counts 24, 6, 3; ALL33/std3/safety; 10 explicit #print axioms checks. Current source/command/environment/log/object hashes were all rechecked without recompilation. Earlier failed receipts remain preserved under build and do not bind the frozen sources.

No old source, reference source, dependency object, synced project source, Git/index or Engine was changed. No full-library build was run.

## Provenance and remaining boundary

This is the closed-patch local two-sided H construction underlying Connelly's finite-push proof, using his actual adjoined-collar model. See Robert Connelly, A New Proof of Brown's Collaring Theorem, Proc. AMS 27 (1971), pp.180–181, [primary PDF](https://webusers.imj-prg.fr/~christian.blanchet/Hefei/collar.pdf). The contract distinguishes the closed patch K from its genuinely open subpatch U.

The local H producer and the explicit optional open-image obligation are complete. No global collar/bicollar, fiber-push composition, expanded-region induction, actual whole-frontier supplier integration, rounding, relative exchange, levelwise/global pi0 isomorphism, Whitney/DET, global proper product or original theorem is claimed. Those remain separate consumers assigned to root and other authors.
