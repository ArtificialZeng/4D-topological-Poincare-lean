# CompactSelfIntersections and Applications — independent PASS

Read both complete final sources and all seven public theorem statements/proofs.
No mathematical blocker was found; no author source was edited.

Final own-source SHA256:

* `CompactSelfIntersections.lean` —
  `a538f7bd36b015e040b44ad2fb2df97f2602e01530b0032f97699994a30bf696`.
* `Applications.lean` —
  `6feb168cf7332986bbcf0e3d2c86e4fe62da1c600eaee3e98328f16832d033bc`.

Independent run `37084` completed successfully. Official Lean 4.35 freshly
rebuilt `CompactImmersion`, `FiniteRegularFiber`, and both own sources, in that
order, into this review's `evidence_self/objects`; all four complete source logs
are empty. All seven own public theorems were individually queried and their
full types printed. Their only axioms are `propext`, `Classical.choice`, and
`Quot.sound`. The actual recursive import closure has 3985 source headers;
with five environment/configuration/checker files, all 3990 hashes remained
unchanged. There were no unresolved imports or forbidden proof tokens.

Evidence is `evidence_self/verification.json`, `evidence_self/AxiomAudit.lean`,
and its source/audit logs. The environment contains only this foundation's
directory and ordinary Mathlib/toolchain object roots, with no Poincare canonical
or differential-geometry reference path. Existing Mathlib dependency objects
were reused, not globally rebuilt. New review scope is **two sources/seven
theorems**; the two freshly rebuilt prerequisites are not counted again.
The earlier `CompactImmersion` report and evidence are preserved separately.

## Geometry and topology checked

The new local-injectivity separation lemma uses the actual Lebesgue-number
lemma on an open cover of the compact source. The hypothesis is only injectivity
on `U ∩ s`, rather than global injectivity on `U`. Two equal-image points at
distance below the Lebesgue number lie in one member and therefore coincide.
Neither a topology on the target nor convexity of the source is used. The empty
source causes no hidden nonempty assumption.

Given separation, distinct coincident pairs equal the compact equalizer inside
`s × s` intersected with the closed condition `r ≤ dist x y`. Continuity is used
only on the original compact set; `r > 0` is genuinely used to exclude the
diagonal. The `C¹` immersion corollary constructs local injectivity from each
actual injective strict derivative via the new prerequisite helper. This really
removes the former convexity hypothesis from compactness of self-pairs.

The finite endpoint uses the actual difference map `D(x,y) = f x - f y` and
injectivity of its actual Fréchet derivative at each distinct coincident pair.
It applies the ordinary-derivative finite-fibre theorem to the compact pair set,
whose entirety maps to zero. No finiteness or self-intersection-isolation
conclusion is assumed. The target may be infinite-dimensional and incomplete.
The hypothesis on `fderiv D` is a genuine differential/transversality input,
rather than the desired finite result.

The exceptional set is the first projection of **all ordered** coincident pairs.
Its finiteness and containment in `s` are proved. Any other point of `s` in the
same fibre would give the explicitly forbidden pair `(x,y)`, proving uniqueness
throughout `s` outside the exceptional set. The theorem does not assert fibre
uniqueness against points outside `s`, double-only fibres, or a cardinal formula.

The application theorem legitimately combines the two independent positive
perturbation bounds using their minimum. It recovers derivative injectivity and
uniform separation on the actual complex closed disk from generic foundations.
All real radii are permitted; empty negative-radius disks are harmless. Its
global `C¹` hypotheses are a convenient stronger consumer interface, not needed
by every generic estimate. No ambient finite-dimensionality or completeness
assumption is added through this application.

## Duplication and scope

The source-only latest-Mathlib audit at commit
`fbc1661a327737928fe9d69b74f7deaa09eecfbc` is recorded in
`UPSTREAM_DUPLICATION_AUDIT.md`. Existing mean-value, anti-Lipschitz derivative,
Lebesgue-number, and compact-discrete-finite theorems are actually reused; they
are not claimed as new. No exact already-packaged compact-self-pair/finite
exceptional-set endpoint was located.

One optional future generalization follows from
`Mathlib/Topology/SeparatedMap.lean:134`,
`isLocallyInjective_iff_isOpen_diagonal`: local injectivity makes the diagonal
open in the fibre product, so its complement is closed there. This can prove
compactness of off-diagonal pairs without a source metric. The present metric
proof remains correct and independently provides a quantitative separation
radius. This optional library-design observation is not a requested change to
the frozen source or a replacement theorem claimed as compiled here.

No canonical integration, upstream modification, or PR was performed by this
review. The latest checkout was only read; Lean 4.36 validation is root's
separate task.
