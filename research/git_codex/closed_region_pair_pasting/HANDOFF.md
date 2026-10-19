# Closed-region pair homeomorphism pasting

Owner: Codex proof-engineering subagent (not external Claude).
Task/scope: `closed_region_pair_pasting`, `agent/codex`.

Proof and actual verification commit: `eab291281b14b6934b76393c784fd797bf64bf1a`.

## Exact construction and original hypotheses

`Poincare4D.ClosedRegionPairPasting.closedRegionPairHomeomorph`
has the actual type (for arbitrary universe X):

```lean
{X : Type*} [TopologicalSpace X] {S T K : Set X} →
(hK : IsClosed K) →
(h : (S ∩ K : Set X) ≃ₜ (T ∩ K : Set X)) →
(houtside : ∀ x, x ∉ interior K → (x ∈ S ↔ x ∈ T)) →
(hfix : ∀ x : (S ∩ K : Set X), x.val ∉ interior K → (h x).val = x.val) →
S ≃ₜ T
```

It uses h on the original closed-region pair and the literal ambient identity
outside K. Both inverse identities and both continuities are proved. The inverse
seam condition is derived from hfix and outside membership agreement, not added
as an input. It requires no Hausdorff/T2 assumption, no closedness of S or T,
and no global ambient homeomorphism.

The two direct consumer formulas are:

- `closedRegionPairHomeomorph_on_region`: on K its ambient value is h's value;
- `closedRegionPairHomeomorph_outside_interior`: on ALL of `(interior K)ᶜ`
  its ambient value equals the original point, including the seam in K.

## Mathlib reuse and semantic review

Only `Mathlib.Topology.Homeomorph.Defs` and
`Mathlib.Topology.ContinuousOn` are imported by the mathematical source.
The existing finite closed-set pasting lemma `ContinuousOn.union_of_isClosed`
is reused, with subtype continuity and `continuousOn_iff_continuous_domRestrict`.
The original S is covered by the two genuinely closed preimages of K and of
`(interior K)ᶜ`. On the overlap, the given seam equality makes the two
formulas coincide. A direct search of the pinned Homeomorph and Equiv.Set APIs
found no existing homeomorphism with this exact pair-gluing interface.

No hypothesis asserting that interior points stay interior is smuggled in.
The actual homeomorphism's injectivity and the derived inverse seam condition
supply all necessary inverse behavior. Empty regions and full regions are
allowed. `Sanity.lean` gives a genuine generic family of input witnesses:
for EVERY S and closed K, the identity local pair datum satisfies all conditions,
and the actual construction is proved equal to `Homeomorph.refl S`.

## Verification and provenance

Official Lean 4.35.0 `ClosedRegionPairPasting-002`, `Sanity-001` and `Audit-001`
all returned exit0, zero warnings. The owned audit checks all TWENTY declarations
owned by the mathematical source, including private/generated proofs, against
exactly propext/Classical.choice/Quot.sound; unsafe, partial, implementedBy and
owned axioms are rejected. Main actual types are printed in `Audit-001.log`.
Successful source hashes and exact commands are in VERIFICATION.json/build.
Failed author attempt is retained separately and not counted as success.

## Actual consumer and remaining scope

This is the closed-region pair gluing infrastructure for root's original native
R₂ chart energy-region replacements. It does not yet instantiate that replacement
on the actual W, construct a boundary-preserving flow, or prove a product,
handle cancellation, DET, smoothing or the original Poincare theorem.
No existing source, mathematical architecture or completion estimate was changed.
