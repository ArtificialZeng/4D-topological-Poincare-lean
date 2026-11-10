# Ideal design I6b: Step 2 of §8 for a path design (2026-11-10, in progress)

Claude (lead, LEAD-011), branch `agent/claude`. Freedman 1982, §8, Step 2 (p. 427): the images of the spanning disks
in the quotient by the Whitehead continua are divided out. Environment: own objects, then the `ideal_lemma81`
environment. Official Lean 4.35.0; axioms `propext`, `Classical.choice`, `Quot.sound`.

**The original theorem `poincare_4d_topological` is INCOMPLETE. Nothing here is Theorem 8.1.**

## G. Quotients of compact metric spaces (`compactQuotient_holds`) — generic

**Proved**: `compactQuotient_holds : compactQuotientTarget` (namespace `Poincare4D.CompactQuotient`). Target frozen in
`324809c83` before the proof. Mathlib only (the gate checks that every imported module is a Mathlib/toolchain module).

1. For a compact metric space `X` and an equivalence relation `r` closed in `X × X` there are a compact metric
   space `Y` and a continuous surjection `q : X → Y` with `q x = q y ↔ r x y`.
2. For a family of closed, pairwise disjoint sets of a metric space which is null (for every `δ > 0` only finitely
   many members contain two points at distance at least `δ`), `FamilyRel C` (equal, or in one member) is an
   equivalence relation closed in `X × X`.
3. A continuous map on a compact metric space which is constant on the fibres of a continuous surjection `q` onto a
   metric space factors continuously through `q`.

Proof of 1: the quotient map of `Quotient s` is closed (the saturation of a closed set is the projection of a compact
set), the quotient is Hausdorff (normality of `X` and saturated cores) and second countable (cores of finite unions
of a countable basis; a class is compact); Urysohn's metrization theorem (`metrizableSpace_of_t3_secondCountable`,
`metrizableSpaceMetric`). Mathlib has the corresponding statements only for open quotient maps.

| Module | Official | Result |
|---|---|---|
| `CompactQuotientTarget` | `-001` | exit 0 |
| `CompactQuotient` | `-001` | exit 0, empty log |
| `AuditCompactQuotient` | `-003` | exit 0: exact frozen type; 13 owned declarations, each safe and on the three standard axioms; Mathlib-only imports; pinned names; consumption checks. `-001` and `-002` failed on the gate itself (the import whitelist lacked the root `Lake`; `metrizableSpaceMetric` lives in `Mathlib.Topology.Metrizable.Uniformity`); the proof module was not changed between the runs. |

Use planned: the spaces `Y/(Wh ∪ disks)` and `Y/D(α)` of Steps 2 and 3 on a compact core, and the induced maps
`α₂`, `α₃`. Not claimed: any of that.

## G'. Star-like charts in subspaces and under homeomorphisms (`starLikeSubtype_holds`) — generic

**Proved**: `starLikeSubtype_holds : starLikeSubtypeTarget` (namespace `Poincare4D.StarLikeSubtype`). Target frozen in
`d9fe01300` before the official compile of the proof.

1. A star-like chart (`StarLikeChart`, October library) of a nonempty set `T ⊆ U ⊆ K`, `U` open in `X`, gives a
   star-like chart of `Subtype.val ⁻¹' T` in the subspace `↥K`.
2. A homeomorphism carries a star-like charted set to a star-like charted set.

Purpose: Theorem 7.2 of the October library is stated for compact metric spaces and asks for star-like charts of the
fibres; on a compact core the fibres live in a subspace and are images under homeomorphisms.

| Module | Official | Result |
|---|---|---|
| `StarLikeSubtypeTarget` | `-001` | exit 0 |
| `StarLikeSubtype` | `-001` | exit 0, empty log |
| `AuditStarLikeSubtype` | `-001` | exit 0: exact frozen type; 5 owned declarations, each safe and on the three standard axioms; pinned names; consumption checks |

## I6b-1. The images of the disks (`idealDiskNullTarget`) — target frozen, proof pending

Target frozen in `9ad6343d9`: a Step 1 map is injective on the union of the placed disks; the images of different
disks are disjoint; the images form a null family. In the model the disks themselves are not small (a deep tube is
thin but long); the nullity comes from the smallness of the images of the components of deep stages.
The proof is compiled in a probe only; its official compile waits for the modules of scope `ideal_lemma81` it imports
(`DiskShrink`), which wait for the independent review of their targets.
