# Ideal design I6b: Steps 1–2 of §8 for a path design on a compact core (2026-11-10, CLOSED)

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

## I6b-1. The images of the disks (`idealDiskNull_holds`)

**Proved**: `idealDiskNull_holds : idealDiskNullTarget`. Target frozen in `9ad6343d9` before the proof. For a path
design `P` without empty paths, a disk family `θ` for a tolerance below the gaps and a Step 1 map `π`:
1. `π` is injective on the union of the placed disks;
2. the images of two different disks are disjoint;
3. for every `δ > 0` only finitely many disks have two points whose images are at distance at least `δ`.

In the model the disks themselves are not small (a deep tube is thin but long); the nullity comes from the smallness
of the images of the components of deep stages (`DefiningSequenceData.small`) and from `disk_subset_piece`: a disk
over a word longer than `n` lies in one piece of depth `n`. Injectivity is `one_disk_point` (I5d).

| Module | Official | Result |
|---|---|---|
| `IdealDiskNullTarget` | `-001` | exit 0 |
| `IdealDiskNull` | `-001` | exit 0, empty log |
| `AuditIdealDiskNull` | `-002` | exit 0: exact frozen type; 4 owned declarations, each safe and on the three standard axioms; pinned names; consumption checks (`-001` passed with a lint warning about an unused binding of the gate, removed) |

## I6b-2. Steps 1 and 2 on the compact core (`idealCore_holds`, `idealStepTwo_holds`)

**Proved**: `idealCore_holds : idealCoreTarget` and `idealStepTwo_holds : idealStepTwoTarget` (revision 2 of the
target file, frozen in `2a63a81fa` before the official compile of the proofs).

* `coreK = {X | X.2.1 ∈ [-1, 2] ∧ ‖X.2.2‖ ≤ 3}` (compact), `coreU` its open part. `idealCoreTarget`: the stages,
  the closed holes and (for a design without empty paths and a disk family below the gap widths) the placed disks
  lie in `coreU`; the frontier of `coreK` misses `coreU`; for a Step 1 map `π`, `coreU` is saturated and
  `π '' coreU` is open and inside `π '' coreK`.
* `idealStepTwoTarget`, for a Step 1 map `π` and a disk family all of whose disks have `IsDiskSep`:
  1. for every `m`, `restrictPiece π coreK : ↥coreK → ↥(π '' coreK)` is approximable by homeomorphisms agreeing with
     it off `stage4 P m`;
  2. a disk quotient `α₂ : ↥(π '' coreK) → X₂` (metric) exists (`IsDiskQuotient`);
  3. every disk quotient is approximable by homeomorphisms agreeing with it on any closed set which misses the
     images of all disks;
  4. the image of the collar `{x | x ∉ coreU}` is such a set.

Proof (`IdealStepTwo.lean`, 355 lines): an approximating homeomorphism `h` of `Ambient` with `h = π` off the stage
maps `coreK` onto `π '' coreK` (off-stage fibres are singletons), so `h.subtype` is the required homeomorphism of
the subspaces; the disk quotient is `compactQuotient_holds` for the relation of the null disjoint family of disk
images (`idealDiskNull_holds`); Step 2 is `nearHomeomorphismRel_of_countableNull_of_starLike` (October Theorem 7.2)
with star-like charts from `idealLemma81_holds` (flatness in `Q`) moved to the subspace by
`starLikeSubtype_holds` through the open set `π '' coreU`.

## Review

`REVIEW-STEP2-20261110.md`: independent pre-proof review of revision 1 (commit `eb3ca7f97`): `idealDiskNullTarget`
PASS, `idealStepTwoTarget` PASS_WITH_SCOPE, generic targets PASS; no BLOCKER or MAJOR. Dispositions: revision 2
(imports decoupled; `idealCoreTarget`; relative sets generalized; collar clause). The exact text of revision 2 was
not re-reviewed (its clauses are the reviewer's generalized forms). Proof modules: kernel and gates only.

| Module | Official | Result |
|---|---|---|
| `IdealStepTwoTarget` | `-001` (rev 1), `-002` (rev 2) | exit 0 |
| `IdealStepTwo` | `-001` | exit 0, empty log |
| `AuditIdealStepTwo` | `-001` | exit 0: both proofs have exactly the frozen target types; 28 owned declarations, each safe and on the three standard axioms; pinned names; consumption checks |

Probes: `dev/probe-runs/` holds every scratch run with source and log (`008-IdealStepTwo` failed and was corrected;
`009` was against revision 1; `010` against revision 2). Probes are not evidence.

Not claimed: Step 3 (specification `../ideal_step_three/SPEC.md`, nothing proved); the composite; Theorem 8.1; a
statement on the whole non-compact model; the adapter to actual tubes; standardness; DET; Poincaré.
**The original theorem `poincare_4d_topological` is INCOMPLETE.**
