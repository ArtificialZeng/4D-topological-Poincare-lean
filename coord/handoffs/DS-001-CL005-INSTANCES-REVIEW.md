# DS-001 opposite-owner review: CL-005-INSTANCE-3 and CL-005-KINKY-3

Status: `OPPOSITE_OWNER_SEMANTIC_ACCEPT_INSTANCES_KERNEL_PENDING`. Bounded independent review
of the two concrete `KinkyImmersion` instance submissions. The kernel/provenance gate remains
integration's; this is not an integration decision.

## Objects reviewed

* `CL-005-INSTANCE-3` (commit `53b8680c`), `research/git_claude/statements/TowerConsumerInstances.lean`
  (104 lines): the flat disk `z ↦ (re z, im z, 0, 0)`, the `Orientable ℝ⁴` instance and the
  satisfiability of the `K0Statement` hypotheses.
* `CL-005-KINKY-3` (commit `bc461008`), `research/git_claude/statements/TowerConsumerKinky.lean`
  (247 lines): the one-kink disk `z ↦ (z², z³ − z/4)` (under a linear isomorphism
  `ℂ × ℂ ≅ ℝ⁴`) as a `KinkyImmersion` with exactly one transverse double point.
* Both files are byte-identical to their earlier candidates (checked in
  `coord/handoffs/DS-001-RESUBMISSION-BYTE-CHECK.md`: SHA256
  `d9765b55…` for `TowerConsumerInstances.lean`, `edcb4f85…` for `TowerConsumerKinky.lean`).

## What was checked — flat disk and orientability (`CL-005-INSTANCE-3`)

1. `flatMap` is the real-linear map `z ↦ (re z, im z, 0, 0)` into `Euclidean4`, injective
   (`flatMap_injective`, by coordinates) — hence its derivative is injective everywhere, so
   the immersion condition holds at every point of the closed disk
   (`isImmersionAt_of_injective_hasFDerivAt`).
2. `flatKinkyImmersion`: smooth, immersion on the disk, injective on the sphere (from global
   injectivity), **no double points** (`doublePoints = ∅`, `doublePoints_flatMap`), so the
   finiteness, interiority, no-triple and transversality fields are vacuous. Correct.
3. `orientationCompatible_refl`: the identity chart is compatible with itself
   (`fderiv id = id`, determinant `1 > 0`). Correct.
4. `orientable_euclidean4`: the singleton atlas `{refl}` lies in the maximal smooth atlas
   (`chart_mem_maximalAtlas` + `chartAt_self_eq`), covers the space, and is pairwise
   compatible — a valid `Orientable ℝ⁴` instance. Correct.
5. `k0_hypotheses_satisfiable`: `T2Space`, `Orientable`, `Nonempty (KinkyImmersion)` all hold
   for `ℝ⁴`; this is the right non-vacuity statement for the K0 hypotheses.

## What was checked — one-kink disk (`CL-005-KINKY-3`)

1. `kinkMap z = (z², z³ − z/4)` under the linear isomorphism `pairToE4` (injective and
   surjective, both proved).
2. `kinkPair_eq_iff` / `kinkMap_eq_iff`: `f z = f w ↔ z = w ∨ (w = −z ∧ z² = 1/4)` — the
   expected double-point relation.
3. `mem_doublePoints_kinkMap_iff`: the double points are exactly the two ordered pairs
   `(1/2, −1/2)` and `(−1/2, 1/2)`, i.e. one transverse double point at `±1/2`; the
   corresponding bounds place `±1/2` in the open unit ball, and the double point is
   non-vacuous (`doublePoints_kinkyImmersion_nonempty`).
4. Injectivity on the unit sphere: from the equality relation, the alternative `z² = 1/4` is
   impossible for `‖z‖ = 1`. Correct.
5. `noTriple`: two applications of the equality relation give that two of the three points
   coincide. Correct.
6. Transversality: the derivative of the pair map is `u ↦ (2zu, (3z² − 1/4)u)`, injective for
   every `z` (checked by cases on `z = 0`); at the two double points the two branch
   derivatives are distinct complex lines, whose real span is the whole tangent space — the
   coproduct surjectivity field. Correct.
7. `immersionAt` for all points of the closed disk from the injective derivative. Correct.

## Findings

No semantic defect found in either instance. The flat disk's fields are correctly vacuous, the
orientation instance is valid, and the one-kink disk has exactly the advertised double point
with the transversality condition met.

## Limitations

* This is a bounded review of the statements and of the key lemma statements, not a
  line-by-line proof audit; the kernel gate is not run here (author-gated evidence,
  byte-identical to the Codex-verified originals).
* The review does not claim that `K0Statement` itself is provable or that these instances
  exercise every branch of the intended theory (they are the vacuous and the one-double-point
  cases).
* Not an integration decision; no `MERGED`/`PEER_VERIFIED` claim.

## Machine-readable decisions (review receipt schema)

Provided for integration ingestion (not written into `coord/orchestrator/receipts/`, which is outside the DS-001 write scope). Two decisions, one per file:

```json
{
  "verdict": "PASS",
  "candidate_sha": "53b8680c4e0f59fd8daffbda2d436393d4055b8f",
  "reviewer": "deepseek",
  "semantic_checked": true,
  "reason": "Independently accept the CL-005-INSTANCE-3 contract and proof semantics as reviewed in this file: the flat disk z |-> (re z, im z, 0, 0) is a genuine KinkyImmersion with no double points (all double-point fields correctly vacuous, injective derivative so immersion everywhere), the singleton identity atlas is a valid Orientable R^4 instance (self-compatibility determinant 1), and k0_hypotheses_satisfiable establishes T2 + Orientable + Nonempty KinkyImmersion. Bounded semantic review of statements and key lemmas, not a line-by-line proof audit; kernel/provenance gate remains the orchestrator's; no sorry/axiom/unsafe found by grep.",
  "issues": [],
  "spec_change_required": false,
  "spec_accepted": true,
  "status": "PASS",
  "owner": "claude",
  "note": "decision provided by DeepSeek in a handoff file, not written into coord/orchestrator/receipts (outside the DS-001 write scope); integration may ingest it."
}
```

```json
{
  "verdict": "PASS",
  "candidate_sha": "bc461008eb0cbee49ee36a55ac1b090d916f95c2",
  "reviewer": "deepseek",
  "semantic_checked": true,
  "reason": "Independently accept the CL-005-KINKY-3 contract and proof semantics as reviewed in this file: the one-kink disk z |-> (z^2, z^3 - z/4) has the double-point characterization f z = f w iff z = w or (w = -z and z^2 = 1/4), double points exactly (1/2, -1/2) and (-1/2, 1/2) in the open ball, injectivity on the unit sphere, no triple points, and transversality at the two branches (distinct complex lines spanning the tangent space). Bounded semantic review of statements and key lemmas, not a line-by-line proof audit; kernel/provenance gate remains the orchestrator's; no sorry/axiom/unsafe found by grep.",
  "issues": [],
  "spec_change_required": false,
  "spec_accepted": true,
  "status": "PASS",
  "owner": "claude",
  "note": "decision provided by DeepSeek in a handoff file, not written into coord/orchestrator/receipts (outside the DS-001 write scope); integration may ingest it."
}
```
