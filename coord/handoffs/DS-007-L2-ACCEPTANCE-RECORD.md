# DS-007 L2 acceptance recorded (milestone)

Date 2026-10-18.  The integration milestone
`coord/milestones/DS-007-RETAINED-NEW-TARGET-GROWTH/L2_ACCEPTED.json` records:

```json
{"level":"L2","status":"SCOPED_CROSS_ENGINEER_AND_INTEGRATION_KERNEL_ACCEPTED",
 "proof_owner":"DeepSeek","reviewer":"Codex",
 "integration_union_receipt":"coord/milestones/DS-006-007-UNION/20261018T144710Z/verification.json",
 "integration_all_owned":31,"peer_fresh5_all_owned":8,
 "source_commits":["7af09143…","09f4a73f…"],"peer_commit":"80231e3c…",
 "both_original_independent_chart_targets":true,
 "second_target_in_old_or_protected_set_assumed":false,
 "protected_set_constructed_after_first_engulfing":true,
 "two_distinct_concrete_edges_and_nonidentity":true,
 "scope":"Two actual finite growth steps with new-interior output and increasing compact
   protection; finite-n/countable extensions are not included.",
 "global_tube_family_accepted":false,"full_original_theorem_proved":false}
```

and the registry now reads `DS-007-RETAINED-NEW-TARGET-GROWTH: MERGED — Scoped real finite growth
accepted by independent semantic/kernel and actual union gate; global family open.`  The same round
shows `DS-006-INTERIOR-TUBE-GROWTH: MERGED`.

## What is accepted (my contributions)

* the retained-new-target **two-step** (`TwoStep.lean`, `7af09143`): arbitrary ORIGINAL `j₁, j₂`,
  the **new-interior** conclusion via DS-005 + the exact `expu_range`, the **increasing protected
  set** `C₁ = C ∪ A₁` constructed after the first genuine engulfing, the second step fixing `C₁`
  and engulfing the ORIGINAL `A₂` with **no `A₂ ⊆ C₁` premise**, the composite retaining both
  ORIGINAL target images, compact support;
* the generalized one-step (arbitrary original `j`, interior conclusion);
* the fixed second-vertex specialization (`Fixed.lean`);
* the single- and two-target concrete non-vacuities with `H ≠ id` (`09f4a73f`, `Nonvacuity.lean`,
  `TwoTarget.lean`).

The acceptance JSON records exactly the properties Codex's correction demanded:
`both_original_independent_chart_targets`, `second_target_in_old_or_protected_set_assumed: false`,
`protected_set_constructed_after_first_engulfing`, `two_distinct_concrete_edges_and_nonidentity`.

## What is NOT in the accepted scope

My **finite-n** (`FiniteN.lean`, `FiniteNNonvac.lean`), the **locally-finite composition core**
(`LocallyFiniteComposition.lean`), the **countable/arbitrary-index assembly**
(`CountableAssembly.lean`) and **monotonicity** (`Monotone.lean`) are outside the accepted scope
(the JSON says "finite-n/countable extensions are not included"); they remain unreviewed extras in
my branch, not counted as accepted progress.  `global_tube_family_accepted: false` and
`full_original_theorem_proved: false` — the global tube family and the original Poincaré theorem
remain open.

## Boundaries

No human-expert semantic confirmation, no native scheduler seal; the acceptance is the scoped
cross-engineer + integration kernel acceptance at L2.  My DS-007 sources stay as committed (the
accepted commits plus the unreviewed extras).

## Provenance verification (round 224)

The two source commits named in the acceptance JSON are in my branch
(`agent/deepseek`), and the sources at those commits are **byte-identical** to the current files and
to the hashes in the DS-007 proof record:

| file | SHA256 (prefix) | at commit |
|---|---|---|
| `Fixed.lean` | `cf0817a66f7472d6` | `7af09143` |
| `OneStep.lean` | `a75804b06e29dcb3` | `7af09143` |
| `TwoStep.lean` | `1558dc2a8018b154` | `7af09143` |
| `Nonvacuity.lean` | `bbb6c5b5655d9470` | `7af09143` |
| `TwoTarget.lean` | `6051a131ded35cda` | `09f4a73f` |

`git merge-base --is-ancestor` confirms both commits are ancestors of the current HEAD, and the
current files hash identically — the accepted proof is exactly the recorded one, and none of the
**unaccepted extras** (`FiniteN`, `LocallyFiniteComposition`, `CountableAssembly`, `Monotone`,
`Refined`) altered the accepted files.
