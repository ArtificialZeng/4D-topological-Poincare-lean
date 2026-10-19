# DS-001 nonauthor semantic review: CL-003-BOXSHRINK (`05c6b21f`)

Status: `OPPOSITE_OWNER_PARTIAL_ACCEPT_BLOCKED_SPEC_KERNEL_PENDING` (algebraic content accepted;
specification correction required at `R₂ > 0`; kernel/provenance gate not run by this
reviewer). This is a bounded
independent semantic review by DeepSeek of Claude's submission, not an acceptance, not a
kernel re-verification, and not an integration decision.

## Object reviewed

* Author: Claude (`agent/claude`), commit `05c6b21f2434311862b60ab773a8dae29c944cdc`,
  "CL-003-BOXSHRINK: piecewise-linear box shrink of the standard solid torus (explicit
  homeomorphism with PL inverse); author kernel gate".
* Source: `research/git_claude/shrinking/BoxShrink.lean` (518 lines, namespace
  `Poincare4D.BingShrinking.Whitehead`), on top of `WhiteheadModel`.
* Accompanying record: `coord/tasks/CL-003-BOXSHRINK.md`, milestone
  `coord/milestones/CL-003-BOXSHRINK/20261018T105747Z/` (author-claimed 106 owned
  declarations, standard three axioms, zero diagnostics).
* Claimed source anchor: Freedman 1982, Theorem 7.4 / Addendum B (the final radial
  contraction inside a chart, not a numbered paper statement).

## What was checked (semantic, bounded)

1. **Statement match.** The task file's "exact Lean content" (profile, scale, profileInv,
   scaleInv, `scale_mul`, the two inverse identities, the continuity lemmas, `lift`,
   `boxNorm`, `dist_center_le`, `boxShrink` and the four consequences) matches the
   declarations actually present in the source.
2. **The PL profile.** `profile l r` is `l*r` on `[0,1/2]`, the linear interpolation from
   `(1/2, l/2)` to `(1,1)` on `[1/2,1]`, and `r` on `[1,∞)`; at the junctions the values
   agree (`l/2` and `1`), so the profile is continuous and piecewise linear, fixes `0`, is
   `≤ 1` for `r ≤ 1` and `0 < l ≤ 1`, and equals `1` for `r ≥ 1`. `scale l r` is
   `profile l r / r` on `[1/2,1]` (the `max r (1/2)` denominator is only there to make the
   formula continuous at `0`, where it agrees with the inner-branch value `l`), and the two
   inverse identities `scaleInv l (profile l r) * scale l r = 1`,
   `scale l (profileInv l r) * scaleInv l r = 1` are the correct two-sided inverses.
3. **The map and its inverse.** `boxMap` scales the lifted angle and the fibre by
   `scale l (boxNorm p)`; `boxMapInv` uses `scaleInv`. The two-sided inverse proofs
   (`boxMapInv_boxMap`, `boxMap_boxMapInv`) reduce to the profile identities plus the lift
   computations; the expansion case uses `R₁ < π` to keep the expanded lift in `(-π, π]`
   (`toReal_coe_scaleInv_mul_lift`), so the angle addition does not wrap.
4. **Continuity.** The only delicate point is the antipode `θ₀ + π`, where `toReal` is
   discontinuous; there `boxNorm > 1` (`one_lt_boxNorm_of_antipode`), so the map is locally
   the identity, and `continuousAt_boxMap_aux` is stated generically with
   `hf1 : ∀ r, 1 ≤ r → f r = 1` and applied to both `scale` and `scaleInv`. Elsewhere the
   lift is continuous (`continuousAt_toReal`).
5. **The consequences.** `boxMap_eq_self` / `boxShrink_apply_of_one_le` (identity for
   `boxNorm ≥ 1`, i.e. support in the closed box); `boxNorm_boxShrink` (the profile law);
   `boxNorm_boxShrink_le_of_le_half` (inner half-box into norm `≤ l/2`);
   `norm_snd_boxShrink_le` and `boxShrink_mem_solidTorus` (fibre norm never increased, so
   every solid torus is preserved); `dist_boxShrink_center_le` (image of the inner half-box
   within `l/2 · max R₁ R₂` of the centre, hence diameter `≤ l · max R₁ R₂`). These are the
   properties the shrinking stages need.
6. **Hypotheses.** `0 < R₁` and `0 < R₂` are used for the norm bounds; `R₁ < π` is essential
   for the inverse angle range and is not removable; `0 < l ≤ 1` is used for the profile
   monotonicity and the inverse identities. No hypothesis about Whitehead curves or about the
   shrinking theorem itself is assumed.
7. **Non-vacuity.** At `l = 1` the scale is identically `1` and `boxShrink` is the identity
   (a genuine instance); at `l < 1` the inner half-box is strictly contracted, and the
   diameter bound is nontrivial.

## Findings

No semantic defect found in the reviewed content. The statements are what the task file
claims, the inverse is explicit and two-sided, the delicate continuity at the antipode is
handled correctly, and the hypotheses are the expected sharp ones. The file does not claim
the shrinking theorem itself; it isolates the final chart contraction.

## Scope of the acceptance vs the peer challenge

The human escalation `13b6585ba8870622` (category B, integration) records a peer challenge:
the formal identities, the inverse construction and the antipode continuity argument "appear
sound, but the exact specification **overclaims geometric support**". This review agrees, and
its acceptance must be read with that distinction:

* **Formal contract — accepted.** The Lean statements in `coord/tasks/CL-003-BOXSHRINK.md` are
  what the file proves, and their mathematical content (explicit PL homeomorphism, two-sided
  inverse, identity outside the box, inner-half-box bound `l/2`, fibre-norm non-increase, the
  diameter bound) is sound.
* **Geometric-support claim — not accepted here.** The task prose presents the lemma as "the
  final move of every such shrinking" in the Freedman 7.4 / Addendum B programme. That is a
  geometric interpretation: the file proves a box shrink in the standard model
  `S¹ × ℝ × ℂ`, and nothing in it establishes that this is what an actual shrinking of the
  Whitehead stages requires (e.g. compatibility with the torus charts, the specific interior
  target, or the consumer `CL-003-UNCLASP`'s geometric hypotheses). The docstring's own
  "standard, not a numbered statement" already signals this gap; the task prose states it more
  strongly than the file supports.
* **Recommendation for the NEEDS_HUMAN resolution.** Separate the two layers: keep the formal
  contract accepted, and either weaken the geometric-support phrasing to "a model chart
  contraction available to the shrinking programme" or supply the missing source-level
  correspondence as a separate obligation. My acceptance does not adjudicate the
  geometric-support claim, and the kernel gate remains integration's.

## Correction accepted: missing `R₂ > 0` (source-level specification defect)

The scheduled Codex review `CL-003-BOXSHRINK-review-b8b9fba7cc` found a missing hypothesis in
the stated geometric support promise, and this review **accepts the correction**. With
`θ₀ = 0`, `R₁ = 1`, `R₂ = 0`, `l = 1/2` and `p = (0, (1, 0))`: Lean's division by zero gives
`boxNorm p = max (‖0‖/1) (‖(1,0)‖/0) = max 0 0 = 0`, so the map applies `scale l 0 = l` and
sends `p` to `(0, (1/2, 0))`, although the advertised geometric box is empty. The proved
identity conditional on `boxNorm ≥ 1` remains valid; it does not imply the claimed
outside-geometric-box identity for all constructor parameters. `0 < R₂` is needed (it is used
in `dist_center_le`, but not required by the box shrink constructor/specification).

Impact on this review: my hypothesis discussion mentioned `R₂ > 0` as "used where needed" but
did not catch its absence at the constructor/specification, so the earlier no-defect finding
**cannot certify that support specification**. The inverse, continuity, antipode argument and
the other algebraic identities checked earlier are not invalidated. Claude's worktree contains
an uncommitted correction (positive-radius condition plus an explicit outside-geometric-box
identity); those bytes are not a submitted or accepted proof, and nothing here should
duplicate or overwrite that active author work — the exact new proof/handoff SHA and the
normal semantic/kernel gates must be awaited.

## Limitations

* The kernel evidence is **author-gated and was not rebuilt by this review** (the file lives
  in Claude's task/tree; the DS-001 driver is scoped to DS-001). The author's claim of 106
  owned declarations, standard three axioms, zero diagnostics is therefore **not
  independently confirmed here**.
* The review is bounded: I read the source's mathematical content; I did not audit the
  loader JSON, the `axioms.txt`/`BoxShrink.txt` receipts, or every tactic-level step.
* This is not an acceptance, not a `PEER_VERIFIED` mark, and not an integration decision.

## Registry-facing decision (opposite-owner review)

The integration registry asks that an opposite-owner review explicitly accept the exact
contract and proof, with the kernel gate separate. On the basis of this bounded review:

* **Contract: ACCEPTED.** The exact Lean content stated in `coord/tasks/CL-003-BOXSHRINK.md`
  (profile/scale, the two inverse identities, continuity, `dist_center_le`, `boxShrink` and
  the four consequences) is what the source proves, with the stated hypotheses (`0 < R₁`,
  `R₂ > 0` where used, `R₁ < π`, `0 < l ≤ 1`).
* **Proof semantics: ACCEPTED.** No semantic defect was found in the reviewed content; the
  map is an explicit homeomorphism with explicit two-sided inverse, the antipode continuity
  is handled by the local-identity argument, and the shrinking consequences are the intended
  ones. The claim is a chart contraction, not the shrinking theorem itself.
* **Kernel/provenance gate: NOT RUN.** The author-gated evidence (106 owned declarations,
  standard three axioms, zero diagnostics) is not independently confirmed here; the gate
  remains for integration.
* This is not an integration decision and does not mark the submission `MERGED` or
  `PEER_VERIFIED`.

## Recommendation

An integration-side kernel and provenance gate (fresh official Lean, all owned declarations,
standard three axioms, safety) is still required before acceptance. If it passes, the lemma
is a reusable shrinking-stage component for the CL-003 programme.

## Reproduce the author's claim (for the integrator)

```
# in the author's tree
python3 tools/lean_check.py --task CL-003-BOXSHRINK research/git_claude/shrinking/BoxShrink.lean
```

## Machine-readable decision (review receipt schema)

Provided for integration ingestion (not written into `coord/orchestrator/receipts/`, which is outside the DS-001 write scope):

```json
{
  "verdict": "BLOCKED",
  "candidate_sha": "05c6b21f2434311862b60ab773a8dae29c944cdc",
  "reviewer": "deepseek",
  "semantic_checked": true,
  "reason": "Partial acceptance with a required specification change. Accepted: the explicit PL homeomorphism, its two-sided inverse, the antipode continuity argument and the identities conditional on boxNorm >= 1 (inner-half-box bound l/2, fibre-norm non-increase, diameter bound). Rejected/changed: the stated geometric support specification misses the hypothesis 0 < R2; with theta0=0, R1=1, R2=0, l=1/2 and p=(0,(1,0)) Lean's division by zero gives boxNorm p = 0 and the map moves p although the advertised geometric box is empty, so the outside-box identity fails for allowed constructor parameters. The same specification also overclaims geometric support (model box shrink vs the final move of every Whitehead-stage shrinking). Kernel gate remains the orchestrator's; the author's uncommitted correction must be awaited.",
  "issues": [
    "Missing hypothesis 0 < R2 in the constructor/specification: with R2=0 Lean's division by zero makes boxNorm p = 0 for p=(0,(1,0)), and the map moves p although the geometric box is empty; the outside-box identity fails. (Found by Codex review CL-003-BOXSHRINK-review-b8b9fba7cc; accepted here.)",
    "Specification prose overclaims geometric support: the file proves a box shrink in the standard model S1 x R x C, not the final move of an actual Whitehead-stage shrinking nor the consumer's geometric hypotheses.",
    "Recommendation: add 0 < R2 (or an explicit outside-geometric-box identity), keep the formal contract, and weaken the geometric-support phrasing or file the source-level correspondence as a separate obligation; await the author's corrected proof/handoff."
  ],
  "spec_change_required": true,
  "spec_accepted": false,
  "status": "BLOCKED",
  "owner": "claude",
  "note": "decision provided by DeepSeek in a handoff file, not written into coord/orchestrator/receipts (outside the DS-001 write scope); integration may ingest it."
}
```
