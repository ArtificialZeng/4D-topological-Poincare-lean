# CompactImmersion type-annotation compatibility delta — PASS

The exact source change is archived in
`evidence_compatibility_delta/compatibility.patch`. Reversing precisely this
one callback annotation and line wrap reconstructs the previously independently
reviewed source **byte for byte**, verified by its SHA256:

* Previous: `e5eff644badafd85959e3e15d344641d574c350d85d4f89dce6de5c15618fb64`.
* Current: `e97ce27bf0fce4d70a917099f9e1df9e12b3cc90c5e5f4f4ff042f0a4b92c54d`.

At the continuity-of-evaluation proof, the former callback
`fun _ hp ↦ hp.1` now explicitly states `p : X × E` and
`hp : p ∈ s ×ˢ sphere (0 : E) 1`. Both versions prove the same required
set-membership implication: the first projection belongs to `s`. These are
lambda-binder annotations on the existing proof witness, not new hypotheses
of a theorem. No statement, conclusion, constant choice, estimate, later
proof step, import, or global option changed. No defect was found in this delta.

Independent official Lean 4.35 run `83064` completed successfully: current whole
source fresh compile, exit 0, empty diagnostic log; all four public theorems
individually queried and their full types printed; only `propext`,
`Classical.choice`, and `Quot.sound`. The 3957 actual recursive source headers
and five environment/configuration/checker files (3962 tracked hashes) remained
unchanged throughout this new gate. No project/reference path is present.
Existing Mathlib objects were reused. See
`evidence_compatibility_delta/verification.json`, `AxiomAudit.lean`, its logs,
and `delta.json`. Before/after source snapshots are retained in that same
directory. The author source was not edited by this reviewer.

This review verifies the exact patch and its Lean 4.35 compatibility. Root's
latest-Mathlib Lean 4.36.0-rc1 compilation is separate evidence and is not
claimed as independently rerun here.

## Prior evidence and downstream boundary

All prior evidence and reports remain preserved. The first `evidence/` result
proves the previous source hash. `evidence_self/` freshly compiled the prior
`CompactImmersion` prerequisite when validating its two own sources, and
`evidence_reusable/` recorded the prior foundation source/cache snapshot for
the actual geometric consumer. Those records remain valid evidence for their
recorded snapshots; their old `hashes_unchanged` fields must not be presented as
checks of the current changed dependency source.

The four public interfaces and mathematical proof remain the same. The direct
downstream source affected by the new dependency hash is `Applications`, and
then its actual `ReusableFiniteWhitneySelfPosition` consumer. The final
`CompactSelfIntersections` source itself imports `FiniteRegularFiber`, not
`CompactImmersion`; its proof is unchanged, although the combined earlier
two-source gate also tracked the old `CompactImmersion` prerequisite for
`Applications`. No old consumer source has changed. A future consolidated
release should record the new dependency hash and, when making an exact
new-chain compilation claim, rebuild those small consumers against the new
object. This delta does not assert that such a downstream rebuild has already
occurred, nor require a large project rebuild to establish the current result.

Subsequent author evidence was inspected at
`research/mathlib_foundations/verification-consumer-final/verification.json`:
`pass = true`, current `e97ce…` foundation hash, fresh consumer compile with
empty log, one terminal query using only the standard three axioms, and
`verification-435/objects` preceding the cached geometric prerequisites. That
separate final author run records the updated downstream chain. It complements
this independent single-source delta gate; it is not represented as another
independent consumer rebuild performed by this reviewer.
