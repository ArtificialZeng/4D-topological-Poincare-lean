# LEAD-CX-H1-I1 report — AUTHOR COMPLETE

Proved the exact frozen endpoint `Poincare4D.H1.improveTarget_zero_holds : ∀ R : OriginalRealization U, improveTarget R 0`, with precisely the ambient assumptions of H1Target. No added geometric input. This is only §10 H1 leaf I1. The original `poincare_4d_topological` remains INCOMPLETE.

## Delivered items

1. `PLAN.md`: exact final statements for I1a–I1d, field names, and reduction.
2. `source/H1I1Components.lean`: each original closed-tail component is clopen; finitely many representatives exhaust all compact components; their locus `deletedSet` is closed and compact. The retained set is exactly the tail minus this locus, is closed, contains a sufficiently deep original tail, and satisfies `Inv1` / `InvUpTo 1`.
3. `source/H1I1Defining.lean`: `retained_neat` constructs all seven `NeatFrontier` fields on this literal retained set, including ambient/bottom/top regularity.
4. `source/H1I1Target.lean`: the exact endpoint, using `RevH1.improveTarget_of_stageFree` (identity selection).
5. `source/H1I1Audit.lean`: throwing exact-type/provenance, owned safety, axiom, and explicit constant-closure audit.

## Construction

For original tail `A = {level k ≤ R.function}`, use the existing actual instant push to prove every component clopen and the retained locus clopen relative to A. The deletion supplier bounds the closure of the retained complement by a compact region. Hence the closed compact-component locus is compact; an open cover by components gives finitely many representatives. This supplements, and supersedes, the initial progress note that left the finite enumeration unasserted.

Take a smooth cutoff χ with values in [0,1], zero near the retained closed set and one near the deleted closed set. If m bounds R.function on the latter, put `M = max 0 (m - level k) + 1` and `ρ = R.function - M*χ`. Then `{level k ≤ ρ}` is exactly the retained set. Every point at the new defining level lies in the retained set, where ρ agrees locally with the original function. Local equality preserves the critical-point predicate, including after restriction to either end.

For the stage-free reduction choose `k = lo+1`, obtain a sufficiently deep b with `hi ≤ b`, and use the retained k-tail. Its lower and upper sandwich laws give the frozen outside-band equality, with `sel = id`. Compactness of intrinsic retained components would imply compactness of their ambient images, contradicting the original deletion supplier.

## Official Lean 4.35.0 receipts

| Module | Final receipt | Exit |
|---|---|---:|
| H1I1Components | build/H1I1Components-002.json | 0 |
| H1I1Defining | build/H1I1Defining-002.json | 0 |
| H1I1Target | build/H1I1Target-002.json | 0 |
| H1I1Audit | build/H1I1Audit-001.json | 0 |

The final three proof modules were built in dependency order. Earlier official 001 receipts are preserved; every official attempt exited 0. Final source, snapshot, object, log and environment hashes were checked against their receipts. Every build stayed within 240 seconds / 8 GiB / 8M heartbeats.

The audit passes exact frozen type and H1Target provenance; 24 owned constants including one audit witness are safe and depend only on `propext`, `Classical.choice`, `Quot.sound`. The explicit walk checks 59,247 root-closure constants and 59,253 all-owned closure constants, throwing on unknown constants and nonstandard axioms. Supplier objects were reused, not independently rebuilt or reviewed here.

Probe failures preserved in dev/probe/runs/: Components 4, Defining 3, Target 1, Audit 1; two additional inspection probes failed only on API discovery. All remain below strike limits, even charging both inspection failures to Components. `dev/probe-ledger.json` preserves the run ledger; `dev/verification.json` binds the final receipts and named suppliers. Probe logs are development records, not official evidence.

No Git mutation, external dispatch, subagent, network, install, environment/toolchain edit, or off-scope write was performed. Frozen supplier sources remain read-only. No independent review is claimed. Stop here for Claude to review and integrate this leaf.
