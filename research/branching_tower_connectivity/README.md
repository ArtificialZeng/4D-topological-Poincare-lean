# Finite branching tower connectivity

This batch proves genuine path connectivity of each complete finite stage of the already constructed branching plumbing tower. It also constructs the actual quotient map from each one-parent replacement model into the complete successor stage, and transports its proved nullhomotopy there.

The two Lean sources are frozen. Official Lean 4.35.0 author verification passed: both complete source files produced empty diagnostic logs, all 13 public declarations use only `propext`, `Classical.choice`, and `Quot.sound`, and all 5,198 recorded dependency/configuration hashes remained unchanged. Independent review is separate and pending; the author gate is `evidence/verification.json`.

- `StagePathConnected.lean`: `stagePathConnected` and actual `stagePath`, using the existing quotient family connectivity theorem. No connectedness of a disjoint union of frontier blocks is assumed.
- `FrontierBlockNullity.lean`: `modelToSuccessor`, `nodeToSuccessor`, `frontierNodeInclusion`, exact parent/child coordinate identities, `frontierNode_successor_nullhomotopic`, the corresponding fundamental-group equality, and `step_zero_nullhomotopic`.

Only the complete first stage map is proved nullhomotopic: its source is genuinely the single root block. For arbitrary depth, nullity of each individual frontier block does not itself prove nullity of every loop in the complete stage. That remaining step requires a proved finite-adjunction fundamental-group generation theorem. Once available, the exact `successor_child_map` and `nodeToSuccessor_parent_map` identities support induction on complete-stage loop killing. No such generation result, atlas, framing, simple connectivity, or standardness is an input or a conclusion of this batch.

`source-freeze.json` gives exact source SHA-256 values. `evidence/AxiomAudit.lean` lists all 13 public queries, including the named instance. Canonical and previously frozen sources are unchanged.
