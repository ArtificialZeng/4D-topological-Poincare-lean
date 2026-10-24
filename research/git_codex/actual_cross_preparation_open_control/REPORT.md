# Compact cross-disk preparation with arbitrary compact-open control

Task: CX-RESUME-CROSS-PREPARATION-OPEN-CONTROL (integration dff78b219). Author: Codex proof engineer. Worktree: codex-3; branch: agent/codex-3. Target frozen and officially compiled in 1207503b2 before the proof.

## Result and actual consumer

`CrossOpenMain` supplies, in `Poincare4D.ActualCrossPreparationOpenControl`:

- `fixedSheetRetainingOpenControlTarget_holds`;
- `finiteFixedSheetsOpenControlTarget_holds`;
- `compactCrossDiskOpenControlTarget_holds`;
- literal full-type `compactCrossDiskOpenControl_raw`.

The exact original finite compact-plane preparation hypotheses and same-beta conclusions remain. The only additions are arbitrary sets B/O, `IsCompact B`, `IsOpen O`, initial `MapsTo d B O`, and final `MapsTo beta B O`. B need not lie in S or U and need not be disjoint from C. There is no input perturbation parameter, attained mixed transversality, or finite hit list.

This is the producer requested for original-C3 annular protection: root can take B to be a compact annular band and O the open complement of the actual opposing image while independently requiring C subset U. This producer does not instantiate or prove that actual geometric avoidance.

## Construction

The original one-step proof is extended inside its actual master-family construction. Joint smoothness holds on the parameter ball times the entire source, so joint continuity is available at every point of arbitrary compact B, without a B-subset premise. Compactness and openness give a parameter neighborhood on which the same family maps B into O. The new parameter radius is `min (min thetaBoundary thetaOldMixed) thetaOpen`. The original `fixedSheetFiniteChoiceTarget_holds` performs its actual Sard selection within that smaller positive ball.

The chosen beta consequently retains all original smoothness, rank, interior, self-transversality, triple exclusion, boundary cleanliness, actual relative replacement and old/new fixed-sheet conditions, together with open control. The finite-sheet induction passes this invariant through every step and concatenates the same actual relative replacements on U. The unchanged compact-plane-to-sphere-cover argument gives actual finite hit sets.

The existing `ActualRankTransverseStep.eventually_compact_open_constraint` is specialized to one Ambient parameter type. `eventually_compact_open_constraint_parameters` states its same compact-open argument for an arbitrary parameter topological space, and applies directly to `Parameters n`. It consumes `IsCompact.eventually_forall_of_forall_eventually`; no new topological hypothesis is added.

## Source correspondence

The original target and proof construction are read-only suppliers in codex-desk/research/git_codex/actual_compact_cross_disk_preparation/source: FiniteProtectedSheetsTarget, FixedSheetRetainingCore, FiniteProtectedSheetsCore, CompactCrossDiskCore and CompactCrossDiskBridge. This scope extends that construction without modifying those files. CrossOpenTarget records all original quantifiers and fields, with the explicit B/O additions. In particular, relative replacement is still with respect to the original d and original U.

## Verification

Official Lean 4.35 builds Target001, Step001, Finite001, Core001, Main001 and Audit001 all exit 0 with zero warnings. Source-bound receipts and immutable source snapshots are in build/. No proof attempt failed.

The gate audits all 11 owned declarations (0 private, 2 generated), with only propext, Classical.choice and Quot.sound. No owned axiom, unsafe, partial or implementedBy override is accepted. The terminal closure has 51,717 constants and no unsafe declaration; five pre-existing core implementation annotations are reported. Nine genuine construction suppliers are checked, including compact-open stability, actual Sard choice, generic/mixed stability and the real compact sphere cover. All three producers have their exact frozen target types; Main contains a literal raw consumer. The three old conclusion-only producer theorems are explicitly absent from the terminal closure, so their weaker output was not used to infer the new open condition.

See VERIFICATION.json for source/log hashes and exact receipts. This is author compilation and scope verification, not independent semantic acceptance.

## Honest remaining obligations

Root must instantiate the actual original cap, prove its annular avoidance and compact opposing-image coverage, and discharge every still-explicit original genericity premise using actual suppliers. This result neither constructs those inputs nor proves the complete original C3, Whitney disks, DET, Casson standardness, or the Poincare theorem.
