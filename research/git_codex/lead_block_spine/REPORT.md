# LEAD-CX-BLOCK-SPINE report

2026-11-12, Asia/Kuala_Lumpur. Author-compiled delivery under Claude's leadership.

## Milestones

| Milestone | Status | Evidence |
|---|---|---|
| M0 | DONE | NOTES.md and required simultaneous-import probe, run 002, exit 0 |
| M1 | DONE | ZeroRelative-001, exit 0, all seven fields of the literal zero-kink block |
| M2 | DONE | PositiveGeometry-001, exit 0, every finite n and sign family |
| M3 | DONE | SpineRelative-001, exit 0, every sign family on Fin 1 |
| M4 | DONE | BlockSpineInstances-001, exit 0, every finite n and sign family |
| Exact-type and safety audit | DONE | AuditBlockSpine-001, exit 0, 158 owned declarations |

## Delivered instances

The final entry point is `source/BlockSpineInstances.lean`. The structure constant is the original `Poincare4D.PlacementContract.BlockSpine` from imported module `PlacementGeometry`.

```lean
Poincare4D.BlockSpineInstances.blockSpineZero
  (s : Fin 0 → Bool) : Poincare4D.PlacementContract.BlockSpine s

Poincare4D.BlockSpineInstances.blockSpineOne
  (s : Fin 1 → Bool) : Poincare4D.PlacementContract.BlockSpine s

Poincare4D.BlockSpineInstances.blockSpine
  {n : ℕ} (s : Fin n → Bool) : Poincare4D.PlacementContract.BlockSpine s
```

Each instance supplies collapse, cylinder, core_eq, boundary_eq, corner_eq, projection_edge, and negative_eq with their frozen statements. The corner theorem and closure description are separately available in `PositiveGeometry` as `positive_eq_model`, `positive_local_iff`, `positive_outside_iff`, and `corner_eq`, in namespace `Poincare4D.BlockSpineConstruction`.

## Construction and verification

For M1 the outside inclusion is a homeomorphism and the actual positive face is its normal rim. The collapse retains the base coordinate and sets the normal coordinate to zero. The cylinder coordinate t scales the normal coordinate by t. The proof identifies the convex outer corner and the full negative solid torus.

For finite signed kink blocks the collapse is the boundary restriction of the existing actual retraction. The cylinder map is its explicit homotopy restricted to the actual positive boundary, with reversed homotopy time. At the actual radii r=1/8 and R=1/4, its boundary restriction has the lead's stretch μ(ρ)=2(ρ-r). Both local coordinates receive the same rule. `LocalCylinder` proves the radius formulas and minimum output radius t*r. `LocalCylinderInjective` proves time recovery and injectivity at positive time. `LocalCylinderCover` constructs preimages for every point of the cross away from the axes, including the open bidisk. `ActualLocalCylinder` transports these facts through the actual signed plumbing charts.

`CylinderPieces` descends the compatible normal/minimum-radius height to the literal finite quotient. `CylinderInjective` proves the mixed local/outside case using the actual port relation and the injectivity of the two port maps. `CylinderSurjective` covers all original local and outside representatives, with axis and zero-normal points supplied by the actual core. The continuous bijection is promoted to a homeomorphism using compactness and Hausdorffness in `SpineRelative`. The whole negative-cylinder equation follows from the exact inverse-image conditions on the positive and core pieces. This supplies an independent bijectivity argument for the boundary-cylinder map.

The existing SDR already has the required boundary stretch because R=2r. This implementation reuses that explicit formula. Every cylinder identification is proved from local formulas and the actual quotient identifications.

## Official receipts and line counts

Every command was `python3 environment/build.py <Module>`, executed from this scope. Every official build has exit code 0, with no watchdog termination. Every receipt's source, snapshot, log, object, and environment hashes were rechecked against current files. Source hashes before and after each build agree. The 17 Lean source files contain 1595 lines in total.

| Module | Receipt | Exit | Lines |
|---|---|---|---|
| `ActualCoreMembership` | `build/ActualCoreMembership-001.json` | 0 | 50 |
| `ActualLocalCylinder` | `build/ActualLocalCylinder-001.json` | 0 | 67 |
| `AuditBlockSpine` | `build/AuditBlockSpine-001.json` | 0 | 54 |
| `BlockSpineInstances` | `build/BlockSpineInstances-001.json` | 0 | 26 |
| `CylinderInjective` | `build/CylinderInjective-001.json` | 0 | 138 |
| `CylinderPieces` | `build/CylinderPieces-001.json` | 0 | 115 |
| `CylinderSurjective` | `build/CylinderSurjective-001.json` | 0 | 70 |
| `LocalCylinder` | `build/LocalCylinder-001.json` | 0 | 129 |
| `LocalCylinderCover` | `build/LocalCylinderCover-001.json` | 0 | 90 |
| `LocalCylinderInjective` | `build/LocalCylinderInjective-001.json` | 0 | 62 |
| `PositiveGeometry` | `build/PositiveGeometry-001.json` | 0 | 168 |
| `SpineCandidate` | `build/SpineCandidate-001.json` | 0 | 77 |
| `SpineRelative` | `build/SpineRelative-001.json` | 0 | 102 |
| `ZeroBijective` | `build/ZeroBijective-001.json` | 0 | 121 |
| `ZeroCoordinates` | `build/ZeroCoordinates-001.json` | 0 | 119 |
| `ZeroGeometry` | `build/ZeroGeometry-001.json` | 0 | 124 |
| `ZeroRelative` | `build/ZeroRelative-001.json` | 0 | 83 |

The compiler reports Lean 4.35.0 Release, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, arm64-apple-darwin24.6.0. The version command exited 0. The prepared environment and 240-second / 8-GiB limits were preserved.

## Audit

`AuditBlockSpine` throws on a missing owned module or constant, a disallowed owned declaration, an axiom outside the three standard ones, changed BlockSpine module provenance, or a delivered type differing from the exact expected quantified BlockSpine type. It checks private/generated declarations as recorded by the imported modules. The conclusion head and sign argument are also checked explicitly.

Official output includes `BLOCK_SPINE_ALL_OWNED_COUNT 158` and `BLOCK_SPINE_EXACT_TYPE_STD3_PASS`, followed by the three delivered instance names. Each instance's transitive axioms are exactly `[propext, Classical.choice, Quot.sound]`. A separate probe, run 046, verifies that the audit module itself contributes zero persistent constants and prints `AUDIT_MODULE_SAFE_STD3_PASS`, exit 0.

## Failed attempts

Failed official builds total 0. Failed probes total 26. The largest module-specific failed-probe count is 4. All failed attempts are retained in `dev/probe/runs/`, with their source snapshots and last errors. The final version of each source module has an official passing receipt.

The archive contains one prepared import probe, run 001, before this execution. The required first execution of Imp is run 002. Archive totals are 46 probes, 20 passed and 26 failed. This execution accounts for 45 probes, 19 passed and 26 failed.

| Probe module | Passed | Failed |
|---|---|---|
| `Imp` | 2 | 0 |
| `ZeroGeometry` | 1 | 4 |
| `ZeroCoordinates` | 1 | 1 |
| `ZeroBijective` | 1 | 1 |
| `ZeroRelative` | 1 | 1 |
| `PositiveGeometry` | 1 | 1 |
| `SpineCandidate` | 1 | 3 |
| `LocalCylinder` | 1 | 4 |
| `LocalCylinderInjective` | 1 | 1 |
| `LocalCylinderCover` | 1 | 3 |
| `ActualLocalCylinder` | 1 | 0 |
| `ActualCoreMembership` | 1 | 1 |
| `CylinderPieces` | 1 | 3 |
| `CylinderSurjective` | 1 | 0 |
| `CylinderInjective` | 1 | 2 |
| `SpineRelative` | 1 | 1 |
| `BlockSpineInstances` | 1 | 0 |
| `AuditBlockSpine` | 1 | 0 |
| `InspectAudit` | 1 | 0 |

The failed probes concern elaboration, projection reduction, theorem names, local scalar normalization, and proof syntax. There is no remaining failed module or unproved leaf in this delivery. No official build or probe exceeded the supplied watchdog limits.

## Remaining project obligations

Theorem 5.1, multi-stage SpineData/lowerSpine producers, piecewise smoothness and rounded compatibility, compatible smooth six-stage assembly, and Casson-handle results remain open outside this delivery. The original `poincare_4d_topological` remains incomplete. Independent lead acceptance of this new delivery remains pending.

All writes stayed inside the authorized scope. Existing sources, external worktrees, leadership state, Git state, configuration, and environment were preserved. No sub-agents or external messages were used.

## File integrity

HANDOFF.md includes the scoped file hashes available at handoff generation. FILES.sha256 is the final detached SHA-256 inventory, including HANDOFF.md and REPORT.md. The inventory excludes its own file to avoid self-reference. It can be verified with `shasum -a 256 -c FILES.sha256` from this scope.
