# LEAD-CX-TRIAD-R51

Author verification of the sided §10 contract, under Claude's leadership. The original theorem `poincare_4d_topological` is INCOMPLETE. This package does not prove it.

## Delivered mathematics

1. `source/TriadContractR51Target.lean` is frozen by `TARGET_FREEZE.sha256`. It imports R5 unchanged. `TriadContractR51.Sides` extends R5's side data with exactly one new field, `product_bottom`: for every `x : side ∩ lower`, `product ⟨x.val,x.property.1⟩ = (x,0)`. `OneTriad51` retains all 34 R5 field names, reusing the original end collars, regular realizations, side-collar compatibility and horizontal compatibility. Its side data carry the new normalization. The module and structure docstrings explicitly say "sided §10 contract, not a general triad contract". No normalization of the upper edge or pointwise fixation of regular transports is imposed.

2. `source/TriadR51Instances.lean` reuses R5's actual `P = [0,1] × S³` and `X = P × [0,1]`. `Cylinder.noHandles51` supplies all contract fields. `noHandles51_boundary_zero`, `noHandles51_side_nonempty`, `noHandles51_nonempty` and `noHandles51_no_handles` prove the indicated statements. This is a no-handle example, not a cancelling-handle-pair construction. The R5 product already has normalized bottom coordinates; only that identity is newly proved when promoting its side data.

3. `source/TriadR51Lemmas.lean` defines the forgetful map `OneTriad51.toOneTriad5`. All data are retained; only the new normalization field is forgotten. Boundary and side preservation are proved by reflexivity.

   M2 is made precise in three general lemmas. `Sides.initial_mem_iff_filtration_base` says that, for `a` on the initial lower face, membership in `initialSide` is equivalent to membership of `(Filtration.initialProduct a).1.val` in the final side. `Sides.initialSide_inter_lower_eq` gives the same statement as a set equality. `Sides.initialProduct_base_eq` uses M1 to show that the initial side-product base and the filtration-product base agree on that lower edge. The auxiliary `initial_mem_iff` identifies stage-side membership with membership of the composite characteristic inclusion in the final side.

   Scope of M2: these general statements explicitly retain the initial-lower-face hypothesis. A general equality on the whole initial stage is not proved here; the filtration product is not explicitly tied to the stage-side product away from that face. In the actual cylinder instance the stronger whole-stage equality is proved as `Cylinder.noHandles51_initialSide_eq`, with no lower-face hypothesis. No new whole-stage compatibility field was silently added to the contract.

4. `source/TriadR51Audit.lean` imports the independent review checks and exercises them through the forgetful map: disjoint faces and nonempty lower/upper edges persist for arbitrary `OneTriad51`. It proves that forgetting the promoted cylinder recovers exactly R5's `noHandles5`. Its throwing audit checks the exact instance, zero-boundary and nonempty-side types, inventories of the new side fields and all triad fields, proved M2 declarations, absence of derived maps among contract inputs, every owned declaration (including generated/private declarations), and the full transitive axiom closure.

## Validation

Lean is invoked only through the prepared `python3 environment/build.py <Module>` wrapper (official Lean 4.35.0; 240-second / 8-GiB caps). No new probe run was needed. Receipts, source snapshots and logs are in `build/`.

Final official receipts (all source/snapshot/log/object/environment hashes checked):

| Module | Receipt in `build/` | Exit |
|---|---|---|
| `TriadContractR51Target` | `TriadContractR51Target-001.json` | 0 |
| `TriadR51Instances` | `TriadR51Instances-002.json` | 0 |
| `TriadR51Lemmas` | `TriadR51Lemmas-003.json` | 0 |
| `TriadR51Audit` | `TriadR51Audit-001.json` | 0 |

Throwing audit: **PASS**, 133 owned declarations (91 target, 31 instances, 8 lemmas, 3 audit consumers), 46,182 constants in their dependency closure, exactly `Quot.sound`, `Classical.choice`, `propext`. Every attempt stayed within the prepared watchdog caps. The audit also reports one harmless unused-section-variable warning. `build/VERIFICATION.json` records the final hash checks and exact successful receipts.

Historical receipts are retained. `TriadR51Lemmas-002` failed with exit 1 because `omit ... in` was placed after a docstring; this syntax change was removed, and receipt 003 passed. The final lemmas retain two harmless unused-section-variable warnings. No mathematical proof failure was hidden.

`build/SOURCE_CHECK.json` records forbidden-source-token checks. `build/READ_ONLY_BASELINE.json` records hashes of the original R5 target/freeze and the prepared environment/probe scripts. The frozen target and final successful source/snapshot/log/object hashes are checked against their receipts. No files outside this scope, Git state, environments or toolchains were modified. No sub-agents, network or installations were used.

## Mathematical boundary

This is a contract normalization and its actual no-handle product inhabitant, plus derived compatibility lemmas and an R5 forgetful map. It supplies no literal meeting-face chunk identification, cancelling-pair construction, ambient export smoothness, class-to-tail realization, handle cancellation, proper product assembly or proof of the four-dimensional topological Poincaré theorem. The independent R5 review's other export-side obligations remain unchanged.
