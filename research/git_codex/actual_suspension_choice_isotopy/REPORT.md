# Completed actual suspension choice homeotopy

Status: AUTHOR_COMPILED_SOURCE_BOUND_STD3_NOT_INDEPENDENT_REVIEW. Completed 2026-11-05T01:46:00.669066+00:00. All seven final modules have actual successful zero-warning official receipts. Final Git publication belongs to root and is pending in this handoff. The original theorem remains unproved.

Import `SuspensionChoiceIsotopyMain`. Namespace: `Poincare4D.ActualSuspensionChoiceIsotopy`.
Public exact producers:

- `actual_suspension_partial_slice : partialSliceTarget`
- `actual_suspension_choice_isotopy : choiceIsotopyTarget`
- `actual_suspension_choice_nonpositive : choiceNonpositiveTarget`

Each has a public `_literal` theorem with the entire contract expanded, including both partial-slice properties in the choice contract. The concrete witnesses `actualPartialSlice`, `actualChoice`, `actualZeroChoice` and `actualNonpositiveChoice` are public.

## Actual partial spatial slices

For every s in the unit interval, `actualPartialSlice S s` is a genuine homeomorphism of the entire original native W. Its forward map is fst(S.dynamics.flow(x,s)(1-s)); its inverse is fst(S.dynamics.flow(y,1)(s-1)). Both evaluation families are jointly continuous. Time zero is exactly S.endpointHomeomorph and time one is exactly the identity. Both physical-end membership equivalences hold for forward and inverse, and both are spatially fixed outside the actual S.active.

The two inverse laws are proved from the actual dynamics: active forward points use existing arbitrary-start time_from_active, active backward points use existing time_backward and confinement, and the flow group law gives the inverse. Off-active points use existing spatial_stationary_outside for arbitrary starting parameters and times. No whole-strip unit-speed or trapped-trajectory premise is added, and no ODE or completeness theorem is reconstructed.

The full zero correspondence H(hS_s(x),1)=0 iff H(x,s)=0 is proved in both directions. Forward zeros use root's zero_from. Backward zeros use scalar_zero_of_band_derivative on the actual real interval [s-1,0], existing time_backward_bounds and the genuine initial H(y,1)=0. This includes s=1. The correspondence is not an assumed inverse/zero certificate.

## Whole ambient and literal zero-level comparison

For SAME H and two actual GeneralComparisonSuspension choices S and T with independently quantified epsS and epsT, `actualChoice S T s` is hT_s after hS_s inverse on the entire W. It and its inverse have jointly continuous evaluation, full literal two-flow physical formulas, both physical-end equivalences, exact time-zero composition S.endpointHomeomorph.symm.trans T.endpointHomeomorph, and exact time-one identity.

The family is fixed outside S.active union T.active, whose compactness is supplied internally by their actual active_compact fields. It satisfies H(C_s(x),1)=0 iff H(x,1)=0 at every time and every original spatial point. Its restriction `actualZeroChoice` is a genuine homeomorphism family of the literal final-zero subtype with joint forward/inverse continuity, inherited exact point/inverse formulas, exact endpoint composition on values and time-one identity.

The public construction retains S and T; it does not select, replace or rebuild either suspension. It uses no special radial provider. Root's next original application can supply the already existing special radial T for the SAME normalized H and evaluate the exact time-zero composition on every original marked-source point. That original marked-source application is distinct from this generic scope.

## Independent nonpositive leaf

`actualChoice_nonpositive_iff` proves H(C_s(x),1)<=0 iff H(x,1)<=0. The proof composes the actual joint ambient family with smooth H, uses C_1=id and the proved all-time zero iff, and applies the real intermediate value theorem to exclude a sign change. No no-crossing/sign/sublevel-success premise is supplied. The concrete C is the same `actualChoice` as in the mandatory whole-W/zero construction.

`actualNonpositiveChoice` gives a genuine jointly continuous forward/inverse homeomorphism family on the literal final nonpositive subtype, full physical value/inverse formulas, the same exact time-zero endpoint composition and time-one identity. The separate frozen choiceNonpositiveTarget is completely proved.

## Official compilation and complete declaration audit

| Module | Selected official receipt | Exit | Warnings |
|---|---|---:|---:|
| SuspensionPartialSliceTarget | SuspensionPartialSliceTarget-001.json | 0 | 0 |
| SuspensionChoiceIsotopyTarget | SuspensionChoiceIsotopyTarget-002.json | 0 | 0 |
| SuspensionPartialSliceCore | SuspensionPartialSliceCore-002.json | 0 | 0 |
| SuspensionChoiceIsotopyCore | SuspensionChoiceIsotopyCore-001.json | 0 | 0 |
| SuspensionChoiceNonpositive | SuspensionChoiceNonpositive-001.json | 0 | 0 |
| SuspensionChoiceIsotopyMain | SuspensionChoiceIsotopyMain-001.json | 0 | 0 |
| AuditSuspensionChoiceIsotopy | AuditSuspensionChoiceIsotopy-001.json | 0 | 0 |

Audit result: ALL 59, private 0, generated 5, actual producer/literal declaration closure 52344, required actual suppliers 35, exact frozen target constants 3 in two raw files, full expanded literals 3. The all-owned check includes every private/generated declaration and rejects own axioms, unsafe/partial/implementedBy declarations and nonstandard axioms. The actual producer/literal closure uses only propext, Classical.choice and Quot.sound. The gate structurally checks each public exact target type, checks each full literal definitionally against its frozen raw, requires actual time/zero/group/continuity/ends/compact/subtype/IVT suppliers, and rejects special radial replacement producers in the actual closure.

| Module | Current source SHA-256 | Current object SHA-256 |
|---|---|---|
| SuspensionPartialSliceTarget | `ed45f910181cc1b88ce4a84c1d213846bd592395afd7c3c4c7091354e96a21b7` | `203267c214a952acdedde605ef42ec91a8da691ac4ece4d072ffaf1ff5e953c6` |
| SuspensionChoiceIsotopyTarget | `273035df96c3f4ea781ffc19605ed67d0db93f30a16f769aca5182cb4a84c45b` | `b55bcf28f4ad58f6d62fcb31d70170c4a5fd28f5dd69f140859dcea18c3f07eb` |
| SuspensionPartialSliceCore | `42b1649f372f4aaf368c7d5cc96689c58e2a8928c5fc0155e800567af334a318` | `c4cc11b5ce5b7d35753eaf6feb21267d6a01a5d86d777702775cb74402bc5d65` |
| SuspensionChoiceIsotopyCore | `2e63182262760778fd486ab4288cc4c2f6a9fb89d9219bcb521dd673e534cb6d` | `5c19c89086b4fe27cfac9ac4387a3bef7cb5ef6560cc70ae1e72d95b8a311e34` |
| SuspensionChoiceNonpositive | `9998eca8b8abae4bf17ad48b3000326120ba5c45c51b51bb9cdd8567f999b609` | `5b90a2af7c91b599f392e6c02a7f8d985ba49e71642736c15662dae10f0fc2eb` |
| SuspensionChoiceIsotopyMain | `e026551cf96129ea5fb8f9561da93bec1748fdf2077fd7574091bc29b4e3e0b0` | `b94ef5596d27a2096b3a546fe7a71352e14a82737f88806a0d1224ed75bd19a7` |
| AuditSuspensionChoiceIsotopy | `293e2617e78ebbc9dc2941ca84181ef647aacdf2d8fbb9ccdf09ff87e6606627` | `ea6e839afdc2e9adce2ff66889be786cf4463fb271a4a0b1947d4c8d4d3f210d` |

Nine official compiler calls, two failed attempts, zero guard hits and zero source changes during any build. The successful final seven modules are all zero-warning. The histories are retained: ChoiceTarget001 lacked explicit product domains in four subtype joint-continuity lambdas; only those type annotations were corrected for ChoiceTarget002. PartialCore001 used an ext tactic that descended through the native W subtype in two endpoint goals and omitted the actual interval lower bound hu.1 in one arithmetic step; PartialCore002 corrected those proof steps. No repeated unchanged failure, guard increase, linter suppression or mathematical success assumption was introduced. All failed source snapshots, logs, environment snapshots and receipts remain.

Observed actual PIDs are recorded, rather than invented for unsampled builds: raw Partial001 wrapper82797/Lean82801; raw Choice001 wrapper82881/Lean82883; raw Choice002 wrapper82986/Lean82990; PartialCore001 wrapper84889/Lean84892; final Audit001 wrapper85906/Lean85908. All exited. No own compiler remains.

## Frozen environment and source binding

Root raw freeze ACK: C bdd780138317a5bc7f2de5783fe6e2480973f962 / I a5b746ca76ad773915c48d3663b0b942c64c21cf. Both raw source/object bytes remain fixed. Own environment SHA-256: `2757b96af42129e445bb9d93d6ef610ff166b3226fa7871b5866404c7d1ecb62`; exact immediate actual_suspension_zero_finish parent SHA-256: `38ad40b8653daeaa1fbeac3cc5a2b6a046d42ceb1d74f32a94cd41d6bf01ffd7`. Only own objects/source were prefixed to the entire parent LEAN_PATH. No new provider or alias change was needed. Inherited finite protections remain 240 seconds, 8 GiB RSS, 8,000,000 heartbeats and the fail-closed RSS sampler.

The no-Git/no-network/no-compiler source binder actually passed. VERIFICATION.json SHA-256: `1752865f2f9772a09fa963d094ef85a437c8c60391c4101030922eac812242ee`. It binds all seven current own source/object/log/snapshot/receipt/environment/driver sets, all nine attempt histories, both frozen raws, exact parent bytes/prefix, aliases and the inherited first-provider pin record. It records seven selected external API provider modules and two selected Mathlib source/object rows.

Five General* provider receipts are legacy: GeneralComparisonSuspension, GeneralScalarTraces, GeneralSublevelTransport, GeneralSuspensionDynamics and GeneralTimeTracking. Their current source equals the recorded successful source hash and previously Git-verified source bytes; their current inherited first objects are independently pinned. Their missing historical object digests, source snapshots, exact driver and immutable environment evidence remain explicit per-provider limitations. No fresh source-to-object equality is fabricated. ZeroFinishCore has exact modern source/object/log/environment/driver binding and its root-reported published C22c2f05102c64693186bc0d6e30c0d3795d40f57 provenance is retained.

For inherited ScalarBandSign, the exact prior independent periodic014 fresh-object evidence was revalidated: current and historical sources, source-before/after hashes, actual first object, successful command/output hashes, empty log and all frozen evidence digests. That historical independence applies only to this provider. The two Mathlib modules, Homeomorph.Lemmas and Order.IntermediateValue, have primary installed-source and actual inherited-object hashes recorded independently; there is no new library rebuild or historical source/object equality claim.

This is the author's actual compilation and source-bound audit, not an independent review or independent recompilation of this scope. The frozen raw-phase records remain historical; this final report records completion after the explicit raw ACK. Root alone performs final Git publication. Mathematical source and objects have remained fixed since their success notices and the public Main was released for consumption. Old scopes, parent sources, library, caches, aliases and shared state were not edited.

## Scope boundary

This is an explicit TOP ambient homeotopy with actual inverse families on entire W and induced literal final-zero and nonpositive homeomorphisms. It assumes no smooth ambient isotopy or isotopy-extension theorem. It does not itself build/reselect special T or complete the original marked-source/coorientation application. Native normal-product/frame/role/orientation comparison, cellular zero-unit, Whitney cancellation and the full original theorem remain distinct work.
