All three unchanged frozen targets are proved in
`Poincare4D.ActualPrescribedMarkedCore`:

- `givenCompatibleMarkedCoreTarget_holds` fixes the supplied `G` itself.
- `givenNormalizedMarkedCoreTarget_holds` retains the existing `E/V/G/C` witnesses.
- `prescribedMarkedCoreTarget_holds` produces the original normalization once.

Contract: `aa1f5c96ba8468de25c0d296c2ad06b941ec6d86`. Both target modules are
copied byte-for-byte from approved SPEC
`defd5f28f01d2b9bfaaf5b8688e09341a71fa89a`, using its accepted main Target003
and explicit-G GivenTarget002 sources. Both own Target-001 receipts are
successful official435 builds and precede every new proof-module build.
The sealed predecessor `0fc8b958719ceaa85a98ff9f69d2da159143702c` and all
other author scopes are unchanged.

`PrescribedMarkedCoreGiven` proves the explicit-G target first. `G` is an
input to this theorem, so the output core is constructed on that exact
compatible datum. Its only mathematical premises are the supplied actual
map formula, whole-frontier fixed-source-change formula, and canonical signed
transition. The proof installs the finite type of the original packet's
representatives, chooses `n` and `κ`, and sets
`sign j = signs (κ.symm j)` outside the universal positive-`rmax` quantifier.

For every requested positive `rmax`, the proved round-room theorem discharges
the named premise in `originalLensCutBridgeTarget_holds`. That theorem first
chooses the genuine source homeomorphism and then the strict compatible cut
and actual `RealizedCut` on this same `G`. The output retains both complete
boundary-semicircle formulas and the reflected affine formula for every
point in every closed original source room. The selected signs are transported
through `κ.symm_apply_apply`; no new normalization or new sign choice occurs.

The proof calls `markedOriginalCoreTarget_holds` with exactly that `h/G/R`.
It retains its reflected `χ`, both closed-ball transports, zero and conjugation
identities, full inner-disk and outer-sphere formulas, actual `Out/Tr/Loc`,
all displayed component parameter laws, the same `WholeFiniteCutComparison F`,
and `CoreIdentification`. `F.realization_closed` gives the closed embedding;
the original `hcore.2.2` gives the exact core range `d '' complexLens`.
The reflected `χ` and `standardOuter` remain literal in the output.

For every original compact parameter, `all_original_parameters_realized F`
is composed with the supplied equality `G.H = Tn.H ∘ C`. For every original
circle parameter and every closed normal-disk parameter, the marked-core
supplier gives the value of `G.H` at the original `boundaryParameter e`.
`sourcePoint_frontier e he` places its base point on the original frontier.
The whole-frontier fixed-`C` formula then gives the value of the original
`Tn.H` at that same original parameter. This is a full pointwise parameter
identity, using the original supplied `e`, rather than a setwise image claim.

`PrescribedMarkedCoreMain` proves the intermediate by destructuring one
existing `normalizedCompatibleOutput`. It returns exactly its original
`E`, `V`, and `G` together with every old equality, derivative column,
frontier open germ, canonical jet formula, and signed transition, adding only
the same-G marked-core result. It does not choose another compatible datum
or source change.

The raw theorem derives compactness of literal `complexLens` by
`compact_coordinate_preimage isCompact_lens`. The original `e` and
`sourceLensHomeo` transport contractibility of the standard closed disk,
supplying the preconnected instance needed by the existing normalized
producer. It calls `normalizedPrescribedCompatibleTarget_holds` exactly once.
All original `a,b,eta,N,Z,s,epsilon,M,A`, bounds, path formulas, branch/core
identities, chart memberships, and collision formulas are retained. The
same intermediate theorem extends that exact output. The raw target keeps
its original ambient orientation and boundary-comparison inputs; this packet
does not produce or remove those hypotheses.

`PrescribedMarkedCoreComposer.lean` exposes `markedCoreOutput_of_second_stage`
under the same namespace for callers with selected `Z/A`. It calls
`normalizedCompatibleOutput_of_second_stage`, then the same intermediate.
It keeps the selected changes and canonical endpoint equations and does not
invoke the raw normalization producer. No proof here calls
`canonicalMarkedCoreTarget_holds` or
`actualCanonicalPlumbingRealizationTarget_holds`, and no preservation of a
new smaller product domain by `C` is assumed.

`PrescribedMarkedCoreRawConsumer` contains literal expanded signatures for
all three frozen targets. The verifier compares each with its exact frozen
right-hand side, checks that the raw main calls the normalized producer once,
and checks the selected-Z/A composer uses the given-stage adapter.

Accepted official435 checkpoints:

| Checkpoint | Receipt | Exit |
| --- | --- | --- |
| Unchanged full Target | `build/PrescribedMarkedCoreTarget-001.json` | 0 |
| Unchanged explicit-G Target | `build/PrescribedMarkedCoreGivenTarget-001.json` | 0 |
| Same-G core and all original parameter identities | `build/PrescribedMarkedCoreGiven-002.json` | 0 |
| Intermediate and original raw target | `build/PrescribedMarkedCoreMain-001.json` | 0 |
| Selected-Z/A composer | `build/PrescribedMarkedCoreComposer-001.json` | 0 |
| All three exact expanded raw consumers | `build/PrescribedMarkedCoreRawConsumer-001.json` | 0 |
| All-owned std3/safety and exact exports | `build/PrescribedMarkedCoreAudit-001.json` | 0 |

All seven current modules compile through the pinned official Lean 4.35.0
wrapper with `autoImplicit=false`. The all-owned gate scans **21 declarations**,
including 8 generated declarations and every private declaration (none occur).
It permits only `propext`, `Classical.choice`, and `Quot.sound` transitively,
and rejects owned axioms, unsafe, partial, or `implementedBy` declarations.
All three producers, the selected-Z/A composer, and all three raw consumers
are checked and their axiom lists printed. Every check passes.

`FINAL_VERIFICATION.json` binds every current source to its accepted object
and source/log/environment/receipt snapshots. It verifies byte identity of
both frozen targets against the approved specification, both Target-first
build orders, all three literal raw signatures, the one raw normalization
call, the selected-stage composer, complete owned-module inventory, and all
11 named supplier source/object/accepted-receipt bindings and first import
resolution. The source hashes also match the exact named SPEC pins. No
unchanged dependency was rebuilt.

The 8 build attempts comprise 7 successes and 1 preserved failure.
There are 0 compiler warnings and 0 watchdog kills. The longest attempt took
86.09 seconds; peak observed RSS was 4,501,864,448 bytes,
within each 240-second/5-GiB bound. `RUN_ACCOUNTING.json` records the bounded
session.

The failed `PrescribedMarkedCoreGiven-001` attempt is preserved. Lean's
`intro` introduced the target's `let sign` binder as the next local variable,
so the subsequent variable intended as `rmax` had function type. Attempt 002
reduces that exact let expression before introducing `rmax`; no target or
premise changes. The failed diagnostic axiom print contains `sorryAx` from
the unsuccessful elaboration; it is not an accepted proof. Every current
successful producer and consumer passes the final std3 gate. Immutable source,
environment, log, and JSON snapshots remain for every attempt.
`AUTHOR_ACTIONS.json` also records corrected optional read paths; no foreign
source was edited.

No assigned target or consumer has a remaining proof gap. The exact result
is finite marked-neighborhood/core assembly. The closed embedded realization
of the finite quotient has core image equal to the original immersed disk
image; this does not prove that original disk embedded. Further relative
ambient-extension or cancellation applications beyond the exact finite
markings are not asserted. Infinite Casson/design/shrinking standardness,
embedded/disjoint Whitney or DET disks, geometric 2/3 cancellation, the actual
SAME-W product, and the original Poincare theorem remain downstream, as
recorded in `REMAINING_DAG.json`.

All writes are confined to this exclusive new scope. No Git, new model,
foreign write, dependency rebuild, push, or network/account change was used.
No new author commit SHA exists. The exact source/text host inventory is
`HOST_COMMIT_FILES.txt`, bound by `MANIFEST.sha256`; compiled objects stay
local. The coordinator is requested to host-commit that inventory.
