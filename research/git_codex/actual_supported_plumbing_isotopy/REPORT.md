# Actual supported plumbing normalization — compiled packet

Dispatch reported by the human: `27e6fcebdc9ba5391291109d3f85bb19cc6bffc5`.
Owner CLI4; exclusive scope `research/git_codex/actual_supported_plumbing_isotopy/`.
All three assigned local normalization stages are proved and compiled. The original
4D theorem remains incomplete. No Git, model dispatch, push, or foreign write was used.

The official Lean 4.35.0 binary is SHA-bound in `environment/toolchain.json`.
Each compiler attempt used `environment/build.py` or the preserved dependency
wrapper, `autoImplicit=false`, an 8M-heartbeat ceiling, a 240-second watchdog,
and a 5 GiB RSS bound. Two diagnostic attempts used a smaller 300K heartbeat
limit in source. A subsequent successful diagnostic attempt used 100K; the
sealed source has no diagnostic overrides. Every source snapshot, log,
environment snapshot, and successful object has a SHA-bound receipt.

## Proved geometry

`SupportedPath.supportedPathTarget_holds` applies the actual pinned
`Diffeomorph.exists_contDiff_compact_isotopy_eqOn_preserving_linear_map` to
`(triangularPath C t).toDiffeomorph`. Its only geometric inputs are the original
`C`, compact `K`, open `U`, and containment of the entire `Icc 0 1` track of `K`.
It produces actual jointly real-C-infinity diffeomorphisms and inverses, initial
identity, the open-germ equation `Phi_t(C.Lambda x)=triangularPath C t x`, fixation
of every original zero-axis point in both directions for all real times, and
one common compact support inside `U`. `inverse_matching` follows from the
bijection law. Both determinant signs are retained.

`TrackTube.small_track` internally constructs a positive radius for every open
`U` containing zero. It uses the joint continuity of the actual triangular path,
compactness of `Icc 0 1`, the generalized tube lemma, and the product norm bound
for a closed complex polydisk. It does not take a successful track as a premise.

`SourceRoom.sourceRoomTarget_holds` applies this to `U=C.Lambda '' R` for any
open source room `R` containing zero. It proves the entire small closed polydisk
lies in `R`, and constructs the exact source coordinate diffeomorphisms
`Psi_t = C.Lambda.symm o Phi_t o C.Lambda`. Their inverses have the same
conjugation order. On an open `V` containing the actual small polydisk and
contained in `R`, the exact equation is
`Psi_t p = C.Lambda.symm(triangularPath C t p)`.
Both maps are jointly real-C-infinity, start at identity, fix the entire axis,
and have one common compact support in `R`. Injectivity plus pointwise fixation
outside that support proves that each map and inverse preserves `R`.
`SourceNormalization.outside_room` explicitly fixes all of `R`'s complement,
including its boundary, in both directions. The inverse germ equation is
`SourceNormalization.inverse_matching`.

`FiniteRooms.finite_source_rooms` selects one positive radius for a finite
family of original triangular changes. The empty-family proof starts at the
actual positive radius `1`; induction uses a positive minimum at each insertion.
Only the matched closed polydisk is shrunk; each already constructed open germ,
diffeomorphism, and compact support is retained.

`ActualGSupported.actualGSupportedTarget_holds` uses the SAME raw
`CompatiblePlumbingData G`, SAME `P.representatives`, SAME left and right jets,
and exactly `R=ball 0 G.delta × ball 0 G.rho`. Its finite family is
`P.representatives × Bool`. It produces one positive epsilon for both sides
of every representative, with all `SourceNormalization` fields. Before using
`G.left_matches` or `G.right_matches`, it proves the moved point stays in this
SAME original room using `preserves`. It then obtains full pointwise original
`G.H` branch formulas at every time in `Icc 0 1` on the open germs, followed by
the endpoint formulas on the common closed polydisk. No generic successful
normalization or isotopy is an input.

`ActualSignedCoreConsumer.actualGSignedCoreConsumer` additionally exposes each
original normal determinant literally: the endpoint normal argument is `w`
when `0 < LinearMap.det C.B.toLinearEquiv.toLinearMap`, and `star w` otherwise.
The left and right changes retain their own actual signs.

`RawSupportedConsumers.lean` contains literal expanded consumers for each of the
three frozen raw target propositions. Verification compares their token streams
with the actual frozen definitions. The original raw supported target compiled
before any own core build. The SAME-G target was separately compiled and frozen
before the actual G core build. Its source text was written before that core;
the initial generic frozen target already defined the full concrete output
structure used throughout.

## Checkpoints and evidence

- `CP1_SUPPORTED_PATH.json`: ALL73, raw supported path plus all three pinned flow modules.
- `CP2_SOURCE_ROOM.json`: ALL84, internal small-track producer and supported source conjugation.
- `CP3_ACTUAL_FINITE_G.json`: ALL97, finite common radius, SAME-G consumer, literal raw consumers, and explicit actual determinant-sign endpoints.

The final gate audits all declarations owned by 12 proof modules, including
private, internal, generated, and equation declarations. It allows only
`propext`, `Classical.choice`, and `Quot.sound` transitively; rejects owned
axioms, unsafe declarations, partial declarations, and `implementedBy`; and
checks that all three audit modules introduce zero declarations. The three
unchanged named DG supplier modules are included in these gates. No new ODE,
cutoff, or flow library was developed.

The existing search path lacked objects for the three named DG source modules.
Their exact pinned bytes were copied to `dependency_sources/` and compiled
locally into `dependency_objects/`. A read-only symlink namespace view exposes
existing lower dependencies because Lean resolves the first DG namespace root.
`environment/dependency-namespace-view.json` records the view. No whole old
bank was rebuilt, copied, or hashed. The direct triangular source/target and
original GlobalPlumbingTarget source/object/receipt triples are SHA-bound and
snapshotted in `environment/reference-inputs.json`.

There are 22 actual compiler attempts: 16 successes and 6 failures, all retained.
The failures are the first dependency namespace lookup, initial missing scoped
notation, one 8M-heartbeat tube proof, two 300K diagnostic tube proofs, and the
first source-room proof with explicit equality/identity coercion errors. There
were no watchdog kills. The successful diagnostic tube attempt and its six
trace-linter warnings remain in history; its traces were removed and the clean
source recompiled. The accepted SAME-G proof has one style warning about `letI`.
No zero-warning claim is made. The initial failed dependency wrapper itself is
preserved so its receipt hash is verifiable.

The sealed predecessor's 130 manifest entries were rechecked without changing
any bytes. `VERIFICATION.json`, `RECEIPTS.json`, and `MANIFEST.json` bind the
current packet. `MANIFEST.json` covers owned regular files only; the read-only
foreign namespace links are described in the namespace-view metadata.

## Honest remaining DAG

This packet supplies supported coordinate normalization inside the original
finite branch rooms. The next geometric obligations remain:

1. Extend/assemble source changes coherently in the original global cut/adjunction
   construction and establish all required relative outer-port collar equations.
   Pointwise identity outside the local support is now available, but the global
   quotient/cut construction belongs to the other allocation and is untouched.
2. Compare the actual finite source holes and attaching marks with the standard
   FiniteKinkPorts positions, including the actual port transport and rounding.
3. Identify the rounded finite block with the intended signed standard model,
   proving its full attaching diagram and outer-mark equations. Independent
   coordinate normalizations do not give two independent ambient-X isotopies on
   overlapping image branches. No equality of the left/right signs is proved.
4. Complete the remaining original framing, embedded DET-core, geometric
   cancellation, same-W product, and final original theorem obligations through
   their actual interfaces. None is claimed here.

The use of the full real Euclidean coordinate model is confined to `C × C`.
There is no Boundaryless assumption on the original `X` or `W`.
