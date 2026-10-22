# Actual finite round-room transport — compiled

Dispatch: `7ecbd7b4fe9dd092ff26590b4a85712d8b5b2cb8`. Exclusive scope:
`research/git_codex/actual_finite_round_room_transport/`.

The exact frozen `finiteRoundRoomTransportTarget` is proved by
`finiteRoundRoomTransportTarget_holds` in `source/RoundTransportRadius.lean`.
`source/RawRoundTransportConsumer.lean` repeats the entire quantified target
literally, and the verifier checks equality of its statement tokens with the
frozen target. There is no successful transport, path, isotopy, or map input.

The output is an actual smooth diffeomorphism of the complex plane. Its forward
and inverse maps are identity outside the same compact set contained in the
prescribed open round disk. On every smaller output closed room the map is the
literal translation `p i + u ↦ q i + u`. Both families of rooms lie in the disk
and are pairwise disjoint. The positive common radius is below the supplied
upper bound.

The proof uses the genuine compact-support smooth translation-flow theorem
`Diffeomorph.exists_isotopy_translation_in_open`. The short-segment trace
estimate for an actual closed round ball is proved internally. Exact translation
germs, compact support, inverse support, and composition are retained in
`RoundTransportGerms.lean`. The open-and-closed reachability argument constructs
transport throughout any open preconnected set; it does not use a PL map as a
smooth supplier.

`RoundTransportTopology.lean` proves finite-punctured-round-ball preconnectedness
by transporting the complement of a finite set through the actual
`OpenPartialHomeomorph.univBall`. The complex plane has real rank two, so the
countable-complement path-connectedness API applies. It also derives an actual
finite parking configuration inside the disk and outside both input families.

`RoundTransportFinite.lean` first proves a protected finite one-pass induction
for cross-disjoint configurations. Every protected center is outside a compact
support, so it is fixed on an actual neighborhood. Two genuine passes through
the parking configuration then handle arbitrary overlaps such as `q i = p j`.
No relation between the old and new ranges is imposed on the final input.

Only after these actual maps and their exact germs exist does
`RoundTransportRadius.lean` select the common radius, using finite germ,
boundary-clearance and pairwise-distance bounds. Empty finite index types are
allowed throughout. `empty_configuration_identity` separately exhibits the
literal identity map with empty support and a positive radius.

`RoundTransportTrace.lean` retains the SAME `a`, `f`, and `J` and proves:

* exact images of every closed round room;
* exact formulas for every parameter of each room sphere;
* the literal `f.prodCongr (Diffeomorph.refl …)` formula for all normal-plane
  parameters, hence for every closed normal disk including its rim;
* an open neighborhood of the entire outer circle on which both `f` and its
  inverse are identity. The neighborhood is the actual complement of `J`.

Three preserved checkpoints passed:

| Checkpoint | Actual result | All-owned declarations |
| --- | --- | ---: |
| `CP1_LOCAL_GERMS.json` | smooth flow, support calculus, connected reachability | 88 |
| `CP2_FINITE_PARKING.json` | internal punctured disk topology and two-pass finite maps | 100 |
| `CP3_FULL_TARGET_AND_TRACES.json` | full raw target and same-witness exact consumers | 114 |

All builds used the official Lean 4.35.0 binary, `autoImplicit=false`, and
8,000,000 heartbeats. Every attempt had an actual 240-second watchdog and
5 GiB **per compiler process** RSS ceiling, sampled through macOS
`proc_pid_rusage`. The observed maximum per-process RSS was 3,172,433,920 bytes.
An independent CP2 audit and the first radius elaboration briefly overlapped;
the receipts disclose their actual start/end times and individual peaks. No
attempt timed out or hit the RSS/heartbeat ceiling. No aggregate memory ceiling
is claimed. There were 18 attempts: 14 successes and 4 failed elaborations. All
four failed source snapshots, logs, and receipts are preserved. The corrected
attempts passed. The trace module has one harmless unused-`hR` linter warning.

The final gate covers every declaration owned by all seven proof modules, both
newly compiled dependency modules, and the imported/current audit modules. It
checks transitive axioms against exactly `propext`, `Classical.choice`, and
`Quot.sound`; it rejects owned axioms, unsafe/partial declarations and
`implementedBy`. It includes 1 private and 40 internal declarations. Audit
modules introduce zero declarations. The observed count is 114, comprising 72
new proof declarations and 42 declarations in unchanged dependency sources.

Only the genuinely missing DG `Perturbation` and `Translation` modules were
copied byte-for-byte and compiled. `environment/reference-inputs.json` binds
their source/object/receipts, the inherited actual `LocalFlowExtension` supplier
triple, and five selected official Mathlib source/object/import bindings.
Mathlib bindings are explicitly labeled official object reuse with successful
import; they are not falsely labeled as fresh source recompilations. The
namespace view is recorded in `environment/namespace-view.json`; no whole bank
was rebuilt or hashed. The 29 named SPEC source pins and all 149 manifest
entries of the sealed preceding packet were reverified unchanged.

The raw target compiled and was frozen before any own core source was written.
`environment/target-freeze.json`, the bounded attempt receipts, all three
checkpoints, `VERIFICATION.json`, `RECEIPTS.json`, `MANIFEST.json`, and
`host_commit_files.json` provide the handoff. No Git, new model dispatch, push,
foreign writes, or edits to a preceding sealed packet occurred. No host commit
is claimed for this new packet.

## Honest remaining DAG

The assigned finite round-room leaf and its authorized exact trace consumers
are complete. This packet constructs endpoint diffeomorphisms; it does not
claim a joint finite isotopy, and the target does not require one.

The remaining original-source comparison still needs the SAME lens-to-disk
boundary/germ adapter. Its coherent orientation or reflection choice must be
proved, and its prescribed whole boundary map must be retained. Compactness or
contractibility of a generic source `S` does not identify it with a disk.

After that adapter, the actual common odd radial plane map must carry both
chosen base/normal radii and commute with each literal signed swap. Separate
unrelated base and normal scale factors do not establish this conjugacy. The
actual outside and local quotient maps, both full trace squares, and their
adjunction homeomorphism are still required for the full marked original
cut-to-standard finite model. This packet does not duplicate root's canonical
normalized packet or realized cut, whose SAME-radius result is already usable.

The original physical attaching framing must still be compared with the whole
corrected solid-torus parameter map, including the explicit twist where
required. Center-loop or range equality is insufficient. Actual child
attachments are needed for the filled finite pair. Prescribed Whitney framing
obstruction, embedded/disjoint Whitney disks, DET, geometric cancellation, a
same-`W` product and the original Freedman/Poincare theorem remain outside this
packet and are not claimed complete.
