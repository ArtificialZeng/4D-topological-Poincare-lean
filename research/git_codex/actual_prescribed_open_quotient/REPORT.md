The unchanged frozen target
`Poincare4D.ActualPrescribedQuotientNextSpec.sameHPrescribedOpenQuotientTarget`
is proved by
`Poincare4D.ActualPrescribedOpenQuotient.sameHPrescribedOpenQuotientTarget_holds`
in `source/PrescribedQuotientMain.lean`. Contract:
`4ffbc621d2a12e4cdd7b235580c7601426f86462`. The Target is copied byte-for-byte
from approved SPEC `cccbbc58b54fbfabc5714853ceea321c6ea99051`; its successful
Target-001 build precedes every new proof-module build.

The inputs are the original disk and compact source, native interior along
that source, the original prescribed vector, the SAME supplied prescribed
thickening `Tn`, and the genuine original isolated double-point packet with
interior centers. No quotient, homeomorphism, fiber theorem, normalization
success, global injection, or additional interior-everywhere hypothesis is
an input to the proved target.

The output is a genuine homeomorphism from the equivalence relation generated
only by the original nonlinear plumbing steps on the entire open product
`Ω × ball 0 r` onto its entire actual image under `Tn.H`. Both spaces carry
their existing quotient/subtype topologies. The generated relation is not
defined by equality under `H`; its equality with the actual fibers is proved.
The output retains the finite family `J`, the original closed-ball center
rooms, `0 < r < ρ < Tn.radius`, `S ⊆ Ω ⊆ Tn.omega`, local diffeomorphism on
the whole product, openness of the image, and containment of `d '' S`.
It also gives the exact forward law for every parameter, the inverse law for
every representative of every image point, the original zero section, and
no additional identifications at the whole original frontier.

The proof follows the specified source-level DAG:

1. `PrescribedQuotientRoom` adapts the actual `Tn.rank` at each `(z,0)` to a
   continuous linear equivalence in dimension four. The supplied `Tn.zero`
   and original native-interior input allow the accepted native local inverse
   theorem to give a local diffeomorphism at that point. The open
   local-diffeomorphism locus contains the whole original compact zero section.
   Intersecting it with the sealed collision product and applying the accepted
   `compact_source_normal_radius`, followed by a minimum-radius shrink, gives
   one full open product within both rooms. The ambient manifold is the
   original native `X`; no global boundaryless assumption is used.
2. `PrescribedQuotientKernel` proves the fiber theorem by `EqvGen` induction
   in one direction and the sealed SAME-H global collision classification in
   the other. It retains the exact nonlinear generators and all their partial
   target/intermediate source tests. Both forward and reversed original pair
   collisions are covered.
3. `PrescribedQuotientRealization` restricts the actual local diffeomorphism
   to the open parameter subtype. The resulting map is continuous and open.
   Its lift to the actual image descends through the generated quotient by
   the proved fiber theorem; that theorem also proves injectivity, while image
   membership gives surjectivity. `Continuous.quotient_lift` gives continuity.
   `IsOpenMap.of_comp` applies to the continuous surjective quotient projection
   and the open parameter-to-image map, giving openness of the lift.
   `Equiv.toHomeomorphOfContinuousOpen` constructs the homeomorphism and its
   full forward/inverse laws. No compactness argument is applied to the open
   parameter domain, and the old compact quotient producer is not called.
4. The actual partial-chart inverse laws on the two generator target
   memberships, together with `J.left_room` and `J.right_room`, put both
   endpoints over the original interior. `EqvGen` induction preserves
   equality or interior endpoints. Interior/frontier disjointness therefore
   proves the exact whole-frontier quotient equality statement. `Tn.zero`
   supplies the original zero section and the original disk-image inclusion.
5. `PrescribedQuotientMain` calls the sealed global collision producer
   (host `b6a37f4494021544fe0f7d2eb2ad5de1579ecc05`) and composes these actual
   producers. Only domains shrink; `Tn.H`, the prescribed vector, all jets,
   and the chosen finite normalization family are retained.

`PrescribedQuotientRawConsumer` has the literal expanded frozen target as its
signature. `environment/verify_packet.py` checks text equality with the
Target's right-hand side. `PrescribedQuotientConsumer` preserves the supplied
SPEC's original SAME-Z signature except for the discharged `hquotient` argument
and the theorem's consumer name. The verifier checks that exact signature
transformation. Its body still builds the actual `ZeroDiskPacketData` from
the original integer ledger, keeps the chosen `Z.disk.beta`, literal
`complexLens`, prescribed vector `v`, and supplied `Tn`, and calls the proved
quotient producer. The genuine upstream correction, integer ledger, and
prescribed thickening remain its original inputs; their producers are not
reproved here.

Accepted official435 checkpoints:

| Checkpoint | Receipt | Exit |
| --- | --- | --- |
| CP0 unchanged frozen Target | `build/PrescribedQuotientTarget-001.json` | 0 |
| CP1 actual local-diffeomorphism product | `build/PrescribedQuotientRoom-001.json` | 0 |
| CP2 generated fiber theorem and CP3 frontier | `build/PrescribedQuotientKernel-001.json` | 0 |
| CP2 actual quotient homeomorphism | `build/PrescribedQuotientRealization-002.json` | 0 |
| Full frozen target | `build/PrescribedQuotientMain-001.json` | 0 |
| Exact expanded raw consumer | `build/PrescribedQuotientRawConsumer-001.json` | 0 |
| Exact original SAME-Z consumer | `build/PrescribedQuotientConsumer-001.json` | 0 |
| CP4 all-owned std3/safety and exact exports | `build/PrescribedQuotientAudit-001.json` | 0 |

All eight current modules compile through the pinned official Lean 4.35.0
wrapper with `autoImplicit=false`. The all-owned gate scans **19 declarations**,
including 4 generated declarations and all private declarations (none occur).
It permits only `propext`, `Classical.choice`, and `Quot.sound` transitively,
and rejects owned axioms, unsafe, partial, or `implementedBy` declarations.
The exact producer, fiber theorem, realization, frontier, and consumer exports
are checked and their axiom dependencies printed. Every gate check passes.

`FINAL_VERIFICATION.json` binds every current source to a successful receipt
and its actual object, and checks immutable attempt snapshots/logs/environments,
Target freeze order, byte identity with the approved SPEC, exact raw and
original consumer signatures, complete owned inventory, and all 14 pinned
supplier source/object/accepted-receipt bindings and their import resolution.
The 9 build attempts include 8 successes and 1 preserved failure.
There are 0 compiler warnings and 0 watchdog kills. The longest attempt took
86.87 seconds; maximum observed RSS was 4,480,729,088 bytes,
within each 240-second/5-GiB bound. `RUN_ACCOUNTING.json` records the bounded
session. No unchanged supplier was rebuilt.

The preserved proof build failure is
`build/PrescribedQuotientRealization-001.json`: inference of the setoid for
the generic quotient projection required the explicit local instance of the
already fixed `nonlinearPlumbingSetoid`. Attempt 002 supplies that exact
instance; the relation and target do not change. Each attempt has its own
immutable source, environment, log, and JSON receipt. `AUTHOR_ACTIONS.json`
also records the corrected setup-metadata schema lookup and absent optional
read paths. No failed source or receipt was overwritten.

The assigned target and its exact consumers have no remaining proof gap.
`REMAINING_DAG.json` keeps the separate unproved geometry explicit:
identification with a reference signed standard kinky handle; signed
standardness; the full physical boundary attaching-pair equivalence and any
needed global relative extension; removal of sphere intersections and an
embedded Whitney disk/DET; infinite Casson control and the actual SAME-W
product. This open quotient theorem does not close those nodes or the
original Poincare theorem.

All writes are in this exclusive new author scope. No Git, new model,
foreign write, supplier rebuild, push, or network/account change was used.
No new author commit SHA exists. The exact text/source host inventory is
`HOST_COMMIT_FILES.txt`, checked by `MANIFEST.sha256`; compiled objects remain
local. The coordinator is requested to host-commit that inventory.
