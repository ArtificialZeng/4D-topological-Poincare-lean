# Shared association and meeting report

Status PARTIAL. The statements, finite readout instance, interface adapters and
throwing gate are delivered. The full geometric association instance requested
in item 3 remains open. The original `poincare_4d_topological` is INCOMPLETE.

## Deliverable ledger

| Item | Outcome | Evidence |
|---|---|---|
| Source association, consumers and collar binding | Finished | SPEC gives printed pages and text lines for all source data |
| Ordered association and readout | Frozen and officially compiled | `JointAssociationTarget-002`, exit 0 |
| Geometric association and named producer | Frozen as a Type-level record and an unproved Prop | Actual R2 sibling placements, all-depth tail equations, compact branch maps and commuting comparisons |
| One chosen meeting tuple | Frozen and officially compiled | `JointMeetingTarget-002`, exit 0 |
| Exact alpha and beta instantiations | Proved elementary conditional adapters | `JointMeetingChecks-001`, exit 0 |
| Nonempty finite ordered association | Proved using the nonterminal unary signed tree | `JointAssociationSanity-001`, exit 0 |
| Full geometric non-vacuity | Open | Requires sibling `SourcePlacement` values and compatible infinite compactification maps |
| Repeated-code diagnostic | Compiled with a correction to the requested uniformity claim | Valid varying-sign code, a failed fixed-package tail equation, and the additional-record type check |
| Throwing constant-closure audit | Passed | `AuditJointAssociation-002`, exit 0, 217 roots and 49,797 constants |

## Frozen structures and equations

`OrderedAssociation` stores finite component orders, generator orders using the
actual sixth-stage `PortIndex`, local six-stage trees, root and terminal orders,
child-to-generator equivalences, and signed path equations. Its `readout` is
literally the frozen alpha `CantorTreeCode`. `readout_valid` proves the existing
finite-prefix predicate from the explicit prefix/top fields.

`GeometricAssociation` takes an R2 defining model. Every sibling datum is an
actual R2 `SourcePlacement` inside the upper six-stage package. Full attaching
coordinate equations and all-depth tail path sets bind it to the lower sibling.
The package, sibling-tail and compact branch maps commute in the same K. Branch
maps are continuous on the whole compactifications, with explicit negative
markings, nesting and common-stage comparison. The first-differing-digit frontier
containment is the precise condition currently frozen.

`Meeting` holds one theta, B, qA, continuous f, embedded g, quotient coordinate r,
and design collar lift, all for that readout. Its disk equivalence maps Nat to
word/path indices and carries pointwise disk parameter equations. Its separate
hole equivalence includes the central type-III hole and ties every model hole
frontier to a computed bare-gap frontier. `BranchBinding` binds central Cantor
slices to the same compact branch embeddings.

`ConsumerBinding` records both factor-radius equations, a full consumer-collar
transport delta, the actual model equation, and the representative coordinate
identity. Protected-collar inclusion follows from these fields. The normalized
qAlpha, r and actual beta map satisfy the exact common-quotient collar equation.
The producer propositions retain upper-diagonal control and beta recognition as
explicit unproved outputs.

## Proved results and their hypotheses

- `OrderedAssociation.readout_valid` and `readout_paths` give the finite readout.
- `alpha_instantiation` specializes the supplied frozen
  `actualAlphaDesignQuotientTarget` to the selected S/theta/qA.
- `descent_unique` and `selected_descent` transfer its quotient/properness
  certificates to the same selected Meeting.f. The global alpha target remains
  an explicit hypothesis.
- `beta_design_instantiation` verifies the exact frozen beta design statement for
  Meeting.g, Meeting.r and Meeting.designCollar.
- `protected_consumer` and `collar_commutes` prove the prescribed collar equations.
- `beta_common_instantiation` proves the frozen beta consumer statement from
  the separate `Meeting.recognitionTarget` hypothesis, using the identification's
  selected r throughout.
- `unaryOrdered`, `unaryOrdered_nonempty` and `unaryOrdered_code` give a nonempty
  ordered combinatorial package family. Every local block has one kink and one
  generator. No empty component or terminal-tree substitution is used.
- `varying_repeated_valid`, `varying_signs` and
  `varying_fixed_package_obstruction` distinguish a valid repeated word-code from
  the additional local-package tail law.

The geometric and joint producers remain definitions of Prop. Their existence is
not asserted. This packet supplies no geometric beta recognition proof and no
proof of the full alpha design quotient target.

## Deviations and remaining design work

1. The full geometric non-vacuity request exceeds the supplied proved inputs.
   `GeometricAssociation` contains actual six-stage source placements and infinite
   branch compactifications. A unary instance would require those geometric
   constructions. The honest compiled instance covers `OrderedAssociation`.
2. The frozen alpha package proves `repeatedCode_valid` for every nonterminal T.
   The requested rejection for every nonuniform T therefore needs an additional
   package/tail condition. A unary tree with sign false before depth 6 and true
   thereafter has a valid repeated code, while its fixed local-package equation
   at depths 6 and 7 fails. This is the compiled semantic diagnostic.
3. The exact printed frontier identity needs a model of the open attaching faces
   of the next stage. The current geometric record freezes overlap containment
   in the common finite stage. Full compact design extension and the remaining
   frontier collar pieces remain DESIGN-OPEN. The report and SPEC preserve this
   narrower statement explicitly.

A later geometric producer must satisfy those source-level conditions and the
selected-data meeting equations. The conditional adapters can consume the frozen
meeting tuple once such data and the separate recognition proofs are supplied.

## Official receipts

All runs used the authorized scope runner, Lean 4.35.0 and the prepared unified
environment under 240 s / 8 GiB. Final receipts bind source, snapshot, log and
object hashes. All final source hashes match their corresponding receipts.

| Final receipt | Exit | Source SHA256 |
|---|---:|---|
| JointAssociationTarget-002 | 0 | 14224385e5932a9c423fd30ced037136ed7b87fd53edb9743ae6f8616587bf64 |
| JointMeetingTarget-002 | 0 | f5263ce64bf6d9e77283642931472e68e07461dd9b8d278d7df7ecf19b1f8e3d |
| JointAssociationSanity-001 | 0 | 13065319eb5fdb588b8ded955e47200905916b7fe01e06d035e80e092c5ee0be |
| JointMeetingChecks-001 | 0 | fc788665b810a6328c82530f99717517ea9063076577236f2035ad33ef37e927 |
| AuditJointAssociation-002 | 0 | Recorded in its receipt and MANIFEST.sha256 |

The earlier `JointAssociationTarget-001` and `JointMeetingTarget-001` receipts are
successful intermediate drafts, preserved for provenance. Their sources differ
from the final frozen sources. No official build failed.

## Audit and negative check

The gate enumerates every declaration in all four delivered mathematical modules
and adds the accepted ideal endpoint. It explicitly traverses type and value
references for every root. An absent referenced constant throws at `env.find?`.
The 49,797-constant closure has exactly the permitted axiom set
`propext`, `Classical.choice`, `Quot.sound`. Delivered declarations also receive
safety, totality and implementation checks. The two geometric producer roots are
checked to be definitions.

Run 024 of `AuditUnknownRoot` inserts a deliberately absent root and fails with
`UNKNOWN CONSTANT in root closure`. This expected negative probe verifies the
lookup rejection. It has no official receipt. The first audit probe, run 022,
failed because it extended the implementation-alias prohibition to imported core
`Lean.Name.anonymous`. The final gate applies that prohibition to delivered roots,
while the entire closure continues to receive existence, safety, totality and
axiom checks. Positive probes 023 and 025 and the final official audit 002 pass.
Official audit 001 is also a successful earlier version. The final version expands
the embedded hash-check script for readability.

Probe failure counts are AssociationTarget 2, MeetingTarget 2, Sanity 3, Checks 1,
AuditJointAssociation 1. AuditUnknownRoot has one expected negative exit. No strike
limit or watchdog limit was reached. Every attempt's snapshot and log is retained.

All created-file hashes are in MANIFEST.sha256. The manifest excludes its own
recursive hash and includes the handoff. Prepared environment files and the two
lead-created import probes are outside the authored-file inventory. No network,
subagents, installs, Git mutations or writes outside this scope were used.
