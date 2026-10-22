# SAME-H prescribed nonlinear finite plumbing

Contract: `fb2aac53dfc26bc2e7a70f3e059af7e5ed42b41f`.
Exclusive scope: `research/git_codex/actual_same_h_nonlinear_plumbing`.
Status: **the unchanged full raw target is proved**.

## Exact target and exports

`PrescribedPlumbingTarget.lean` is byte-identical to the approved original
specification `7a3c5a0af8d82d4d8bf7004be5d85422364575a6`. Its own Target001
compiled with official Lean 4.35 before any new proof source or proof build.
`TARGET_FREEZE.json` binds its unchanged bytes and receipt;
`SPEC_ACCEPTANCE.json` binds the original spec source/object and accepted
Target003 receipt.

The exact producer is:

```lean
Poincare4D.ActualSameHNonlinearPlumbing.sameHPrescribedFinitePlumbingTarget_holds
```

It proves
`Poincare4D.ActualPrescribedPlumbingNextSpec.sameHPrescribedFinitePlumbingTarget`.
The original `X/d/S/O/u/Tn/P` and all raw hypotheses remain unchanged. No new
map, frame, successful normalization, global injection, empty-packet hypothesis
or boundaryless native ambient instance is supplied.

The output retains every field of the frozen `SameHPairNormalization`: actual
native branch jets of `Tn.H`, genuine partial diffeomorphisms with open sources
and targets, full input polydisks, whole original source-axis parameters,
center derivative Id, actual product/source-interior room bounds, original
chart-target membership, exact H0/H1 identities, actual open embeddings, and
the complete local cross-branch collision equivalence with its intermediate
right-source condition.

The independently elaborated literal raw statement is
`same_h_prescribed_finite_plumbing_expanded_raw_consumer`.
`same_h_actual_pair_fields_consumer` additionally exposes every actual pair
field and all four open domain/range assertions directly from the raw inputs.

## CP1: actual prescribed jets and nonlinear coordinates

`prescribed_source_rank` derives rank of the SAME disk from `Tn.jet` and
`Tn.rank` at the actual zero section. The adapter `prescribedFreeImmersion`
restricts its source interface to `interior S`. Its H is **definitionally
`Tn.H`**, and its columns are **definitionally `![u, Tn.second]`**. Both bindings
are public `rfl` theorems, `prescribedFreeImmersion_H` and
`prescribedFreeImmersion_columns`. The given normal-basis facts supply the
invertible native block with these actual columns.

`actual_branch_jet` is applied to this interface in the SAME original
`P.normal_form` chart and its genuine swapped right chart. The old raw
`actualPlumbingJetTarget_holds` constructor and old full global plumbing
constructor are not called. No freely selected H replaces the prescribed H.

`normalize_given_branch` applies the accepted smooth inverse theorem to the
actual coordinate function

```lean
fun p => c (Tn.H (x + p.1, p.2))
```

Its derivative is the actual computed Lambda, by the existing given-H
`actual_branch_coordinate_jet`. The inverse is restricted to the actual
source/normal product room and the actual chart source. `inverseConjugate`
constructs Phi as this inverse after Lambda, with genuine inverse laws,
smoothness, source equal to Lambda's preimage of the inverse target, and target
equal to the restricted inverse source.

The whole source axis is fixed on a positive ball because the original
coordinate function fixes `(a,0)` there and the local inverse is an actual
inverse. The derivative of Phi at the center is Id by the actual inverse
derivative formula. Exact centered-H/H0 or H1 matching is proved on the entire
Phi source with chart membership, rather than inferred from first jets.
Actual local diffeomorphism and injection on the restricted inverse domain
give the required open embedding on the whole Phi target. No global injection
of d or H is used.

`same_h_pair_room` supplies both original jets and both actual nonlinear
partial diffeomorphisms from the raw prescribed inputs. Its accepted receipt
was made usable at CP1 before continuing the finite assembly.

## CP2: actual collisions and uniform finite rooms

`collision_from_branch_matches` applies the original chart inverse's
injectivity on its actual target. It derives
`LambdaL a = swap (LambdaR b)` from a collision, solves it for the original
linear plumbing transition, and obtains membership of that transition in the
actual right source. The converse uses this membership before applying the
right branch match. Thus the relation is exactly the frozen conjugated
transition, including its necessary intermediate domain; arbitrary values of
partial maps outside their domains are never used to assert an equivalence.

The accepted `finite_common_positive_radius` supplies one strict positive
bound for the finite representative family, including its empty-family case.
The proof chooses `rho = min delta (Tn.radius / 2)`, obtaining positivity and
the strict original normal-radius bound. `restrict_pair_radii` changes only
the input radii and keeps the actual maps, target sets, jets, matches and
collision relations.

Both translated CLOSED source balls lie in `interior S`: their parameters
are strictly inside each original pair radius, whole-axis fixing identifies
their nonlinear images with the original axis, and the produced source-room
bound supplies the actual interior membership. The proof handles arbitrary
finite packets without assuming the packet empty.

## Official kernel, safety and bindings

| Checkpoint | Current-source successful receipt |
| --- | --- |
| Unchanged frozen raw Target | `build/PrescribedPlumbingTarget-001.json` |
| SAME-H/same-prescribed-columns adapter | `build/SameHAdapter-003.json` |
| Actual nonlinear IFT, exact axis and center jet | `build/SameHBranchInverse-004.json` |
| Both branches and complete local collision equivalence | `build/SameHPair-002.json` |
| Full uniform finite raw target | `build/SameHPlumbingMain-001.json` |
| Literal raw and all-pair-field consumers | `build/SameHPlumbingRawConsumer-001.json` |
| All-owned/private/generated std3 and safety | `build/SameHPlumbingAudit-001.json` |

All seven receipts exit 0. Builds used the pinned official Lean 4.35 executable
through the owned wrapper, bounded by 240 seconds and 5 GiB per invocation and
a 1,800-second run budget.

The gate checks **all 79 declarations across all 7 owned modules**, including
all 32 generated declarations. There are no private declarations in this
packet. It rejects new axioms, unsafe, partial and `implementedBy`. All owned
axiom dependencies are contained in `propext`, `Classical.choice` and
`Quot.sound`. It explicitly checks the map/column bindings, actual inverse and
pair APIs, full Main, literal raw and field consumer. No supplier bank was
rebuilt or re-audited.

All 13 Lean attempts are preserved: 7 successful and 6 failed, with no watchdog
kills. The two adapter failures concern the native product-vector binder and
additive association; the three inverse failures concern partial-map coercions,
inverse rewrites, product zero and derivative elaboration; the pair failure
concerns extracting original chart-target membership from the actual swapped
chart target. Their logs and source snapshots remain unchanged. The final
current-source proofs pass the gate with no `sorryAx` dependency.

Current accepted receipts contain 12 style warnings: one in Adapter003, nine
in BranchInverse004, and two in Main001. These are unused tactic/simp/sequencing
or binder-name lint messages. They do not affect kernel acceptance. Target,
Pair, RawConsumer and Audit have no warnings. Peak observed RSS was
4,474,421,248 bytes.

`DIRECT_SUPPLIER_PINS.json` binds 12 accepted current-source/current-object
successful receipts for the actual helpers used. The 10 named original spec
source bindings remain unchanged. `FINAL_VERIFICATION.json` verifies actual
import resolution, source/object/log/snapshot/environment/receipt hashes,
literal raw expansion, target-before-proof ordering, complete owned inventory
and the final gate markers. It also checks that no new proof source invokes
either forbidden free-H raw constructor.

## Honest remaining DAG and host handoff

No proof node remains for this assigned SAME-H finite local plumbing target.
Root's original SAME-Z integration is separate and is not duplicated here.

The next mathematical consumer must construct a SAME-H finite quotient using
these nonlinear conjugated relations, or extend the axis-fixed nonlinear
source germs by supported changes with the required relative identity. This
packet does not assert that unchanged `Tn.H` already satisfies the old
constant-linear `CompatiblePlumbingData` interface. Nor does center derivative
Id alone prove that arbitrary global pasting preserves the full original
boundary tube. No global source extension, full physical attaching pair,
global embedding, Whitney move, DET or Poincare theorem is claimed. See
`REMAINING_DAG.json`.

The prior packet `3d7e30ba7aa324e759f7196883447001a795c707` and all other
sealed predecessor bytes remain unchanged. No Git, new models, UI, push,
foreign writes, supplier rebuilds, network or account changes were used. The
coordinator owns the next commit; no new commit SHA is created by this run.
`HOST_COMMIT_FILES.txt` lists the exact host files and `MANIFEST.sha256` hashes
them. Compiled objects stay local. Every source snapshot, failed attempt and
receipt is retained in the handoff.
