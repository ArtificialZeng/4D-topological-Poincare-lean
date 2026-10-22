Both unchanged frozen targets are proved:

- `Poincare4D.ActualSourceNormalTransport.sourceNormalTransportTarget_holds`.
- `Poincare4D.ActualSourceNormalTransport.selectedSameJNormalTransportTarget_holds`.

They prove the two propositions in
`Poincare4D.ActualSourceNormalTransportSpec` with exactly their original
premises. Contract: `6a22194b64cecb5d528535582248b6904320417b`. The Target is
byte-identical to approved SPEC `2233f16922a98e93737a7c5cf8a02e07807e94a6`,
SHA-256 `9053f7001e247fc12f80941460efd8b358c5aa32fc5699524deb8626af45e443`.
Target-001 compiled under official435 before every new proof-module build.
Its original unused-`hS` warning and unchanged raw premises are preserved.

The generic theorem produces an actual `FreeImmersion` for `F.H ∘ K`, with
the exact original `F.Omega` and `F.rho`. The two displayed columns are its
literal native vertical derivatives on `(0,1)` and `(0,I)`. On a produced
open neighborhood of the original frontier within that source, both `K` and
`K.symm` are identity for every normal parameter, the actual old/new maps
agree on the whole cylinder, and both actual native columns agree. There is
no new global smoothness premise for `d`, no orientation input, and no claim
that the old interior prescribed section remains unchanged.

`SourceNormalChange.support_preserves_domain` proves both directions of
preservation of the exact supplied domain `F.Omega × ball 0 F.rho`. If the
image lies outside `Q`, the inverse identity outside `Q`, together with the
diffeomorphism inverse law, makes the image equal to the original point.
If it lies in `Q`, support containment supplies membership. The inverse
direction is proved in the same way. This argument applies to the actual
clipped source domain and does not assume preservation inherited from a
larger tube.

`source_change_native` uses the accepted `NativeSourceAdapter` for genuine
product-model smoothness and derivative injectivity of `K`. The chain rule
with the actual old map gives native smoothness and full derivative
injectivity of `F.H ∘ K` on the exact domain. The fixed zero-axis gives its
literal zero section.

`SourceNormalColumns.actual_columns_on_open_source` assembles the existing
local geometric leaves. It follows the accepted `FrameThickeningMain` proof
body, removing only that wrapper's unused global-`hd` premise. The actual
columns use `nativeColumn` with the tangent transport justified by the new
zero-section equality, and `nativeColumn_smooth` proves smoothness in the
actual total native tangent bundle on the supplied open source. Full native
rank and dimension four give the actual full linear equivalence.
`horizontal_derivative` differentiates the new zero-section identity locally
on that source. `quotient_basis_of_actual_jet` gives the normal quotient
basis in the literal complex real basis. These supply every
`FreeImmersion.jets` field and the displayed derivative formulas. No global
extension of `d`, free replacement frame, or new quotient linear algebra is
introduced.

`support_frontier_room` takes exactly
`V = F.Omega \ (Prod.fst '' Q)`. Compactness of `Q` makes its source
projection closed, so `V` is open. Its projection lies in `interior S`,
which is disjoint from `frontier S`; hence the required whole-frontier
intersection lies in `V`. Every `(z,w)` over `V` is outside `Q`, giving both
source-map identities for all `w`. The generic Main differentiates equality
of the actual old/new maps on this open cylinder. It evaluates the native
model tangent cast before applying the old `F.jets`, obtaining equality of
both full native columns on `V`.

`SelectedNormalTransportMain` calls
`selectedSameJGermGlobalTarget_holds` exactly once for the original
`Tn/P/J`. It returns the same `a,b,epsilon,N,Z`, positive bounds, disjoint
rooms, branch formulas, core matching, and both original normal-form
identities. It sets `F = prescribedFullFreeImmersion hd hi hu Tn` and uses
the actual union of shifted `(N k).Q` as `Q`. `Z.support_sub` gives the
normal bound and source membership in `interior S`. The latter implies
membership in `S`, and `F.source_sub` puts it in the clipped `F.Omega`;
`F.rho` is definitionally `Tn.radius`. Thus support containment in the exact
clipped domain is derived. `Z.compact_support`, `Z.outside`, and `Z.axis`
then discharge the generic theorem's inputs for the actual `Z.K 1`.
The old full-source adapter's literal `H=Tn.H` and
`v=![u,Tn.second]` identify the retained boundary data. The output columns
are the actual new derivatives, not an assertion that the old interior
`u` survives the source change.

`SourceNormalTransportRawConsumer` contains both literal expanded raw target
signatures. The verifier compares each with its exact frozen right-hand
side. No target or success premise is substituted for either proof.

Accepted author checkpoints:

| Checkpoint | Receipt | Exit |
| --- | --- | --- |
| Frozen unchanged Target | `build/SourceNormalTransportTarget-001.json` | 0 |
| Local actual column and quotient-frame assembly | `build/SourceNormalColumns-002.json` | 0 |
| Exact-domain native source transport and frontier cylinder | `build/SourceNormalChange-001.json` | 0 |
| Full generic transport target | `build/SourceNormalTransportMain-002.json` | 0 |
| Full selected SAME-J target | `build/SelectedNormalTransportMain-001.json` | 0 |
| Both exact expanded raw consumers | `build/SourceNormalTransportRawConsumer-001.json` | 0 |
| All-owned std3/safety and exact exports | `build/SourceNormalTransportAudit-001.json` | 0 |

All seven current modules compile through the pinned official Lean 4.35.0
wrapper with `autoImplicit=false`. The all-owned gate checks **14 declarations**,
including 3 generated declarations and every private declaration (none occur).
It permits only `propext`, `Classical.choice`, and `Quot.sound` transitively,
and rejects owned axioms, unsafe, partial, or `implementedBy` declarations.
Both exact target producers, both raw consumers, and all new geometric
helpers are present and their axiom dependencies printed. All checks pass.

`FINAL_VERIFICATION.json` binds all current sources to their accepted
objects and source/log/environment/receipt snapshots, checks byte identity
with the approved Target003, Target-first build order, both literal raw
signatures, the complete owned-module inventory, and all nine named
supplier source/object/accepted-receipt bindings and first import resolution.
No unchanged dependency was rebuilt. The 9 attempts comprise
7 successes and 2 preserved failures. There are 9 compiler-warning
occurrences: the frozen unused `hS`, its exact raw repetition, and seven
unused named-binder warnings in the local assembly signature. These do
not change checking or mathematical premises. There are 0 watchdog kills.
The longest attempt took 81.51 seconds; peak observed RSS was
4,479,975,424 bytes, within each 240-second/5-GiB bound.
`RUN_ACCOUNTING.json` records the bounded session.

Two failed proof builds are preserved with their exact source snapshots,
logs, environments, and receipts. `SourceNormalColumns-001` lacked the
existing namespace opening for `transport_apply`; attempt 002 opens it.
`SourceNormalTransportMain-001` attempted to rewrite through a dependent
native derivative equality without evaluating its tangent-space cast.
Attempt 002 evaluates that equality on the literal basis vector first and
then uses the original actual jet. The failed Main's diagnostic axiom print
includes `sorryAx` because elaboration failed; it is not an accepted object
or proof. The successful Main and final gate have only the permitted three
axioms. No failed attempt or previous source snapshot was overwritten.

Neither assigned target has a remaining gap. `REMAINING_DAG.json` records
the separate downstream geometry: standard signed plumbing/reference
kinky-handle comparison; full physical boundary attaching-pair equivalence
and any required relative global extension; Casson standardness and
infinite proper control; embedded Whitney disks/DET; the actual SAME-W
product and original Poincare theorem. None is claimed proved here.

All writes are confined to this new author scope. No Git, new model,
foreign write, unchanged dependency rebuild, push, or account change was
used. There is no new author commit SHA. `HOST_COMMIT_FILES.txt` and
`MANIFEST.sha256` give the exact text/source handoff; compiled objects stay
local. The coordinator is requested to host-commit that inventory.
