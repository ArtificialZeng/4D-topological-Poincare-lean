# DS005 immutable-source intake — conditional scope verified, final gate pending

This reviewer is a nonauthor of DeepSeek's Assembly and Calibration sources.
The reviewer authored ContractibleEnclosingCore. That dependency must use its
separate nonauthor review by proper_joint_review; this downstream review is
not an independent review of the core. No DeepSeek/core source was edited,
no edge construction was duplicated, and no Lean build was run for this intake.
Git use was limited to read-only immutable commit/blob retrieval requested by
root. All snapshots and new reports are confined to this new peer scope.

## Immutable source bindings

| Commit | Source | SHA-256 | Actual status |
|---|---|---|---|
| fbac5714b64fd2010304a7c2d3aa3144c6025665 | Assembly.lean | 9eb4e2f735010d8ce73ada1eb78eb3a2d94472f2d96f287a8c919ddc2da6ad4e | Internal assembly with hconn and hnewman |
| e19d591c574a7c2cd68411a00230b84ccd933507 | Assembly.lean | 5868806c806a98791d98a0fa60ed9724a37b52768d718d07e7d485d74bdcf13a | Actual core consumed; uniform hnewman remains |
| 2f2821d97d0f60834f038f309f55829ab5d33035 | Calibration.lean | d38da5e2aa378758ab54330e890c224222f375a31651029486839b474af26b7d | Actual old cell and separated points, part1 |
| b43033b05be2276e4a96dafc7dd508893eb0d853 | Calibration.lean | ad336ea46881e638bb8c68423e4a11e43b5ae67c89f3609cb8c549d99594e554 | Adds generic affine independence of two distinct points |

The exact source blobs match the corresponding author receipts' source
hashes. Complete snapshots, relevant handoffs, author AllOwned readers and
small verification records are in intake/. INTAKE.json binds every snapshot.
A receipt's source_commit_at_start can precede the newly compiled working-tree
source; it is not used here as the proof-commit identity. For example the
core-assembly handoff names657446fd and the part1 handoff namese19d591c as
proof commits, but the actual source-bearing revisions reviewed are e19d591c
and2f2821d9 respectively. The immutable source hashes above are authoritative.

## Exact mathematical coverage

The public DS005 contract requires only original metric charted contractible
M, original actual open embeddings u,j, compact B⊂range u, and the original
finite simplicial K with every face cardinal≤2. It must produce H:M≃ₜM
fixing B pointwise, containing original j''K.space in H''range u, and compact
closure of the moved set. There must be no hconn, hnewman, fitted core or
expected H input in that final public statement.

The first assembly is a correct conditional consumer of a supplied C,
B⊂C⊂range u, Cclosed, NewmanConnectivity and relativeNewmanAt. It calls the
actual protected-polyhedron producer and retains all three outputs. The
fixation implication is exactly hfixC x (hBC hx). The original j, K and range u
appear unchanged in the engulfing conclusion, and the original M's moved-set
closure is retained. This is a meaningful correction of the earlier weak
identity-satisfied output: the retained inclusion can force H nonidentity
for a spine point outside the old cell. The hB hypothesis is unnecessary
for this internal supplied-core consumer, but not false or harmful.

The e19d591c assembly genuinely invokes
ContractibleEnclosingCore.exists_contractible_enclosing_core_with_connectivity
on the original old embedding u and protected B at n4p1. It then uses the
actual resulting C, its compactness/closedness, original inclusions and
NewmanConnectivity. Thus hconn is no longer an input to
exists_cell_engulfing_of_uniform_newman. It still assumes
`∀ C : Set M, relativeNewmanAt (↑Cᶜ) 4 1 2`; the final public contract is not
yet proved by this declaration. None of the current source/receipt states
should be upgraded beyond the explicitly conditional AUTHOR status.

## Complement instances and the missing Newman application

I read the literal relativeNewmanAt and NewmanProblem definitions, the full
NewmanTheorem signature, and the relevant protected producer body.
`relative_newman_at (M : Type*) [MetricSpace M] (n p q : Nat)` needs only a
metric instance on its ambient type. The subtype Cᶜ inherits the original
MetricSpace M. It does not require a global ChartedSpace instance on every
arbitrary complement in the uniform quantifier. The actual manifold step
occurs within ProtectedPolyhedron: hCclosed makes Cᶜ an Opens M; the proof
installs the charted instance of that exact open subset on the literal
subtype Cᶜ. It constructs the actual NewmanProblem there, retaining the
original preimage of range u and the original embedded K data.

The apparent unconditional all-n,p,q type of relative_newman_at does not
remove codimension requirements. NewmanProblem stores p+3≤n, connectivity,
finite dimensional bounds, actual adapted charts and decomposition. The
protected producer constructs these under actual n4p1, so1+3≤4 is the genuine
used constraint. No p2/n4 theorem, arbitrary4D compact engulfing, or global
normal-tube result follows from this source.

Once the reference closure is frozen, the final public theorem must actually
apply relative_newman_at to each literal Cᶜ and use that result in the
three-output assembly; renaming the existing conditional theorem or hiding
hnewman in another certificate would not discharge this obligation.

## Nonvacuity coverage

The part1 calibration proves an actual E4→E4 open embedding u through
Homeomorph.unitBall, with range exactly ball(0,1). B={0} is genuinely compact
and contained in that range. The standard vector has norm1;2e0 is outside
the original range;3e0≠2e0. These statements are consistent and preserve
physical points rather than recharting the desired answer into the old cell.
The b43033b0 addition correctly proves affine independence of any two distinct
E4 points by reducing to the nonzero singleton difference family. It does not
yet construct K or show a new point lies in its space.

At this intake, the promised finite edge complex and its complete fixture
are not present in the immutable sources. The remaining fixture must exhibit
the actual edge with vertices2e0,3e0, finite faces, face-cardinal≤2,
2e0∈j''K.space for j=id, and2e0∉range u. The complex must genuinely include
the edge, not merely be empty or a collection of isolated points. The retained
inclusion then proves any satisfying H is nonidentity (and its image of the
old range changes). This conditional nonidentity check is distinct from
existence of H, which comes from the final public producer. Whole-edge
exteriority is not required by the current calibration handoff and will not
be claimed without a corresponding proof.

## Author evidence and discrepancies

The author scoped readers enumerate actual native module ownership and test
isAxiom/isUnsafe/isPartial/implemented_by plus collectAxioms restricted to
propext/Classical.choice/Quot.sound. Their recorded target-owned counts are
1,2,15,16 for the four successive sources above; compile and audit exits are0.
These receipts explicitly say dependency_cache_hash_lock is not provided,
and peer_review_complete is false. They are author evidence, not a complete
independent source/main/native provenance gate for the DS005 result.

The handoffs' repeated zero-diagnostics wording is inaccurate. Actual receipt
runs record one unused-hB warning for each assembly version; the part1
calibration records two linter warnings; the affine-pair revision records
four. These are not mathematical counterexamples or compilation failures.
Future verification will preserve and count them rather than report zero.

## Next gate and current bounds

Independent final DS proof compilation has NOT started. It is gated on a
committed exact public target with hnewman eliminated, completed finite-edge
calibration, the separately frozen Newman reference closure, and the separate
nonauthor core gate. Reference building is owned by supported_avoidance and
will not be duplicated by this intake. The final reviewer will compile exact
DeepSeek source blobs to own absent outputs, reject author/development-target
fallback, audit all source-owned declarations including private/generated,
and bind actual loader/source/main/native companion hashes to the frozen
reference/core provenance.

No semantic error was found in the scoped conditional assembly or committed
part1/pair facts. The final DS005 public producer and complete edge fixture
remain pending, as do its independent fresh gate and integration. This is
not a final acceptance receipt and makes no global ray/tube/S2/Poincare claim.
