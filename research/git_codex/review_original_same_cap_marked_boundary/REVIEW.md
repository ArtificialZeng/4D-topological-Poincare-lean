# Independent bounded review: actual original marked boundary frame

**PASS for stage 1 only. No material semantic defect found.** The actual
original cap obtains its marked-chart-derived normal quotient basis and nonzero
continuous boundary section, preserving the entire old canonical ledger.
Stages 2 and 3 remain UNSUPPLIED by this result: no actual G' comparison C or
reading C-inverse(1), integer value/zero, or marked-equals-Whitney geometric
identification is proved. This review must not count as completion of the
whole boundary/framing task.

The exact generic raw is `70930f303b4f960e267bc36b4a664b5b59576509`; the
original-only and forget raw is `5cf2e93f898e1db2e30d0f0fd0d339b339957263`.
Current raw files match both freezes byte-for-byte. Final proof/source hashes
are bound to final author proof `9ae5c87b06ba8392c90240afc5e3c1fff9e0eee1`:
all eleven reviewed root source files independently match that commit
byte-for-byte. Hashes and root gate evidence are recorded in `EVIDENCE.json`.
The reviewer authored
none of these mathematical modules, started no model, wrote no mathematical
source, and ran no Lean compilation or duplicate full-library/closure gate.

## The literal column and actual horizontal derivative

`MarkedBoundaryFrameTarget.lean:21–26` defines the column as the **same c**'s
actual mfderiv at `(u, beta)` on `(0, Complex.basisOneI i)`. For i=0/1 these are
exactly `(0,1)` and `(0,I)`. The derivative initially lies over `c(u,beta)`;
transport by `(hb u).symm` correctly moves it to `cap u`. The inspected existing
`tangentTransport` is equality-only fibre transport, not a newly chosen frame.

`MarkedChartSplittingCore.lean:22–37` uses the actual derivative equivalence of
the partial diffeomorphism on its true source. The model representation of
native tangent fibres is used only for pointwise linear algebra; `split_actual`
explicitly identifies it with that equality-transported derivative. This alone
is not used to infer continuity of the total bundle.

The horizontal identity at lines 41–68 follows from the real open collar
`|norm z - 1| < a`, which contains every unit source point because a>0. It first
proves a neighborhood germ, uses `EventuallyEq.mfderiv_eq`, and applies the chain
rule to `z -> (z,beta)`, whose derivative is the actual horizontal inclusion.
It does not differentiate an equality known only on the boundary circle.

## Basis in the true derivative-range quotient; nonzero sigma

The existing `ImmersionFrameTarget.lean:25–26` defines DiskNormalQuotient as
`TangentSpace JFour (cap z) / range(mfderiv IPlane JFour cap z)`.
`MarkedQuotientBasisAlgebra.lean:9–21` maps the standard real complex basis by
the inverse of `trueNormalQuotientEquiv A E hE`; the inspected supplier
`NormalTransition.lean:94–103` identifies precisely the quotient by A.range.
Its normal coordinate is `(E.symm v).2`, and the inverse sends a complex normal
coordinate to the quotient class of `E(0,w)`.

`MarkedQuotientBasisCore.lean:18–27,32–50` instantiates A with the literal cap
mfderiv, E with the same marked-chart derivative equivalence, and hE with the
proved horizontal identity. The explicit E4 representation is a definitional
representation of these same native fibres, not a different quotient. Thus both
returned basis elements are exactly the actual markedColumn quotient classes.
`MarkedBoundaryFrameMain.lean:21–27` chooses sigma as the first such class;
its nonzeroness comes from the actual quotient basis's `ne_zero`, not a supplied
nonzero-section premise or global free frame.

## Continuity in the existing native total-space topology

`MarkedBoundaryContinuityCore.lean:16–35` builds the constant vertical vector
over the varying source point in the **model source** tangent bundle, applies
the genuine tangentMap of c, and proves its continuity at every source point
using c's open source and C-infinity differentiability. The equality-only
`tangent_bundle_transport` then identifies the result in the actual target
TangentBundle. No coordinate vector map into a constant product topology on X's
tangent bundle is substituted.

Lines 38–49 prove continuity of the lift to NativePullback using its inducing
embedding into source-base times actual TangentBundle. The inspected pinned
Mathlib pullback topology is induced by these two maps. Lines 52–60 compose with
the existing `nativeQuotient_continuous`. Existing `NormalBundleTarget.lean:17–29`
fixes NativePullback, NormalTotal, and the **coinduced topology from the actual
nativeQuotient** before any normal atlas; `NormalQuotientTopology.lean:45–46`
proves that precise quotient map continuous. No topology instance is replaced
in this new chain. `ActualBoundarySection`'s original total-space continuity and
nonzero fields (`WhitneyBoundaryFrameTarget.lean:70–75`) are therefore supplied.
That structure does not itself assert the actual Whitney geometric prescription.

## Original inputs, source membership, and unchanged canonical suffix

`OriginalMarkedBoundaryReadyCore.lean:26–39` retains the same d0/cap/a and the
first 18 old fields by exactly the same local identifiers. It obtains hsource
from the actual `incoming_marked_chart_annulus` applied to `unit_mem_annulus u
beta`; the inspected suppliers use the literal original ieMarkedChart source,
not an alternative chart. Its collar equality is exactly the old hmark's cap
component, with radius a/2 and positivity `half_pos ha`. Hence no source,
horizontal-compatibility, chart-frame, or successful-section premise remains on
the original consumer.

The entire new Ready body equals the old `OriginalSameCapCanonicalReady` body
modulo whitespace, with only `Nonempty (MarkedBoundaryFrame cap ieMarkedChart
beta)` appended. This was mechanically compared in the evidence. In lines
40–44, the **whole** remaining hRest suffix is transported with Exists.imp and
And.imp_right. Their pinned Lean implementations preserve the same existential
witness and the same left conjunct. The final `fun hNorm -> (hNorm,hMarked)`
preserves the old normalization proof unopened, including its same selected
G', realized cuts, and containment in the same selected SDR U. No sdr/Pcap/Gcap/
normalization/G' producer is rerun or reselected.

`OriginalMarkedBoundaryMain.lean:13–20` keeps the same F/g and full original
immersion/native/finite witness from the accepted canonical producer. It has
only T/hT/w inputs on the same lChartedSpace/lIsManifold. The forget proofs
(`OriginalMarkedBoundaryForget.lean:12–28`) use the same witness-preserving
logical prefix and delete only the newly appended marked-frame conclusion;
the pair forget keeps the same F/g and whole pair witness.

## Responsibility and remaining obligations

This is a bounded independent semantic acceptance of **stage 1**. Root strict
kernel/all-owned/closure, exact-raw and source/object/provider/receipt gates are
separate root evidence, not reviewer reruns. Failed elaboration/time-limited
attempts are retained and are not used as successful results.
Root final evidence records ALL63/private0/generated16/closure99243/std3/no-unsafe,
23 actual supplier edges/five exact raw types and eleven clean new modules.
The 105 bound modules comprise 104 zero-warning modules and one fixed old
canonical target with exactly three unused-parameter warnings, separately
recorded. Root also binds seven critical effective native topology/chart
providers. Its metadata explicitly keeps `full_task_complete = false`.

An actual GL2 comparison to the new compatible G' frame, its correctly directed
boundary reading, and integer/relative-extension consequences remain separate
obligations. Geometric identification of this marked section with the actual
Whitney section is also unsupplied. No prescribed Whitney framing, full standard
handle/kinky-handle identification, DET, infinite Casson/shrinking, marked handle
cancellation, SAME-W product, or original Poincare theorem is accepted here.
