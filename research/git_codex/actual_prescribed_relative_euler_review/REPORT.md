# Scoped semantic review: prescribed relative Euler assembly

Verdict: **PASS for the exact conditional `prescribedRelativeEulerTarget`**. No concrete defect was found in the reviewed assembly. This does **not** close production of the original geometric input, identify a new geometric Whitney prescription, or prove framing zero/DET/the full Poincaré theorem.

The accepted producer is
`Poincare4D.ActualPrescribedRelativeEulerAssembly.prescribedRelativeEulerTarget_holds`,
with literal expanded consumer `prescribedRelativeEuler_raw_consumer`.
The reviewed original target is
`Poincare4D.ActualPrescribedFramingConsumerSpec.prescribedRelativeEulerTarget`.
Its original source SHA256 remains
`f2f934626dfce14864992132c2bfba38fc763f452108efcf3809c40312c7a628`
(commit `334510421ebe2da54b73d33c1ee8991395bafb2e`).

## Independence and evidence boundary

The reviewer previously authored the original `RelativeTwistGeometry`/relative-Euler specification and the native-trace interface/conditional scalar consumer. The reviewer did not author the root `AssemblyCore`, final Main/Consumer, scalar proof, or C4 geometric trace proofs. This is an implementation-independent **assembly semantics** review, not an independent reconstruction of every geometric supplier or a full Freedman semantic certification.

The review used selected source, object, successful-receipt and log bindings in `SOURCE_PINS.json` (18 rows), and source-level checks of their directly named interfaces. Every recorded binding was rechecked at completion. No Lean recompilation, full dependency census/hash, foreign edit, Git operation or index change was performed.

Current accepted root evidence: `PrescribedEulerMain-001`, expanded `PrescribedEulerConsumer-002`, and `AuditEulerFinal-001` succeeded on the recorded current bytes. The final owned gate reports **ALL6 over 4 mathematical modules, 2 generated declarations, 0 private, standard axioms only, safety checks passed, 0 accepted warnings**. Earlier failed consumer attempt is retained; success is not inferred from it. The actual C4 native trace supplier is author-sealed at `39f3b87e0e479231e3d045d307d3a79e449a5e92` (ALL76); selected current bindings, rather than a new whole-bank audit, are recorded here.

## Interface table

| Interface | Result | What the code actually proves / limit |
|---|---|---|
| Unchanged original target and literal full consumer | PASS | Same telescope, original source lens, old/new disks and quotient-coordinate data. No replacement target was substituted. |
| `G.new_patch` → actual native `PatchDisk` | PASS | Open-germ equality gives the real derivative by the chain rule; no desired derivative law is supplied separately. |
| `nativeValue` / `nativeReading` / numerator | PASS | Same original `q`, `sourcePoint`, new disk, room derivative, tangent-base cast and `D'.diskCoordinates`. |
| Prescribed lift and NEW/OLD quotient | PASS | `insertedSigma` transports the original `theta` at the unchanged boundary base; the quotient is literally new coordinates divided by old coordinates. |
| Bottom real-scalar cancellation | PASS | Original `G.bottom_lift` gives the same nonzero real scalar `theta.sign / ε` in numerator and denominator; `e1` is not defined to be the prescribed section. |
| Original source-circle reversal and vertices | PASS | Actual lower/upper frontier formulas and real argument lifts produce the minus sign, including both vertices. This is source reversal, not target conjugation. |
| OLD denominator has zero winding | PASS | The actual old normal reading extends continuously and nonvanishingly over the closed rectangle; its boundary winding is zero. |
| Native local orientation and integer arithmetic | PASS | The actual real-linear transition's `orientationSign` is retained, and the NEW−OLD winding identity has the correct sign. |
| Local producer arguments in final Main | PASS | Both `relativeGeometryPatchDiskTarget` and `nativeRatioTraceTarget` are discharged by actual C4 producers. |
| Production of admissible original-data `G` with separate `Vg` | MISSING | Outside this conditional theorem. The old entire-support-`V` producer was refuted; the separate smaller-`Vg` repair is a distinct producer. |
| New geometric wide Whitney collar / canonical new prescribed section | MISSING | The proved target concerns `insertedSigma`; correspondence with a newly produced geometric prescription is not claimed. |
| Common orientation for both signs / iteration to framing zero | MISSING | Boolean model index ±1 alone does not identify the actual transition signs across candidates or prove a zero obstruction. |
| Framed Whitney move, DET, Casson standardness, full Poincaré | MISSING | None is asserted by this milestone. |

## Exact arithmetic and geometric correspondence

The original raw target retains `G : RelativeTwistGeometry`, the original `BoundaryComparison e`, actual old/new linear quotient-coordinate data `D,D'`, and explicit `RelativeCoordinateAgreement`. The returned statement is

```
integerWinding D'.loop = integerWinding D.integer.loop
  - orientationSign (L (τ, 1/4)) * modelIndex sg
```

with the membership proof at `(τ,1/4)` included in the literal Lean expression. The existential `L` is actually constructed as the native transition in the proof, rather than chosen only to make the sign work. The original target itself exposes a weaker existential than this construction; it does not force a globally favorable orientation.

`AssemblyCore` obtains a genuine native perimeter numerator `c`, an actual boundary parametrization `b`, and the native transition `L`. `GeometryPatchDisk` proves `nativeValue_eq_nativeReading` on the same original geometric data. Their dependence on source-membership proofs does not replace a point or a tangent space: the base points and casts agree, with only proof-irrelevant membership witnesses differing.

The exact intermediate continuous-map equality is

```
rho.comp b = loopQuotient c
  ((oldComplexBaseline G e he D).comp (rectangleBoundary b))
```

Here `rho` is the literal native reading divided by `baselineValue`, at the same `q`. The actual old baseline is the old prescribed normal reading, not a free frame chosen on the new disk. Its nonzero extension over the closed rectangle proves denominator winding zero. Contractibility is used for that rectangle; the argument does not assert that the original compact manifold is contractible, or assume zero framing of the new section.

The original scalar excision proof gives

```
winding(loopQuotient NEW OLD) = -winding(rho.comp b).
```

Its two actual real lifts traverse the bottom argument in opposite source directions. C4's physical frontier formulas map the upper complex semicircle to the physical lower frontier, and the lower semicircle to the physical upper frontier. The latter is fixed; the clipped lower formula is treated at both endpoints and in the interior. Thus no circle half or vertex disappears from the formal calculation.

DS213's existing `LoopRatioCore` supplies `winding(NEW/OLD) = winding NEW - winding OLD`. Combining this with denominator removal and the native perimeter index gives exactly the displayed raw conclusion; the final integer arithmetic is consistent.

## Retained inputs and honest remaining geometry

The conditional theorem has meaningful geometric hypotheses. In particular, the unchanged `G` explicitly includes new quotient continuity/nonvanishing, actual open local patch equalities, prescribed old-lift/bottom data and the intersection ledger. `RelativeCoordinateAgreement` is also explicit original target data. The review found no *additional hidden* winding-success, extension or framing-zero premise; it does not claim absence of all nonzero or compatibility hypotheses.

The former full-support-`V` geometric producer is refuted at `ae630ccb530ba7ed9037cb49537069bd4659e33e`: outside the physical lens its compact cutoff disagrees with the uncut patch required on all of that `V`. This is a concrete defect in that producer specification, not a contradiction of the current conditional Euler theorem or of the known mathematics. The separately produced smaller `Vg` must still supply the current raw `G`; that producer was pending at this review snapshot.

Even with admissible `G`, a future consumer must establish that `insertedSigma` is the appropriate prescription for the new actual Whitney collar, and relate local real-coordinate orientation factors across the intended signed modifications. The model index sign is not automatically an ambient sheet-intersection sign. No geometric framing extension, embedded Whitney disk or cancellation is established here.

## Source bindings

`SOURCE_PINS.json` records the immutable original target, the five selected assembly/gate files, C4 native geometry/frontier/prescribed-coordinate/trace files, native perimeter index, scalar excision, actual old-baseline denominator zero and DS213 quotient winding. Each row records current source/object/receipt/log hashes and accepted warning count. `REVIEW.json` provides the machine-readable scoped verdict, explicit original inputs, prior involvement and PASS/MISSING table.

Post-snapshot coordination note: after this review, root reported the repaired original-data `G` producer at `869680c8` (ALL52). That separate producer is not independently reviewed here. The earlier table records the assembly review boundary and pending status at its snapshot; it must not be used to assert that no such subsequent producer exists.
