# LEAD-CX-BETA-BRIDGE report

**PARTIAL overall; strengthened compact-core bridge PROVED.** Original
`poincare_4d_topological` remains INCOMPLETE. No actual design, properness,
compactification comparison, gap control, or regular tail is constructed.

The frozen universal theorem `compactCoreBridge_holds` proves
`RelativeMajorantApproximation q A`, with exact agreement on the SAME A,
from properness, an open saturated interior with singleton complementary fibers,
commuting punctured compactification comparisons, uniform relative approximants,
and an explicitly compact active core. The source and target compactifications
may be any compact metric spaces; no particular sphere dimension enters this
calculus. Source metrization is explicit and can be transported to D.Retained
by the supplied model homeomorphism in the actual-target adapter.

`beta_control_uniform` proves the frozen B8 → B9 application: finite large-fiber
sets give countable singular values, countability supplies flat-cell
neighborhoods, and the imported relative sphere theorem supplies approximants
fixing the same closed regular set. Nowhere density is retained separately.
The actual quotient is used for surjectivity, rather than assuming β recognition.

`beta_recognition_of_compact_core` concludes the exact frozen
`actualBetaRecognitionTarget B r` on the same r and full range B.collar,
when supplied the additional generic inputs. It consumes the proved bridge.
This is a conditional result, not an actual producer of its hypotheses.

## Proof and geometric limit

1. Delete infinity from each sphere homeomorphism, using its exact prescribed
   image at infinity, and conjugate by the supplied interior comparisons.
2. Construct continuous positive sphere-error control for the prescribed target
   metric and source majorant using distance from the graph to the closed set
   of pairs violating the requested inequality.
3. Take a positive minimum of that control on the compact active core K.
   Outside K the regular-set equation makes the error exactly zero.
4. Before choosing the interior approximant, reduce its majorant using source
   distance to X\\U and half the target distance to Y\\q(U). These controls
   prove continuity and closedness at the seam. Empty complements are handled.
5. Splice with q outside U. Saturation, interior bijectivity and complementary
   singleton fibers prove the resulting map bijective. Continuous closed
   bijectivity gives a homeomorphism with the full majorant and relative formula.
6. Transport properness and approximation through the same source model m.

**Extra assumption:** a compact K in the source interior contains every point
where approximation is allowed to move. The complement maps into the chosen
closed regular C. This supplies a neighborhood of infinity on which every
approximant equals f. `betaSphereControlTarget` protects only infinity and the
specified collar; it does NOT assert this regular tail. In particular compactness
of the sphere is not compactness of the active set in its punctured interior.

The suggested exhaustion argument lacks a theorem making approximants on
successive compact sets agree on overlaps or controlling their transition maps.
Properness and local compactness alone do not fill this proof step. No claim is
made that the desired manifold fine-localization theorem is false. As a simple
illustration of the error issue, translations x↦x+1/n extend over the one-point
compactification of ℝ and have chordal error at most 1/n, but fail the Euclidean
source majorant 1/(1+x²) for large x. This diagnoses a failed use of those
approximants; identity itself of course has arbitrarily fine approximants.

The strengthened assumptions are nonvacuous: identity maps on punctured compact
metric spaces satisfy them with C equal to the entire compactification and
K empty. This nonvacuity example is mathematical commentary, not a new compiled
geometric β instance.

B0–B8 geometry, the unrestricted B10 when singular fibers accumulate at infinity,
and B11 remain OPEN. A next generalization needs an actual relative fine
localization/compatible-splicing theorem, or a geometric producer of the stronger
regular tail. No claim is made that actual β has that tail.

## Verification and provenance

The throwing audit checks the exact frozen types of both named target proofs,
the target module origin, source/object hashes and the official object path.
It enumerates all 60 owned constants, including generated/private declarations,
rejects owned axioms or unsafe/partial/implemented-by implementations, and
allows only propext, Classical.choice and Quot.sound transitively.

An explicit traversal resolves every constant in both types and bodies, throwing
on any unknown name. The union closure has 38,914 constants. Each of the six
delivered proof roots is also walked separately. A deliberately unknown name is
rejected as a negative control. Thus this is stronger than collectAxioms alone.
The audit also checks that the actual-target adapter concludes the literal
frozen beta target and consumes compactCoreBridge_holds.

Local copies under new namespace/names come from read-only
`lead_handle_majorant_gluing/source/{ControlledPaste,MajorantTransport}.lean`
and integration's `countable_sphere_shrinking/CountableSphereShrinking.lean`.
Those suppliers' environments and files were not changed. Mathematical source
is under 600 lines including the audit, within the 1500-line task bound.

All official builds used the supplied Lean 4.35.0 runner sequentially, within
240 seconds / 8 GiB. Only routine linter/deprecation warnings occurred. All
final mathematical probes pass. One audit probe intentionally encountered a
scratch-object path mismatch; the official audit requires official paths.
No strike limit was reached. No network, sub-agent, install, Git mutation,
environment/configuration edit, or out-of-scope write was used.

## Official receipts

| Receipt | Exit | Peak RSS (KiB) | Source SHA-256 |
|---|---:|---:|---|
| AuditBetaSphereBridge-001.json | 0 | 4500512 | d6227c2d802d57f42f37c8dc61c4145cdcadff9ac2f867bb9eb87efb5e2aae3b |
| BetaCompactCore-001.json | 0 | 4090976 | 6633edbc7f4e48657e0df201775b722e380d183066b288dd1dec0d27064c4b48 |
| BetaControlledPaste-001.json | 0 | 4103760 | 17fdcfe07669847bfd4516acd9d7438f69dd8371afdc0da7350fd66e7014e971 |
| BetaRecognitionAdapter-001.json | 0 | 4096144 | 11d4fbabee72c202d6429e3ae7799b2c48eda0390cf522c99a0eaef068412293 |
| BetaSphereBridge-001.json | 0 | 4093696 | 01e68383356ee8ff9c95edeb8f9b6b7b58f03d0de5baa02c34f64e8f0d058ad5 |
| BetaSphereBridgeTarget-001.json | 0 | 4070176 | c0d21c2d738720557a48916ee28f69aae3342fd8ccad11a16e8cc8b13e7509a9 |
| BetaSphereUniform-001.json | 0 | 4113536 | c70d765c3c2614f17e38cbcce610eb5f5048472bd974dadff47a1a9a8b91c7e9 |

`TARGET_FREEZE.sha256` binds the unchanged target. `HANDOFF.md` and `SHA256SUMS` contain failure counts and all scoped file hashes.

The prepared β dependency still uses the archived weaker `PlacementGeometry`
ancestor documented in the β SPEC. This work supplies no stronger framing or
spine calibration and performs no dependency refresh. Its per-presentation
results are relative to the exact supplied environment.
