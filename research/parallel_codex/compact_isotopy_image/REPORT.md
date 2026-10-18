# Compactly supported injective Euclidean families: actual constant image

AUTHOR FRESH PASS, pending nonauthor review and root acceptance. The single
141-line mathematical source produces actual range equality without an onto,
image-equality, proper-family, or source-reparametrization premise. The initial
embedding is arbitrary; it is not assumed to be the identity. No prior frozen
source or evidence was edited.

## Exact produced APIs

For a real finite-dimensional normed E, an arbitrary parameter space T and an
actual open U⊂E, `CompactIsotopyImage.isOpenEmbedding_pair` constructs the actual
open embedding `(t,x) ↦ (t,f(t,x))` from T×U to T×E, assuming only f:C(T×U,E) and
each fiber injective. `isOpen_mem_range` then proves that for each y:E the
actual parameter set M_y={t | y∈range(f_t)} is open.

`isClopen_mem_range` adds a genuine compact K:Set U, a chosen t₀:T, and the
literal fixed-outside-K condition f(t,x)=f(t₀,x). It proves M_y is clopen.
`range_eq_of_compactly_supported` therefore gives range(f_t)=range(f_t₀) for all
t when T is preconnected. No compactness, Hausdorffness or local compactness of
T is assumed. Compactness is required of the SAME K in the actual open source U.

The exact unit-interval consumer wrapper is:

```lean
theorem CompactIsotopyImage.range_eq_zero_of_compactly_supported
    (U : TopologicalSpace.Opens E) (f : C(unitInterval × U, E))
    (hinj : ∀ t, Function.Injective (fun x : U => f (t, x)))
    (K : Set U) (hK : IsCompact K)
    (hfixed : ∀ t x, x ∉ K → f (t, x) = f (0, x)) (t : unitInterval) :
    Set.range (fun x : U => f (t, x)) = Set.range (fun x : U => f (0, x))
```

The real normed-space and finite-dimensional instances are the module's actual
ambient variables. U, K and f are the original objects throughout, including
when U or K is empty. No nonempty-support or positive-dimension assumption is
added. The generic preconnected result is an actual proof, not a target definition.

## Source-level proof and prerequisite validity

The unchanged canonical `ParametricOpenEmbedding.lean` was read in full.
Its public `isOpenEmbedding_restrict_of_fiberwise_injective` proves openness on
an actual open subset of T×E from continuous-on, first-coordinate preservation
and fiberwise injection. It has no separation/manifold assumption on T and does
not input openness of the wanted image. Its proof derives stable local image
coverage from compact-ball boundary separation, Euclidean invariance of domain
and connectedness of target balls. The current result applies that produced
openness theorem, rather than assuming the same desired parametric conclusion.

The subtype-source conversion in `isOpenEmbedding_pair` explicitly builds the
canonical homeomorphism between T×U and W={(t,x) | x∈U}⊂T×E. An auxiliary function
g is extended by0 outside W only to fit the native theorem's function type;
continuity is proved on W using that canonical homeomorphism. No continuity of
that arbitrary outside extension is claimed or needed. Native open-domain
openness and composition with this actual identification give the total-family
open embedding. Pulling its open range back along t↦(t,y) gives M_y open.

For closedness, there are two exhaustive cases. If y=f(t₀,x) for some x outside
K, the fixed-outside condition gives the SAME preimage x at every parameter,
so M_y=univ. Otherwise every preimage of y at every time lies in K: a preimage
outside K would be an outside preimage at t₀ as well. The source constructs

```
A_y = {(t,x)∈T×K | f(t,x)=y}.
```

Continuity and the Hausdorff Euclidean target make A_y closed. Compactness of K
gives CompactSpace K, so the actual projection T×K→T is a closed map. The source
proves the exact equality M_y=Prod.fst '' A_y, giving closedness. The parameter
itself need not be compact. Finally a clopen subset of preconnected T is empty
or the whole space, so point membership in range(f_t) is independent of t.
The interval wrapper specializes the chosen base to the literal0.

## Actual official gate and provenance

Official Lean4.35.0 identifies commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc,
arm64-apple-darwin24.6.0, Release. The final author gate freshly compiles the
WHOLE source into an initially empty target-object directory. Its complete
source compile log has0 diagnostic bytes. `evidence/runs.json` records actual
commands, times and exit codes. Loader and all-declaration logs contain ordinary
probe rows and are preserved in full; they are not described as empty logs.

The actual compiled inventory is5 declarations, all5 public, with0 internal
and0 private actually present. Every owner is selected using getModuleIdxFor?
with exporting disabled, including all private/generated categories, and each
passes recursive collectAxioms with only propext/Classical.choice/Quot.sound.
Own axioms, unsafe, partial and implemented_by overrides are rejected. This
is a census of all compiled owners, not merely the named public API list.

The actual loader and recursive import-header set agree exactly:5048 modules,
consisting of1 fresh regular target object and5047 native prerequisites. No
research object is reused. All development and old target prefixes are excluded;
there is no target fallback. Every reused native source, object and cache-family
sidecar exactly matches ROOT_ACCEPTED canonical750 evidence in
`edwards_kirby_periodization/integration-relative-foundations/`. The actual root
receipt, accepted verification/promotion hashes and63 frozen upstream regular
artifacts are checked. The native closure is reused read-only, not rebuilt.

The exact native ParametricOpenEmbedding source has SHA256
5e05ce43ca64518b53fe4417ffbbb11ba394ff56a8d0ef4d06f13a1e9a9456e0;
its actual accepted object has SHA256
c1d03be21df32c8fc01cd96fe9917bb818e9771451e919a112b2bceb216b4bc9.
The closure's complete module-by-module source/object/family data are in
`evidence/cache-reuse.json`; actual selections are in actual-loader.json.
All51,712 source/cache-family/compiler/config/control hashes are identical
before and after the gate and checked again at final handoff.

Development attempts001/002 record failed subtype elaboration/simplification
and deprecated-name warnings honestly;003 compiled the final whole source
without diagnostics. Those iteration records are retained and do not substitute
for the separate final fresh1 gate. Every final gate compiler/probe invocation
passed. No default Lake build, canonical promotion or independent acceptance
of this new producer was performed. Existing source warnings from an earlier
full-library build are not being relabelled as a global zero-diagnostic build.

## Exact receipts and remaining scope

Source SHA256:
`bf967ec39e06a66405950065f8e58e492cfaec14a2294858fa5870258a8a718a`.
SOURCE_FREEZE SHA256:
`04d23a16e82887bc8199c657656cabb2875b9479f8ae1b255a72fa7b02864e0a`.
Author evidence/verification.json SHA256:
`da44ff6a69891c496395132a16044d064f46380dbdfea907ed842cc9d40be11f`.

All five proof bodies and final gate outputs are stopped. HANDOFF.md records
the exact replay boundary; FINAL_FREEZE.json binds sources, passing evidence,
reports and retained iteration records. A nonauthor must independently review
and replay the bounded result before root acceptance.

This supplies real equal-image data for root's subsequent source-homeomorphism
reconstruction. It does not yet construct the jointly continuous source
reparametrization/inverse, invoke compact extension, prove Theorem C, perform
the finite compact-deformation induction, or solve global E-K/Lees/S2/smoothing,
DET or the original Poincare target. No publication is requested or produced.
