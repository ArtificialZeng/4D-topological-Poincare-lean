# Independent acceptance: actual k=0 original-cube deformation

**PASS. No semantic defect was found.** The complete frozen
`OriginalCubeDeformation.lean` source, including its local instance and every
helper, was reviewed. An independent fresh whole-source compilation with
official Lean 4.35.0 exited zero with no warnings or diagnostics. Native
ownership enumeration audited **all 64 compiled declarations**, without any
namespace, public/private, or generated-name filter. The census has 21 names
marked internal and zero private names; all 43 remaining names were also
checked. Every `Lean.collectAxioms` result is contained in
`{propext, Classical.choice, Quot.sound}`. The audit rejects own axiomatic,
unsafe, partial, and `implemented_by` declarations. The independent driver
finished with exit zero.

The exact source SHA-256 is
`cbff4b11231fa3b3fa9a7c1086ce81c611ad1b192ae130faf83a4c26a85b5cc3`.

## Actual original parameter, source, and continuous family

The imported `Emb4` is exactly the subtype of injective continuous maps
`C(alphaCube 4, AlphaFourSpace)`, with its existing compact-open subtype
topology; `AlphaFourSpace` is the original sup-norm `Fin 4 → ℝ`. The exhibited
parameter is the original inclusion. No new parameter topology or independently
selected replacement embedding is introduced.

`cubeDeformationMap h t` is literally the composition of the **same** original
whole-cube h with the inverse of the accepted
`originalLocalExtensionAlexander h t`. Its injection follows by composing the
original injection with homeomorphism injection. Its uncurried evaluation is
jointly continuous by original embedding evaluation and the already proved
joint inverse-Alexander continuity. The native compact-open
`ContinuousMap.continuous_of_continuous_uncurry` theorem gives continuity into
continuous maps; subtype continuity gives `cubeDeformationRaw` into the actual
`Emb4`. Thus the output is a genuine `C(P × unitInterval, Emb4)`.

The time-zero theorem is equality with the original h in `Emb4`, proved by
subtype and continuous-map extensionality on **every** source point. At time
one, the inverse composition sends every point of the **entire closed unit
cube** to that same point, using the exact original local extension's closed
unit-cube agreement. The actual inclusion parameter is fixed throughout all
unit time. Restriction to smaller parameter neighborhoods retains the same
underlying h and the literal inverse-Alexander formula; the main theorem
records that formula with its returned original-extension inclusion proof.

## Full ambient source boundary and an actual margin

`cubeFourSourceBoundary` uses the ambient frontier of `alphaCube 4` in
`AlphaFourSpace`. The source proves the cube is the native closed radius-four
sup-norm ball and that its full boundary is characterized both by norm four
and by the existence of a coordinate with absolute value four. This includes
faces, edges, and corners of the original closed source.

The boundary support avoidance is genuinely derived. The actual original
error map `(h,x) ↦ h(x)-x` is jointly continuous. Compactness of the **whole**
closed source and the native compact-open `MapsTo` subbasic openness theorem
construct `cubeHalfCloseNeighborhood`: every h in it satisfies
`‖h(x)-x‖ < 1/2` at every source point. Zero error proves the original inclusion
belongs. Its intersection with the accepted original extension neighborhood
is again an actual open neighborhood with an exhibited inclusion witness.

For a source boundary point, `‖x‖=4`; the triangle inequality and that uniform
error bound prove `3 < ‖h(x)‖`. The original boundary image therefore avoids
the strict open support three-cube. The accepted inverse-support theorem for
the actual Alexander family on `unitInterval` then fixes h(x). Consequently,
every ambient source-boundary point retains **exactly its initial h value**
throughout the entire homotopy. No boundary-avoidance certificate is a theorem
input.

## Arbitrary prescribed open-Q control

The main theorem's only inputs are an open Q in the original `Emb4` and the
fact that the actual inclusion belongs to Q. The base deformation is defined
before Q is introduced. `cubeControlledParameters Q` selects the base
parameters whose already constructed entire time path lies in Q. This is a
valid neighborhood construction: its openness is proved using compactness of
`unitInterval` and native compact-open `MapsTo` openness, and the **fixed actual
inclusion path** proves it contains the actual inclusion whenever Q does.
Thus no trajectory-containment certificate is an input.

The image under the actual open-subtype embedding is
`cubeControlledNeighborhood Q`, an open subset of the original `Emb4` with
that same exhibited inclusion witness. `cubeControlledToBase` retains exactly
the underlying h. The restricted continuous deformation proves every entire
time trajectory lies in Q, alongside all endpoint, boundary, inclusion, and
uniform-closeness conclusions. Its time-zero equality also implies the
returned parameter neighborhood is contained in Q.

## Independent loader/provenance scope

The new target was rebuilt from an absent output in this independent
review's own objects directory. The actual loader selected that exact fresh
object. The loader excludes the author's target, development, and resumed
object prefixes.

The two accepted Alexander research objects and the accepted original-local
21-source peer closure were **reused read-only**, with exact source/object
hash checks against their independent manifests and frozen receipts, plus
both root acceptance receipts. This review did not freshly rebuild those 23
research prerequisites and does not claim a new independent mathematical
review of their entire closure. Their earlier reviewers' prerequisite
authorship disclosures remain in the unchanged accepted evidence. This
reviewer did not author the present target.

The native loader matched all **6,291 actual imported modules** to the parsed
source headers. It reused 6,290 objects: the 23 accepted research objects,
5,546 native objects matched to the accepted Alexander closure, and 721
additional configured native audit dependencies. Actual selected/resolved
paths and object hashes were checked; all **62,750** tracked source,
configuration, evidence, object, companion, and toolchain hashes remained
unchanged. Reused native dependencies are not represented as a fresh library
rebuild.

## Scope limits and evidence

This proves the stated **k=0 local closed-cube consumer**. The k=1 attaching-side
spatial relativity, global fragmentation/S2, full Edwards--Kirby theorem, and
original topological four-dimensional Poincare formalization remain separate
unproved obligations. No such completion is claimed.

Machine result: `verification.json`. Exact commands and complete compiler/audit
logs: `runs.json`, `OriginalCubeDeformation.log`, and
`IndependentOwnershipAudit.log`. Every compiled declaration and axiom set:
`compiled-declarations.json`. Source/header/cache/accepted-research manifests,
actual loader, and before/after hashes are retained here. Final fixed review
inventory: `FINAL_REVIEW_FREEZE.json`. All writes were confined to this review
directory; no canonical or frozen source/evidence was edited.
