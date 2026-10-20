# Actual transverse-sphere ambient corner chart: independent semantic review

**PASS for the exact source semantics.** No material mathematical defect was
found in the two frozen mathematical modules at root-supplied commit
`16dd8b499e245292e566fe0eae4eaba8bf8c869a`. This review supports their stated
local ambient straightening result and direct original-band consumer. It is
not a fresh kernel run, an integration/acceptance decision, or a claim about a
global Whitney disk or the original Poincare theorem. The reviewer authored
neither mathematical module. Only this isolated review file was written;
mathematical sources, Git/index, task/state and other worktrees were untouched.

## Exact reviewed sources and observed evidence

Source directory:
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_transverse_sphere_corner_chart/`.

| Source | SHA256 reviewed |
|---|---|
| `ActualPairedNormalProjection.lean` | `dc6d9847546d5444dd9e864410aa26484674607632977c5fd480f13a3ebbc4c4` |
| `ActualTransverseCornerChart.lean` | `eef18d188e2331db58116fc956f9dcc2afcacd279eab8710d5d5b01328d64ef7` |
| `Audit.lean` | `a2f36abaa345cb766e48b25afa833faff327ed34d1ddad7ead5d3a6d875b47a8` |

The existing receipts `build/ActualPairedNormalProjection-011.json`,
`build/ActualTransverseCornerChart-011.json` and `build/Audit-001.json` name
the pinned official Lean 4.35 executable, have `exit_code=0`, and record equal
before/after source hashes matching these current sources with
`source_stable=true`. They were inspected, not rerun. The first mathematical
log contains three unused-section-variable warnings, with no errors; the
second mathematical log is empty. No zero-warning claim is made for the
whole candidate.

Audit source inspection confirms enumeration by BOTH owned module IDs,
including private/generated constants regardless of namespace. It rejects
owned axioms, unsafe/partial/implementedBy, and checks every owned axiom
closure against exactly `propext`, `Classical.choice`, `Quot.sound`. The
existing Audit log reports 15 and 38 declarations, total 53, and exact terminal
signatures/standard-three closures. Its observed SHA256 is
`0b3e393c2cf8c569ca4973e5a25e8a3695c94b3191c4849e409bf4b624421f92`.
This is an observation of source-bound author evidence, not a repeated gate.

Besides the two modules, REPORT and HANDOFF, only directly relevant imported
definitions were checked: actual whole-tube/slice derivatives, the canonical
normal-product domain, Mathlib's interior-point submersion theorem, actual
parallel band slices, and `bandAttachingTube`/its zero-section identity.
No broad survey, reference rebuild, or unchanged-source recompilation was
performed.

## PASS — actual normal coordinates and differential invertibility

`ambientNormal` is exactly the original inverse-tube normal coordinate on
`O`, extended by zero outside only to form an ambient function. The proofs
of smoothness and its exact level-set/slice-range equivalence explicitly
require membership in `O`. No exterior value of the zero extension is used
as geometric normal-coordinate information.

The kernel identity at `ActualPairedNormalProjection.lean:104` is an equality
with the ACTUAL derivative range of `normalSlice O T a`, proved by the chain
rule and the genuine `wholeTubeDerivativeAt` inverse. It is stronger than a
rank count or a replacement tangent-subspace hypothesis. For the second tube,
the supplied actual meeting equality `h` is used in the same direction as
`MeetTransverseAt`: `equalTangentFiber ... h.symm` transports the second fiber
to the first. Its identity model action is used only with that equality, not
to identify unrelated tangent spaces.

Consequently the two genuine normal kernels are disjoint. The paired normal
differential is proved injective, then surjective using the actual tube
tangent equivalence from `E2×E2` and equal finite dimensions. The continuous
linear equivalence is constructed from this bijectivity. No invertibility,
determinant, rank, selected inverse or straightening certificate is supplied
as a terminal assumption.

## PASS — halfspace boundary and genuine smooth IFT domains

The ambient `X` retains its original halfspace-four model and is not assumed
boundaryless. `wholeTube_isInteriorPoint` at line 21 applies the actual
`MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv` to the whole tube.
The source model `NormalProductModel = 𝓘(ℝ,E2).prod 𝓘(ℝ,E2)` is boundaryless,
and the actual tube derivative is a surjective continuous linear equivalence.
Thus native interior of the actual meeting is PRODUCED. This does not infer
interior merely from ambient dimension or from the existence of a topological
coordinate chart.

The IFT is applied on the genuine boundaryless normal product, not directly
to a boundary chart of `X`. In `exists_normal_product_ift_chart`, the original
product extended chart has a true open Euclidean target. The actual Euclidean
domain is `κ.target ∩ κ.symm ⁻¹' U`, where `U` is open and contains the actual
source point. Smoothness of the written map is proved on this entire open
domain, and its derivative is obtained from the actual `mfderiv` by the
existing represented-derivative identity.

`exists_smooth_ift_chart` takes `ContDiffOn ℝ ∞ f U` on an OPEN `U`; it does
not make the false inference from smoothness-at-one-point to a single open
neighborhood on which all derivatives are smooth. Continuity of the first
derivative and openness of invertibility produce a genuine open neighborhood
`V` contained in `U`, with the derivative invertible everywhere on `V`. The
actual IFT local homeomorphism is restricted to `V`. Its forward map is smooth
throughout its source, and at EVERY point of its target the inverse is smooth
using the derivative at the actual preimage in `V`. The transfer back through
the product chart preserves both whole-domain smoothness statements.

## PASS — nonempty ambient chart, both tube opens and exact plane loci

For `exists_actual_corner_chart`, `U` is the actual preimage of `Q` under the
first whole tube. The meeting equality proves `(a,u)∈U`. The produced product
IFT chart is composed with the actual first inverse tube and open-subtype
homeomorphism. This proves the specified meeting belongs to the final ambient
source; the construction does not merely return an abstract chart record
which could have empty source.

At `ActualTransverseCornerChart.lean:195`, source membership in the first tube
comes from the actual inverse-tube chart. Membership in the SECOND tube comes
from the IFT source restriction and the actual inverse identity. Therefore
the WHOLE final source lies in `O∩Q`. This is precisely what permits use of
both genuine ambient normal coordinates and excludes any spurious zero locus
from either zero extension outside its tube.

The coordinate equality on the WHOLE source is literally

```lean
C x = (ambientNormal O T x - a.val, ambientNormal Q S x - b.val)
```

with the original parameters. Both components vanish at the actual meeting,
so `C p=0`; since `p∈C.source`, zero lies in the actual open target and
`C.symm 0=p` follows from the partial-homeomorphism inverse law. The result
is nonvacuous conditional on the supplied actual transverse meeting; it does
not purport to prove existence of an intersection in an arbitrary pair of
spheres.

The two final iff statements hold for EVERY point of this source, not only
at `p` or to first order. Subtracting the original normal parameter and using
the actual inverse tube reconstructs exactly the original complete slice
range. Thus the first sphere is the `{0}×E2` plane locus and the second is the
`E2×{0}` plane locus WITHIN the actual chart source. No claim that the open
target is a full product neighborhood, or that the chart covers whole global
spheres, is made. Forward and inverse smoothness are both asserted and proved
on their respective whole source and target.

## PASS — literal original D₂/D₃/B consumer

`exists_actual_band_corner_chart` at line 275 retains the SAME original
index-two `D₂`, index-three `D₃`, native-smooth `g`, regular band `R`, and
smooth transport family `B`. Its actual source values remain the asymmetric
original energies `c₂+handleRadius D₂²/2` and `c₃-handleHeight D₃`; target
`t` and all memberships remain explicit. The level uses the canonical
`bandLevelChartedSpace` and three-stratum `actualFullLevel_isManifold` from
that SAME `R`, `g`, and `t`.

Both full tube diffeomorphisms are internally the existing genuine
`bandBeltTube D₂ h₂ B t ht` and `bandAttachingTube D₃ h₃ B t ht`; no full
second tube or desired simultaneous chart is added as an input. The second
parameter is actual normal zero, valid by the existing positive handle radius.
The equality of that entire zero slice with the ORIGINAL transported attaching
sphere is `bandAttachingTube_zero_section`, internally invoked at lines
308–309. Its defining producer uses the original attaching tube and the SAME
`B.maps`, with the canonical source and target level atlases.

The original meeting and `MeetTransverseAt` are rewritten through this true
zero-section identity to apply the generic actual corner-chart producer.
The returned first and second zero-locus statements explicitly name
`actualBandParallelBeltSphere D₂ h₂ B t ht a'` and
`bandAttachingSphere D₃ h₃ B t ht`. Neither source sphere nor transport is
reselected. A genuine regular band remains a real premise; the proof does
not manufacture a regular band through a critical point.

## Retained premises and exact milestone boundary

The generic theorem still requires two actual full smooth normal tubes, their
literal parameters, an actual meeting and actual transversality, plus the
ambient smooth manifold structure. These are true geometric prerequisites,
not an assumed output chart. A continuous normal frame alone is not claimed
to be a full second tube.

The original-band consumer internally supplies both full tubes but retains
the actual original charts, smooth data, regular-band transport and its true
level memberships, normal displacement parameter, meeting and transversality.
Existing Sard/parallel-slice producers may supply that displacement and
transversality in their stated setting; this module does not prove every pair
of original spheres meets or has a prescribed intersection number.

No source-semantic blocker was found for this local milestone. A small actual
corner quadrant, specified incoming/outgoing boundary directions, global
boundary-circle compatibility, a Whitney disk, working-level simple
connectivity, framing, disk-interior disjointness, Whitney move, DET,
cancellation, compatible proper product, and the original Poincare endpoint
are not supplied by these two modules and are not inferred by this review.
Their absence is a scope boundary, not a requested weakening or a defect in
this local producer. Root records formal mathematical acceptance separately.
