# Literal Whitney corner changes and original intersection signs

The author base is `86bf4c7f858b8f45fb71019c3a02e7b50f4dc94a`.
The integrated native corner packet is `b676a3dccb2d417f979c02c9a21f50c5b567e9f3`.
The proofs keep the supplied original `BPairCertificate` and its two dependent
`SheetHit` events.

## Coordinate changes

- `LocalAdmission` asks for the R2 topological source chart and its inverse to
  be smooth in the native sphere atlas on an open neighborhood of the chosen
  endpoint. `LocalAdmission.ofSmoothChart` supplies this from an already
  admitted native smooth chart. Restricting that chart and composing it with
  the actual puncture-chart inverse gives `sourceTransition`. Its forward
  formula is `c_R ∘ χ.e.symm`, and its inverse is `χ.e ∘ c_R.symm).
  Both exact overlap domains are exported. `descEndpoint_read` and
  `ascEndpoint_read` locate these changes at the four actual source
  parameters of the original arcs.
- `OpenLevelRoom` asks for an open neighborhood of the hit in the original
  level whose image under `M.into` lies in the selected R2 ambient chart
  and is open there. The old chart on that room is the actual composition
  `c_R ∘ M.into`. Its inverse is the R2 chart inverse followed by the inverse
  of the restricted embedding into the same level. Local forward and
  inverse smoothness in the charted space of `T.Nsmooth i 7` give the
  ambient admission. With this old pulled-back chart denoted by `c`,
  `ambientTransition` is exactly `e ∘ c.symm` and its inverse is
  `c_R ∘ M.into ∘ e.symm` on its open target.
- `admittedRead` builds the prior `ReadChange` certificate on the open
  intersection of the source overlap and the preimage of the ambient overlap
  under the literal sheet map. The formula holds on that entire
  neighborhood. `transition_inverse_derivative` verifies both product
  identities for the forward and inverse derivatives.
  `HitAdmission.nativeGerms` invokes the audited
  `nativeGerms_of_orientedSheets` on these certificates.

## Signs on the original corners

`HitAdmission.jacobian` identifies the literal combined sheet derivative as
`K' ∘ J_R2 ∘ (D' × A')`. `HitAdmission.determinant` proves the scalar
product `det J_R2 * det K' * det D' * det A'`.
`ActualCorner.oriented_determinant` applies this formula to the derivative of
the supplied `ActualCorner.model`. It includes both actual outward arc
straightenings. Their determinants are the squared norms of their endpoint
velocities and are positive, including at reversed terminal parameters.

With the three change determinants positive at a hit,
`ActualCorner.oriented_sign` gives exactly the R2 derived intersection sign.
`original_corners_signs_literal` constructs both actual smooth corner models
in the specified charts and retains their original native normal quotient
jets. It proves that their signs are opposite using the comparison of the
two selected old labels with the derived R2 labels. Equality of the full
old signed-sheets record with `O.signed` supplies that comparison.

## Residual

The existing old `BSystem` and R2 declarations leave the shared original
immersion and chart provenance as geometric input. The source admission is
local to the four selected preimages. The ambient admission is local to the
two selected hits and uses the actual pulled-back charts and the existing
native level atlas. `oriented_on_original_maps` identifies the ascenders
from the common handle data and the descenders when the two terminal Casson
maps agree on those original descending spheres. The checked sources leave
that motion comparison and the concrete chart admissions open for this pair.
Agreement of old labels with the R2 derived labels is a separate input to
the opposite-sign conclusion.

The determinant uses sheet-block order `[D_t,D_u,A_t,A_u]`. The audited
`diskComplement_swap` gives the single swap to `[D_t,A_t,D_u,A_u]`.
The next consumer is the comparison of the actual endpoint complement
orientations with the specified Whitney framing path. That comparison, the
path and framing construction, and DET remain open.

## Verification

The compiler was official Lean 4.35.0 under the 240 s, 8 GiB and
8,000,000-heartbeat guards. The [verification record](VERIFICATION.json)
binds 22 input modules and 7
local builds. It matches the native corner source and official receipts to
both pinned commits, and matches live objects to the pinned audit manifest.
The Lean-side provider checks confirm the exact imported native corner,
original sheet-pair and H3 modules. The import inventory checked
12,278 resolved objects for shadowing.

`H3CornerOrientationSafety-001` passed in 182.8 s at 4.92 GiB peak
RSS. It checked 168 owned mathematical declarations and
62,601 constants in their type and value dependencies, including
inductive constructors. The literal consumer, determinant comparison,
inverse derivative identities and quotient-jet result use only
`propext`, `Classical.choice` and `Quot.sound`. The safety check passed
for the owned declarations and their mathematical dependencies.
