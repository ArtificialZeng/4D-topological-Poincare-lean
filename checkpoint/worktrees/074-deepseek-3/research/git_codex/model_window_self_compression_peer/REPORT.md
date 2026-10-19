# Model-window self-compression: independent review

2026-10-18. **PASS for the two stated targets: complete semantic read and independent
fresh2/all29 kernel/safety gate.** The reviewer authored neither target. All 501 lines,
including the private proofs, were read, together with the actual supported-radial
reference theorem and the previously reviewed flat window/source/sample interfaces.
No mathematical defect or required source correction was found. This is not acceptance
of every provisional old sample-chain proof, canonical promotion, or full CX-101/B/S2.
Only this peer directory was written; no Git/Claude/model operation occurred.

## 1. Geometry really gives arbitrary neighborhoods and onto preservation

`exists_model_window_self_compression` takes only arbitrary ambient opens `D/B` with
`handleCore ⊆ D` and `attaching ⊆ B`. It constructs `d:E4≃ₜE4`, fixes every attaching
point, preserves the core setwise, and proves the exact image equalities

```
d '' expanded = expanded,       d '' collar = collar,
d(closure M₁) ⊆ D,              d(closure W₀) ⊆ B.
```

These are the existing flat `M₁/W₀`, not renamed domains or assumed pair certificates.
The proof is valid for arbitrarily thin or irregular open neighborhoods:

- `positive_margin` (lines 47–67) minimizes a continuous real function on the **actual
  compact** coordinate box minus the given open set. Its minimum is strictly positive
  because every nonpositive point is already in that open set. The empty bad-set case
  is separately handled. No compactness of the unbounded complement is claimed.
- With `max(|x₀|−1,‖y‖−1)` and `max(||x₀|−1|,‖y‖−1)`, this produces a common positive
  margin for a box about the whole core and a band about the whole attaching set.
  The margin `<1/16` ensures the larger tested boxes remain inside the compact box.
- The positive-axis coordinate `j(s)=2(s−1)` below 1 and `s−1` above 1 is an actual
  homeomorphism with its explicit inverse. Supported radial compression conjugated
  through `j` fixes `s≤1/2`, `s≥2`, and `s=1`, and moves `[9/16,15/8] near 1.
  Composition with its reflected negative copy handles both ports. Its global strict
  monotonicity is proved from real continuity/injectivity and the fixed ordered
  endpoints `−2,2`; it is not supplied as a desired certificate.
- The transverse homeomorphism fixes the full closed unit ball and everything outside
  radius 2, and sends the entire radius-`7/4` ball into radius `1+ε`. Both radius-one
  closed-ball and radius-two **open-ball** membership equivalences are proved, using
  injectivity to exclude an interior point crossing the fixed exterior.
- In the final product, the source proves for every point the **iff** membership
  relations for core, expanded and collar. `homeomorph_image_eq` then uses the inverse
  to obtain the reverse image inclusion. Thus onto is genuine; the theorem does not
  confuse `MapsTo` with equality of images. The fixed axis levels `±1/2,±1,±2` and
  transverse fixed ball give the entire required collar/core boundary controls.
- The original closure bounds `|x₀|≤3/2,‖y‖≤5/4` for `M₁`, and
  `9/16≤|x₀|≤15/8,‖y‖≤7/4` for `W₀`, imply the two asserted target containments.

In particular this is stronger in the necessary direction than the earlier compression
sending **all** collar into a thin germ: the present witness preserves whole collar
onto itself, so subsequent whole-collar conjugation is legitimate.

## 2. Fixed-chart consumer preserves the original data

`exists_extension_in_fixed_factorization_chart` takes an already given actual chart
`V,τ,R,L,hfactor`, an arbitrary continuous `a:Cube k×I→V`, a current core neighborhood
`D`, and a regular front `f` on `D` matching the original `g` on a common smaller `A`.
The chart equations are explicit intermediate geometric inputs, not a desired output
extension; this theorem alone does not claim to produce those chart data from arbitrary
original `g`.

The proof never calls a factorization-neighborhood selection after seeing `D/A/f`.
It chooses `d` from `D` and `A∩L`, and forms the actual whole-collar homeomorphism
`dC` using the proved **onto** equality. At lines 60–80 it uses

```
r₀ = R(a(0,0)),
τnew = τ ∘ r₀ ∘ dC,
h(u,x) = dC⁻¹(r₀⁻¹(R(a(u))(dC(x)))).
```

There is no assumption that `a(0,0)` is a chart center, and none that `R` is normalized
there. The order of these compositions is correct: at that actual vertex the two
inverses cancel, and at any parameter `τnew(h(u,x))=τ(R(a(u))(d(x)))`.
The geometric containment of **all** `W₀` in `A∩L` after `d` makes this the original
`g(a(u),d(x))` on the full sample source, not on a newly selected parameter neighborhood.

The sample's injectivity, collar range and zero-vertex equality are constructed from
actual homeomorphism compositions. `τnew` is locally a homeomorphism by genuine
composition. The front sample equation holds on the entire `M₁∩W₀`, using the actual
original matching hypothesis. Neither `τ` nor the original `g` is required to be
 globally injective, and no extension/image-containment/regularity certificate is added.

The old normalized sample theorem is actually consumed at lines 96–99. The output
physical source is the **open image** `N=d''M₁`. It contains all original core by core
preservation, and is contained in the actual current `D`. Pullback through `d⁻¹`
preserves true total regularity. Lines 112–114 cancel coordinates for **every** original
front parameter and every `x∈N`; the front is not reduced to one vertex or to attaching.
For the model's common germ witness `B`, the physical witness is `d''B`: it is open,
contains the whole original attaching set because `d` fixes it, lies in both actual
sources, and has equality with the original `g.along a` for all parameters/times.

The unused `_hRi` and `_hDE` hypotheses are benign interface strength. Joint inverse
continuity of varying `R` is unnecessary here because the inverses used for continuity
are the fixed homeomorphisms `r₀⁻¹,dC⁻¹`. `N≤expanded` follows from `N≤D≤expanded`
although it is not a separate output field. None of this conceals an extra assumption.

Nonempty model data exist: `D=expanded`, `B=collar`; and, for the consumer, identity
regular families on these opens with `P=Unit`, `V=top`, `R=id`, `τ` the actual open
subtype inclusion, `L=A=collar`, and constant `a`. This is a read of the actual
input definitions, not a new Lean nonvacuity theorem or a claim to arbitrary global input.

## 3. Actual independent execution and provenance

`verify.py` reused the author's gate architecture with explicit nonauthor role, new
empty `evidence/objects`, and original frozen source paths. Both author target prefixes
(`evidence/objects` and `development/objects`) and any other directory containing either
new module name were excluded from its search path. The actual loader confirms both
new objects come from this independent prefix. No author target fallback was used.

Official Lean **4.35.0**, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`:

| Actual check | Result |
|---|---|
| Complete original source builds | **2 PASS**, exit 0, empty diagnostic logs |
| Native defining-module census | **29**: geometry 27, consumer 2 |
| Public declarations | **2**; private/generated declarations also checked |
| Transitive axioms for every owned constant | only `propext`, `Classical.choice`, `Quot.sound` |
| Own axiom / unsafe / partial / implemented-by | **0** |
| Actual loaded modules | **6857**; precisely old 6855 plus the two fresh targets |
| Old main object paths and hashes | all **6855** match immutable author baseline and remain fixed |
| Frozen author artifacts independently verified | **19**, unchanged |
| Eight direct source/object/provenance records | exact author-baseline match |

The complete old proof closure was not rebuilt or re-reviewed. Its companion families
and all transitive source bytes were not exhaustively frozen here; these limits are
stated in the author evidence and retained by this review. Exact reused paths/hashes,
source locks, runs, complete native census, and loader records are in `evidence/`.
`PROVENANCE_CHECK.json` additionally binds the tool, reviewer runner/environment and
fresh target-object SHAs. Only the flat Contract is actually loaded, not its canonical
qualified duplicate.

| Frozen original source | SHA256 |
|---|---|
| `ModelWindowSelfCompression.lean` | `fb2d6e28d62a50864fc04c8641c003357d52b4c4c70b64c63cbb828d6e1af2e3` |
| `FixedFactorizationChartExtension.lean` | `f345e203cca44113a686c384b3ca6163dc038d19239ebf6d32d8c3509eeb9f14` |

## 4. Acceptance boundary

This review supports **independent PASS of these two new targets at those exact source
hashes**, not automatic integration of the entire old dependency chain. In particular:

- `CompactModelWindow` and the import-only FlatSource/FlatCollarGerm modules are the
  exact frozen parameter-local author objects. Their earlier nonauthor semantic/hash
  review did not constitute an independent fresh-five build or blanket chain acceptance.
- CX-001 `NormalizedHandleExtension` is selected from its actual author object. The
  original flat sample, development `TwoStageHandleExtension`/`SeamGoodPosition`, and
  selected time-pasting closure keep their recorded provisional/author-only roles.
- These are actual kernel-checkable proofs, not new axioms; “provisional” describes
  missing project-level semantic/receipt acceptance, which this two-source review does
  not supply. Standard-axiom success alone cannot replace that acceptance.
- The fresh build intentionally uses one flat Contract identity. It does not execute
  canonical import-only migration or prove that both duplicate Contract modules can load.

The specific fixed-chart/local-shrinking-domain gap is discharged by the new construction.
Actual cell subdivision, incoming-overlap identification and compatible finite regular
pasting are further consumers, not outputs of these two files. Full CX-101/B/S2 remains
unclaimed. No author source edit or mathematical correction is recommended.
