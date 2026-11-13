# One-triad contract R3

Status PARTIAL. The side-free one-triad contract and its no-handle instance
are delivered. The five-dimensional cancelling-pair instance remains OPEN.
The original `poincare_4d_topological` remains INCOMPLETE.

## Delivered mathematical statements

`ProductInstance.noHandles` has the exact type

```lean
OneTriad NoHandles.X NoHandles.X NoHandles.X Sphere4 Sphere4
```

Here `NoHandles.X = Sphere4 × unitInterval`. Its intrinsic smooth boundary
is its lower and upper faces. Both end collars and both regular-level
collars have smooth forward and inverse maps on their actual domains.
The height derivative is surjective. The two regular cuts are 1/3 and 2/3.
Each characteristic layer has zero handles and is its literal empty
adjunction quotient. The initial, middle and final characteristic spaces
are product copies. Their regular-cut homeomorphisms have lower-fixed
transports ending at the characteristic inclusions.

`ProductInstance.noHandles_boundary_zero` proves

```lean
ProductInstance.noHandles.boundary = 0
```

The coefficient map is defined using the actual pair connecting map,
the inverse of the embedded old-stage range, absolute-to-relative homology
and the characteristic bases. The bases use the actual relative singular
groups for the entire old stage. The lower relative groups vanish by an
explicit deformation retraction and the actual pair exact sequence.
The class-lift square and its injectivity use those same groups and maps.

`OnePair.orientedIncidence_one` proves

```lean
OnePair.orientedIncidence = (1 : ℤ)
```

Its scope is the factor spheres `(s,p)` and `(p,s)` in `Sphere2 × Sphere2`.
They are smooth closed embeddings with exactly one intersection. Their
actual derivatives, expressed in a shared product-model frame, sum to the
identity. The determinant sign in that frame is +1. The file supplies no
five-dimensional attaching quotients or pair-homology comparison.

## Contract and the predecessor obstruction

`TriadContractR3Target.lean` is frozen by `TARGET_FREEZE.sha256`.
The contract describes a compact smooth five-triad with empty side boundary.
This side-free scope was selected to fit the completed product instance.
It has no ambient `OriginalRealization` parameter and supplies no map from
an original Morse exhaustion to an instantiated triad.

The filtration contains actual closed embeddings, finite disjoint handle
families, attaching feet in the predecessor's outgoing face, quotient
realizations, cell/seam equations, preserved lower faces and the complete
outgoing-face formula including free-face corners. Standard smooth handle
structures are requested per present handle label. Characteristic cells
are smooth with injective derivatives in the final triad. Attaching feet
are smooth in their regular realizations. The empty instance satisfies
these per-label obligations by elimination of `Fin 0`.

Every generator comparison is the actual characteristic cell pair map.
Incidence, coefficient export, class-lift map and handle traces use the same
filtration. The ascending belt and descending foot tubes obey their literal
handle-coordinate equations. Each existing three-handle trace is nonempty.

`predecessor_transport` proves that a point in both a 3-handle's foot and
free face has different images under the regular middle realization and
the final characteristic cell map. The regular image has height `cuts 1`
and the characteristic free-face image has height 1. The transport records
both endpoints and fixes the lower face throughout. No equality of these
two images is required by the contract.

## Item 2 residual obligations

A genuine cancelling-pair term requires an initial product stage, the
2-handle quotient with outgoing middle `S² × S²`, the 3-handle quotient,
their actual face and smoothness proofs, regular-cut collars/transports,
and characteristic singular-homology bases identifying their connecting
map with coefficient 1. `InstanceOnePair.lean` contains the middle-sphere
calculation only. These five-dimensional constructions are the missing
inputs to `OneTriad`, including `filtration`, `homology`, `regular` and
`marks`. Their absence was recorded and item 3 continued with item 1.
No failed official build was consumed for this mathematical gap.

## Adversarial checks

Probe 033 `RejectedVacuity.lean` exits 1 with four expected diagnostics.

- Updating `boundary` fails because it is derived.
- Updating `threeTrace` fails because it is derived.
- Reusing `Classes G` after replacing `G` by arbitrary `K` fails its type.
- Identifying the regular middle image with the characteristic cell image
  by reflexivity fails.

Probe 034 `PositiveGuards.lean` exits 0. It checks the canonical coefficient
export, nonempty actual traces per label, the semantic contradiction caused
by a same-point predecessor identification, and the instantiated product
contract. The predecessor contradiction is conditional on an actual
corner and an existing handle label.

## Build and audit evidence

All commands run inside this scope. Official builds use only
`python3 environment/build.py <Module>` with Lean 4.35.0 and the prepared
240-second / 8-GiB limits. Probe commands use only `dev/probe/run.py`.

| Module | Official receipt | Exit |
|---|---|---:|
| InstanceNoHandles | build/InstanceNoHandles-001.json | 0 |
| InstanceOnePair | build/InstanceOnePair-001.json | 0 |
| TriadContractR3Target | build/TriadContractR3Target-001.json | 0 |
| Instances | build/Instances-001.json | 0 |
| AuditR3 | build/AuditR3-001.json | 0 |

The official `AuditR3-001` and probes 032/035 pass the throwing audit over
548 owned declarations and 46,391
closure constants. It checks exact anchor types, owned safety, absence of
owned axioms and derived-map field status. It includes private/generated
names. The explicit multi-root closure walk looks up every encountered
constant before consulting its visited cache and throws if lookup fails.
It traverses types, definition/theorem/opaque bodies, mutual inductives,
constructors and recursor reduction rules. Its axiom set is exactly
`propext`, `Classical.choice`, `Quot.sound`.

The audit uses imported receipt-bound objects. Dependency sources have
existing provenance and were not rebuilt in this task. The official audit receipt and final source fingerprints are recorded in `HANDOFF.md`
and `FILES.sha256`.

Failed official builds are zero for every module. Failed probes by module
are listed in `HANDOFF.md`, including the single intended negative run.
The limits remain unexceeded. All writes stayed within the assigned scope.
No environment changes, Git state changes, network calls or sub-agents
were used.
