# Actual ambient norm/derived-chart bridge — AUTHOR FINAL PASS

The sup/Euclidean OPEN ambient chart mismatch is actually resolved. Three new
whole sources construct a norm-preserving global ambient change and consume
the real expanded derived-cell chart to produce a real open chart in the
four original local physical models. Their core and attaching images are the
SAME original cell and lower trace. This is an author result pending
nonauthor review; it is not a complete finite spatial assembly or S2 proof.

## Produced maps and exact original consumer

Namespace: `LashofNormChartBridge`.

`AmbientNormChange.lean` produces `unitSphereNormChange e` for a genuine
`e : E ≃L[ℝ] F`: `x ↦ ‖e x‖⁻¹ • e x` on unit spheres, with the actual
`e.symm` formula inverse and both continuity proofs. Its denominator is
proved nonzero. The reference `sphereRadialHomeomorph` then gives
`normChange e : E ≃ₜ F` with `‖normChange e x‖=‖x‖` at EVERY point/radius,
and the same inverse-norm equality. This is not just a closed-ball pair map.
There is no supplied desired sphere homeomorphism or positive-dimension
hypothesis. Empty unit spheres in dimension0 are genuinely handled by the
same valid formulas/proofs.

`PhysicalNormCharts.lean` applies this to the actual
`EuclideanSpace.equiv (Fin n) ℝ`, producing `supToEuclidean n` and
`roundProduct k` on the whole ambient product. Each factor norm is preserved,
forward and inverse. `roundProduct_matching` and its image theorems match
whole core, attaching set, OPEN expanded region and collar exactly.
`ambientZero/Two/Three` have the literal old physical target types.
`ambientOne` uses a real Fin1-to-ℝ equivalence plus the accepted actual
`oneCoordinates.symm`, and proves the two original coordinate-norm equations.
`oneToRound` and its norm equations retain the original Euclidean4 p1 model,
rather than silently substituting a differently normed four-dimensional
product. All old/frozen source bodies are unchanged.

`DerivedChartNormBridge.lean` actually invokes the existing
`CompressedProtectedChart.exists_protected_expanded_chart` with the original
complex, cell, old open U/V and closed D. Its original cell equation has
FREE RADIUS1/2. Therefore precomposing only by `roundProduct.symm` would be
wrong. `compressedRoundCoordinates` is a genuine whole ambient homeomorphism
which additionally scales the free factor by1/2. Its norm equations give the
exact original cell as side/free≤1, and original trace as side=1/free≤1.
The actual composition of open embeddings constructs the new chart, with
SOURCE=univ, both whole image equalities, all points in original U\D,
entire side-unit hypersurface (ALL free coordinates) in original V,
original-star containment, exact previous-cell relation and same-index
avoidance. The source contains the entire physical expanded OPEN region.

Actual public geometric terminals:

- `exists_round_protected_expanded_chart`: all k≤4, on the genuine round
  factors. For k=0,2,3 these are definitionally the literal actual local
  lifting spaces.
- `exists_one_protected_expanded_chart`: a separate real precomposition by
  `oneToRound` gives the chart on ORIGINAL Euclidean4. Its full original
  `handleCore` image is exactly the original cell, and original `attaching`
  image exactly the original lower trace. It also retains original U/V/D,
  star and whole side-unit-hypersurface statements.

The complete mathematical argument and direct open-chart lifting consumer
are detailed in `PROOF_NOTES.md`. The genuine new chart, source=univ and
image equations are ready for the separately assigned actual
`of_openPartialHomeomorph` local lifting transport and protected adjoining.
No chart, local filler or wanted global homeomorphism replaces this output
as an input. The complex/manifold-with-boundary/selected-cell premises are
exactly those of the existing real derived-cell producer. A global
triangulation of an arbitrary topological manifold is not postulated.

## Identity and dependency discipline

The existing local physical RF closure already imports the actual RAW
`DerivedHandlePair`. Trying to import the canonical-qualified copy of the
derived chart produced a real duplicate-declaration error. The failed
loader/chart logs are preserved. The final source uses the exact existing
RAW `CompressedProtectedChart` already present in the frozen peer6 bank:

Source SHA326216d8546e96857209ba176b3699eb256e81397011d14455cd06aace324212;
peer013 physical main SHAea1d5a71f71bb53045ae33f55aa552cb3665fac58771fbc4398fd4de16f60d08.

No compatibility proof copy, contract renaming or second copy of the same
declarations is used. The formal loader checks a single flat
`LashofHandleContract` and derived-chart identity. The development per-file
namespace overlay used for diagnosis is NOT used by the formal environment.

The only TWO inherited modules absent from peer6's bank are the actual
reference `SphereSuspension.RadialExtension` and `Homeomorph.SphereExtension`.
Their complete proof bodies were read. Their selected physical objects and
source hashes exactly match the ROOT_ACCEPTED canonical native index in
legacy `proper_flow_review/resume-007` (accepted860 checkpoint), whose receipt
and verifier digest were checked. Only these two explicitly enumerated
extra source/main bindings are admitted; no arbitrary additional native
module is allowed through that index. They remain cached accepted references,
not new fresh source rebuilds or a new review of the historical library.
They were also included in this run's strict all-owned native audit.

## Official fresh/native result

Session75829 completed normally. Official Lean4.35.0 commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Own `evidence/objects` was empty
before compiling the three COMPLETE new sources in dependency order.

| Actual module | Fresh whole source? | All owned declarations |
|---|---|---:|
| AmbientNormChange | yes | 16 |
| PhysicalNormCharts | yes | 42 |
| DerivedChartNormBridge | yes | 9 |
| reference SphereSuspension.RadialExtension | cached | 10 |
| reference Homeomorph.SphereExtension | cached | 15 |

All three new whole sources,394lines, had ZERO diagnostics. The native reader
with `setExporting false` audited all67 new declarations (46 ordinary public,
6private,21internal including those private names) AND25 cached reference
declarations. Each actual module-owned declaration, including private and
generated declarations, is safe, nonpartial, not an axiom, has no
`implemented_by`, and transitively uses only propext/Classical.choice/Quot.sound.
No name-prefix shortcut was used. Counts and statements are in
`evidence/all-owned.json` and the full native log.

Actual6922 loaders=3exact fresh targets+6919reused old source/main pairs.
All13884 controlled hashes stayed fixed before/after. Exact selected/physical
paths and source bindings are retained in
`evidence/inherited-source-object-pairs.json`. None of the three new targets
can fall back to an old author/development object. Old dependency closures
and all historical companion-artifact trees were NOT rebuilt/rechecked.
Historical flat/sample/generic-factorization/opposite-review role boundaries
remain unchanged. This is author verification, not nonauthor or Claude
reciprocal acceptance or canonical/Git promotion.

Development records are preserved: physical-01 had simplifier/Opens coercion
elaboration errors and deprecated simp names; the canonical-qualified loader
first showed namespace shadowing and then the real duplicate module identity;
chart-02 needed explicit `Classical` and `include hs`. All were resolved in
the owned new source/environment without old source/cache edits. The final
formal run had no failed attempt. No Git mutation or write outside this scope
was performed.

Verification SHA256:
`c82b5ea006c0cc0e7144b3f14cf4cd9bc52df917ef694bb72d29e53ad1c5b40b`.

## Remaining proof boundary

The precise norm/open-chart gap is now closed. The whole finite protected
derived-cell ordering and actual stage assembly, punctured top4 collars and
proper omission, and local A/formal comparison for absolute realization are
still separate obligations. The k=4 geometric chart is NOT a k=4 local B
lifting theorem. No full B, S2 or Poincare conclusion is claimed here.
