# Independent review: actual closed-port ambient charts

**FINAL PASS.** All four frozen sources, including all 15 private helpers, were read in full. The 513-line batch was independently rebuilt from an empty object directory with official Lean 4.35.0. All four complete compilations returned exit 0 with empty logs and no warnings. Every one of the 31 public declarations was queried; each depends only on `propext`, `Classical.choice`, and `Quot.sound`. No mathematical defect or necessary source correction was found.

The independent gate process/session is **20366, DONE exit 0**. The reviewer did not author any of these four files. No author, canonical, reference, shared object, or old configuration was modified.

## Frozen sources

| Source | Lines | Public | Private | SHA-256 |
|---|---:|---:|---:|---|
| `PortPhase.lean` | 109 | 13 | 2 | `4fb2c2cc7068dd0529e03619cde295539c89bb6ca8a14b00b85cee618d923ac5` |
| `PortSurface.lean` | 126 | 5 | 0 | `4f9d54a004544812bfc6a9d33fc4b569f76b1fa9521b9cd35f48e05f224f9993` |
| `PortCharts.lean` | 210 | 10 | 13 | `f50ff8e1410ad799198a61e33a016478e0aa40990be0acb86f72756ce8ca566e` |
| `PortCoverage.lean` | 68 | 3 | 0 | `38194c7820fe44515a634e5c89d9dd337ba8b4252894350b96cb689e42ce14cd` |

The exact declaration inventory, including definitions, is in `evidence/declarations.json`. An independent compiled-module ownership census found precisely the same 31 semantic public declarations, with no missing or additional generated public declarations. The raw compiled constants, including implementation/private constants, are also retained in `evidence/compiled-declarations.json`.

## Mathematical review

### Radial phase across both sides of the port

`PortPhase.lean:14–49` proves that the actual open base annulus is bounded away from zero and defines

`radialProjection x = (max portRadius ‖x‖ / ‖x‖) • x`.

Its continuity, strict positive scale, exact norm, annulus membership, and identity on the high side are all proved. The projected point is an actual original `outsideBase` point; the constructor's membership comes from the proved high-side seam geometry. Thus `seamPhase` is the original continuous `surfacePhase` evaluated there, rather than an independently chosen desired phase.

At lines 69–107, the high-side phase is exactly the original outside phase. On the low side, radial projection lands on the actual port circle and preserves its unit phase. Applying the existing whole-port formula gives the signed expression `exp(phaseConstant) * (if negative then phase x else (phase x)⁻¹)`. Both signs and both Boolean ports are quantified. The equality case `‖x‖ = portRadius` belongs to both calculations, so the closed seam is included. There is no comparison of disjoint strict regions masquerading as seam coverage.

### Whole original marked-page equation

`PortSurface.lean:15–39` computes the signed Hopf product at every low-side point of the annulus. The actual `planeTwist negative` is used, and the conjugating sign is handled explicitly. The result is `x * planeTwist negative (normalRadius • seamPhase x) = (‖x‖ * normalRadius) • exp(phaseConstant)`. Cancellation is legitimate because the base annulus has nonzero radius.

At lines 45–87, `seam_surface_iff` uses the genuine canonical `seamMap_low`/`seamMap_high` equations. The low representative's boundary membership is obtained from actual quotient boundary saturation. The second Boolean port's realization is handled by the proved signed-swap Hopf invariance and norm preservation; it is not treated as an identical unsigned chart. The high representative is checked by original outside-graph membership. The resulting normal-vector equation is an equivalence for the actual quotient `surfaceSet`.

Lines 89–124 account for the entire additional outer-annulus component of `markedSurfaceSet`. The low side uses actual disjointness of the complete outer marking from the local block. The high side uses injectivity of the full outside inclusion and a strict base-norm contradiction with the original radius-3 outer circle. These arguments quantify the entire outer-annulus source, including its endpoint/rim parameters. Therefore `seam_marked_iff` tests the whole marked page, not merely the locally selected Hopf or outside piece.

The relevant existing `GeneratorSeifertSurface` quotient definition was inspected: its local and outside conditions descend via the whole-port compatibility theorem. Its full marked page is the union with the original outer annulus. The inherited membership facts used here are about that actual definition.

### Actual ambient charts and complete old disk

`PortCharts.lean:20–92` builds an open E3 domain: the first two real coordinates determine a point in the port annulus, and the third lies in `(-1,1)`. The normal boundary circle is parameterized by the actual varying seam phase multiplied by `Circle.exp` of the third coordinate. The canonical seam chart gives continuity and equality of the base and normal parameters. Nonzero normal radius, cancellation in `Circle`, and injectivity of `exp` on this interval prove injectivity. The interval bound is checked against the actual period. Whole marked-page membership is exactly the equation that this third coordinate is zero.

Lines 94–137 restrict the domain by the inverse image of the complement of the **entire closed attaching tube**. That complement is genuinely open, using the compact closed tube. No desired chart equality, flatness certificate, or product neighborhood is assumed. The actual parent inclusion and the original cancellation homeomorphism provide `sphereParent`; the map into the same S3 is injective by the independently established whole-parent embedding.

The reused A7 `ambientChart` theorem was read: it proves an injective continuous map from any actual open E3 domain into S3 is open, by invariance of domain, then constructs an actual `OpenPartialHomeomorph`. Its source is the entire image of the coordinate map, and evaluation there returns the original coordinate parameter. Nonemptiness here is supplied by the concrete chart-center witness `y`; it is not a geometric flatness premise.

At lines 141–153, the chart equation is transferred through A7's **whole** `sphereParent_mem_compression_iff`, which was read together with its cap/parent fiber proof. The old finite disk is the same `finiteSpanningDisk sign`, via the actual `range_disk` equality. The necessary positive radius, protected radius, and strip bound are already proved properties of the fixed finite radius. This is not a membership hypothesis about a selected compression piece. The result holds for **every point of the entire chart source**:

`x ∈ range (finiteSpanningDisk sign) ↔ portChart sign b y x 2 = 0`.

At lines 163–208, every actual phase-graph point in the full open port annulus obtains such a chart. An arbitrary marked seam point obtains the required graph representation from `seam_marked_iff`; the caller does not supply it. Both closed port circles lie in this annulus, subject to the explicit geometric tube exclusion discussed below.

### Direct original outside-port consumer

`PortCoverage.lean:15–48` takes an arbitrary original `z : outsideBase` satisfying its exact port-circle equation. It sets `x = z - center b`, proves annulus membership, and calculates `pagePoint negative b x = outsideSurface negative z` using the actual high-side seam formula at equality. This preserves the original outside point and its normal phase; it is not only an equality of ranges.

The terminal `outside_port_local_flat` at lines 52–66 then gives the real S3 ambient chart and the same whole-old-disk plane equation at every such original point outside the closed attaching tube, for either sign and either port. No new embedding, desired flatness, standardness, or global product hypothesis appears.

## Exact scope and exclusions

The `hu` input in the last three geometric terminals means precisely avoidance of the entire closed attaching tube. It is an explicit geometric location condition, not an assumed chart/normal/product conclusion. The current batch does **not** prove that every point of a complete port circle satisfies `hu`: some may lie on the removed tube and require the separately proved cap charts. Likewise this batch does not assemble all chart families into a complete old-disk atlas or prove that a region classification covers every point.

The ambient charts here are topological partial homeomorphisms. No smoothness of the generally continuously extended outside phase is asserted. The batch does not construct a coherent global normal/product neighborhood, identify the full retained solid-torus pair with an independent Kirby model, prove preferred framing, Casson standardness, DET, the proper five-dimensional product theorem, or the original four-dimensional endpoint.

## Independent verification and cache provenance

`verify.py` reuses the author's explicit A7-closure gate structure in this new review directory, with all four new objects freshly built here. Both author new-object directories are excluded; no same-name fallback exists. The three imported A7 modules are exclusively the independent objects from `casson_page_round7_peer_review/evidence/objects`:

- `ActualUncutBoundary`;
- `PageChartFromCoordinates`;
- `FiniteOuterDiskRead`.

For these three, the gate verifies A7's PASS status, exact frozen source SHA, successful independent whole-source output path, and recorded fresh-object SHA. Every other reused source, selected object, and present loader sidecar is individually checked against A7's accepted cached provenance and then hashed before and after this gate. In particular, the A6 independent replacements, old reviewed research objects, and exact old whitelist remain the accepted A7 selections; no author A7 object is substituted.

The final mechanical counts are:

- **4** whole sources; **31** source public / **31** compiled semantic public; **15** private helpers;
- **6,292** recursively resolved actual header sources, including implicit `Init`;
- **6,288** reused old module objects and **48,430** selected old loader artifacts;
- **54,768** source/configuration/cache hashes plus the unchanged inventory/audit input hashes, **54,770** distinct hashes in total;
- all four whole logs empty; no warnings; all 31 per-declaration axiom lists contain only the standard three;
- no source patches, missing objects, unresolved imports, forbidden tokens, new-source fallbacks, or extra generated semantic public declarations.

All tracked inputs and selected cached artifacts are unchanged before and after. The fresh sources, inventory, audit, source freeze, command logs, and independent object hashes are retained. Old dependencies were reused with their explicit provenance; this is **not** a new complete library rebuild or new semantic re-review of every old dependency.

Primary records: `evidence/verification.json`, `evidence/AxiomAudit.lean`, `evidence/axioms-by-declaration.json`, `evidence/declarations.json`, `evidence/compiled-declarations.json`, `evidence/generated-public-census.json`, `evidence/cache-reuse.json`, `evidence/resolved-real-headers.json`, `evidence/hashes-{before,after}.json`, and `semantic-read.json`.
