# Independent A7 review: actual old-disk ambient charts

**FINAL PASS. No mathematical blocker or required source change found.**
All seven frozen sources, including every private helper, were read in
full: **1,341 lines**, **70 explicitly declared public items**, and
**67 private helpers**. `semantic-read.json` records the exact read hashes.
The separate fresh kernel gate additionally discovered and checked one
public generated congruence theorem, for **71 total axiom queries**.
No author, canonical, reference, shared environment, or old object was
modified. The final successful process/session `86685` terminated with
exit code zero; no compilation remains running.

## Frozen sources and declaration census

All paths in this table are under `casson_relative/round7/`.

| Source | Public / private | SHA-256 |
|---|---:|---|
| `ActualUncutBoundary.lean` | 16 / 4 | `879fb17b3397b2cb550220da17fac04aff9cc63aab0a0169d7ddde1ba55a1cac` |
| `PageChartFromCoordinates.lean` | 6 / 0 | `b6969b4a9c50949687ea4b857127bd023997a03ff229cf50534047d96b6364d2` |
| `FiniteOuterDiskRead.lean` | 10 / 0 | `7ac1dd328fcf71dfcec17ac1103cde0f01cc6490907b35bbddb7724fdc698530` |
| `OuterBoundaryHalfPlane.lean` | 12 / 8 | `bded4716f3ce01a268867f1e82abccadaf3ae941767813da6a7c5d9b7b337ffd` |
| `OutsideInteriorCharts.lean` | 8 / 14 | `e9c5411d483359cd05398d1e27d43e0d53989e8a99547cde07e71aede6a78db7` |
| `LocalInteriorCharts.lean` | 9 / 18 | `92658e20eb2e0424c4537ca25a60911c5e7601131ec3a5865dc828f428e3efc4` |
| `OuterRimCharts.lean` | 9 / 23 | `f477e686263e36d94a27cdc60841ba3c59259a00ad6fe67c745708e5dbacb435` |

The author `FREEZE.json`, including its static failed-attempt snapshots
and successful source/log/output records, remained unchanged. These are
the same original old spanning-disk and finite filled-space coordinates,
not a replacement model disk.

## Mathematical review

**Actual uncut parent (`ActualUncutBoundary`, 184 lines).** The removed
set is the image of the **whole closed** restricted attaching solid torus.
The parent map uses the literal ordinary-adjunction lower inclusion.
Its injectivity/topology follow from the full handle-attachment injection,
and its S3 membership consumes A6's proved parent-boundary theorem; S3
location is not an additional hypothesis. The entire old compression
membership equivalence examines both quotient branches. A handle/cap
fiber would place the parent point in the excluded closed tube and is
therefore impossible. For a kept-parent representative, actual lower-map
injectivity transfers the original marked-page condition. The converse
constructs the same kept-surface representative. Cancellation injectivity
then transports this complete equivalence to the same S3.

The entire original closed outer marking is uncut by the genuine protected
collar theorem, including the closed normal-disk edge. Its marked-page
read is the exact radial segment `t∈[0,1]` times the original surface phase,
not a statement about the center circle or a homology class.

**Whole retained torus (`FiniteOuterDiskRead`, 66 lines).** The actual
small radius is derived from the existing finite tube radius; positivity,
protected-radius and ribbon-width bounds are proved. The full old-disk
range is unchanged under the existing complete disk homeomorphism.
`finiteOuter_original_mark` and its corrected-mark counterpart identify
**every** closed normal-disk parameter in the same original
`FiniteSingleCancellation.Filled sign` and `finiteBallCoordinates`.
The corrected-mark statement explicitly retains `markingTwist`; it does
not silently identify that twist with a preferred framing.

**Chart construction (`PageChartFromCoordinates`, 57 lines).** The
invariance-of-domain argument is applied to every open subset of the
actual E3 source of a continuous injective map into the actual Euclidean
unit S3. It proves an open map, then forms the inverse partial
homeomorphism. All subsequent concrete maps supply their own actual
open domain, injection and membership equation. No desired ambient chart,
flatness certificate, or neighborhood equivalence is a premise of the
concrete consumers.

**Every original outer boundary (`OuterBoundaryHalfPlane`, 212 lines).**
The true normal parameter `(u+i v)*surfacePhase` varies both transverse
coordinates, including negative `u`; it does not keep the normal center
fixed. The whole-disk/whole-torus read becomes exactly `v=0 ∧ 0≤u` on
the complete chart source. The angular interval has length strictly less
than a full period, and the scalar and phase cancellations prove actual
injection. Surjectivity of the angular parameter and the original
radius-eight boundary formula give the terminal at **every** original
boundary parameter, with the whole-source half-plane equation.

**Strict outside region (`OutsideInteriorCharts`, 204 lines).** The
base norm is strictly less than three, both port distances are strictly
larger than the port radius, and the phase coordinate is genuinely open.
The actual normal norm equals `normalRadius`, proving physical-boundary
membership. The outer-annulus alternative is excluded by the strict base
norm. The remaining marked-page condition is exactly zero phase. The
open domain is then restricted by the complement of the full closed tube,
and the complete old-disk membership equivalence applies. The final
inputs specify this geometric region; they do not supply a flat chart.

**Strict local region and the closed phase read (`LocalInteriorCharts`,
292 lines).** The initial phase calculation is valid on the **full closed
local piece**, including both port faces. It retains the actual weighted
`localCoordinates`, signed `planeTwist`, actual plumbing quotient and
actual Hopf product. The two sign cases are explicitly handled. The
outer-annulus alternative is excluded by the actual outer/local
disjointness theorem. For the ambient chart, however, the radial
coordinate lies in the **strict** local flowbox. The terminal constructs
its real angular coordinates at every such old local-annulus point;
it does not assume a chart witness. The closed phase equation alone is
not a construction of a chart across the closed port face.

**Whole outer annulus and rim (`OuterRimCharts`, 326 lines).** The corner
coordinate uses actual collar time `−min(h,0)` and normal norm
`normalRadius−max(h,0)`. For negative `h` the point lies on the original
outside normal face; for positive `h` it lies on the original outer radial
face. The two formulas agree at the original rim. The phase is evaluated
at the **actual inward-collar base point**, so it does not replace the
outside surface by a constant outer phase. Injection across the corner
recovers time and norm from the genuine collar injection, then recovers
`h`, angle and phase. Positivity of the norm avoids collapse. The complete
marked-page and old-disk equation is exactly `v=0` on both sides.

For each actual old annulus parameter `t>0`, the explicit insertion
`h=normalRadius*(1−t)` lies in the source; this includes `t=1`, the complete
normal rim. The `t=0` case is separately supplied by the actual outer
half-plane chart. Thus `every_outer_annulus_flat` covers the **entire**
old annulus with its original parameters, including both ends.

## Fresh kernel gate and the generated declaration

`evidence/verification.json` records independent official Lean **4.35.0**
compilation of all seven complete sources into initially empty independent
objects. Every whole-source log has **zero diagnostics and warnings**.
The independent source census agrees with the author's 70 explicit items.

The compiled-environment module-ownership census found 206 constants:
135 private/compiler implementation details and **71 semantic public
items**. The extra public item is
`Homeomorph.addRight.congr_simp`, generated while compiling
`LocalInteriorCharts`. All **70+1** items were individually queried.
The generated theorem uses only `propext` and `Quot.sound`; the complete
axiom union is the standard three `propext`, `Classical.choice`,
`Quot.sound`. No proof placeholder, new axiom, unsafe declaration,
unresolved import or missing object was found.

The first independent attempt correctly stopped its inventory assertion
after detecting this extra public theorem; all seven source builds had
already passed. That complete attempt and diagnostic query are preserved
under `attempt1-generated-census-stop/`. Only the review checker was
adjusted. The final gate freshly rebuilt all seven sources again and
included the extra query in its frozen audit input from the start.
No author source change was needed.

## Cache/provenance and hash scope

All four A6 author objects were replaced by the actual objects under
`casson_cap_round6_peer_review/evidence/objects`. The accepted old-chain
objects are exactly **39** independently reviewed sources, plus exactly
the inherited **12** prerequisite aliases from the earlier whitelist.
No broader author research fallback or A7 object was permitted.

The actual recursive header closure includes implicit `Init`: **6,292**
real sources. All **6,285** old selected modules and their loader artifacts
are individually recorded. **48,427** selected old `.olean`/private/server/
IR and sidecar artifact hashes, together with source/configuration and
static-checkpoint files, give **54,879** distinct tracked hashes; all are
unchanged before/after. Since these seven fresh modules have bare module
names, they introduce no partial `Mathlib`/`DifferentialGeometry` namespace
prefix; no namespace overlay or shared cache write is needed.

`accepted-research-provenance-addendum.json` also validates all **55**
selected research dependencies. The 39 object bytes match the already
completed A6 peer's reuse record; all 12 aliases match the exact inherited
source/object whitelist. Each A6 peer source/hash and successful compile
output path is checked, and the actual selected peer objects are also
byte-identical to A6's separately frozen output hashes. This latter byte
comparison does not substitute author objects into the selected path.
All 161 addendum hashes were stable during the read-only check.

The selected old bodies were reused, not rebuilt. This is a full fresh
seven-source review and complete tracked-reuse gate, not a whole-library
clean rebuild. Exact commands, environments, inventory, private names,
compiled ownership, queries, source/cache provenance and hashes are in
`evidence/`; `verify.py` and `verify_cache_lineage.py` reproduce the checks
with an empty independent object directory.

## Explicit remaining obligations

The **closed inner port circles** outside the A6 cap/seam charts are not
covered by these strict outside/local ambient charts. The full closed
local phase equivalence does not remove this gap. A complete cover theorem
for every old disk point has therefore not been assembled.

Nor does this batch construct a coherent global normal/product
neighborhood, a complete marked solid-torus comparison, or the entire
relative pair standardization. Full torus parameter reads and the proved
local plane/half-plane charts do not themselves establish these global
contracts. Preferred Kirby framing, ambient pair recognition and the
original 4D theorem are not claimed.

`full_original_theorem_proved=false; submitted=false`.
