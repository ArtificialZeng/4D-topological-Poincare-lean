# Independent review: complete actual old-disk chart cover

**FINAL PASS.** The two frozen sources were read in full (247 lines), including all eight theorem proofs. Independent whole-source builds from an empty object directory returned official Lean 4.35.0 exit 0, empty logs, and no warnings. All eight public declarations were independently enumerated and queried; every axiom list contains only `propext`, `Classical.choice`, and `Quot.sound`. The compiled module-ownership census agrees with all eight source declarations, with no extra generated semantic public declarations. No mathematical defect or necessary source correction was found.

Independent process/session **58928** completed **DONE exit 0**. Neither source was authored by this reviewer. No author Lean file, canonical/reference source, old object, or shared configuration was modified. Both author object directories were excluded.

## Frozen files and inventory

| Source | Lines | Public | SHA-256 |
|---|---:|---:|---|
| `DiskRegionClassification.lean` | 172 | 7 | `536c9704249b0d3cbff852b3ab498e012ccb33b27c6d0754a23c7f2fbbfa9bb4` |
| `WholeDiskFlatness.lean` | 75 | 1 | `a964626b939dd909b937c4f1872fddee9fa9aafbf780be9261435efb93c0b114` |

There are no private helper declarations in the new files. All eight declarations are in `Poincare4D.CassonWholeCover`:

1. `kept_closedTube_eq_keptAttach`;
2. `outside_base_regions`;
3. `local_parameter_regions`;
4. `finite_disk_cap_or_uncut`;
5. `finite_disk_representatives`;
6. `outside_outer_eq_annulus`;
7. `local_port_is_outside_port`;
8. `every_disk_point_flat`.

## Complete quotient and closed-tube classification

`DiskRegionClassification.lean:20–50` handles a genuine point of the original `KeptSurface` lying on the **entire closed attaching tube**. It keeps the original tube parameter `q`, including its whole longitude. The actual whole-marked-page tube equivalence proves `(q.2 : Plane).im = 0`. The closed disk bound gives `‖q.2‖ ≤ r`; avoidance of the original **open** tube rules out `‖q.2‖ < r`, hence `‖q.2‖ = r`. The argument does not confuse open-tube exclusion with closed-tube exclusion.

The complex normal is therefore real and has real absolute value r. Since the original radius is positive, it is exactly `endNormal hr0 true = +r` or `endNormal hr0 false = -r`. The theorem identifies the original kept point with the actual `keptAttach` at that endpoint and the original `loopCircle` parameter. This is equality of the whole seam point, not only range inclusion or a selected angular subarc.

At lines 90–119, the proof first transports actual disk membership with the existing `range_disk` equality, then uses actual quotient induction on `Compression`. The cap branch returns an original `CapSource` point through the existing `originalCapParameter`. In the kept branch, a point on the closed tube is first proved equal to `keptAttach`, and the original adjunction coherence relation moves it to `capAttach` in the same original cap. Otherwise the point is genuinely off the entire closed tube. The inverse/forward cancellation of `finiteCompressionHomeomorph` is used only to express the original cap's parameter in the original `finiteSpanningDisk`.

Lines 125–146 consume the already proved original `kept_cases`, whose actual quotient definition and three-piece decomposition were inspected. The kept branch is exhausted by original local-kept annulus points, original outside-kept points, or the original full outer annulus. No desired cover, replacement disk, cleanliness certificate, radius change, or ambient chart is supplied as an input.

Throughout the consumer the radius is the same fixed `Round7FiniteOuterDiskRead.radius sign`; its positivity, strict protected-radius bound, and strip bound are already proved. The same `finiteSphereCompression`, `finiteCompressionHomeomorph`, cancellation coordinates, and old `finiteSpanningDisk sign` are retained. This is a statement about that actual one-kink construction for `sign : Fin 1 → Bool`, not an arbitrary finite-kink or original-manifold recognition theorem.

## Closed regions, original ports, and whole outer annulus

At lines 54–73, outside-base membership supplies `norm ≤ 3` and distances at least the original port radius from both original centers. The exact equality/strictness split gives the radius-3 outer circle, the two radius-`portRadius` inner circles, or the all-three-strict region. Equality cases are retained.

At lines 77–85, the complete closed local radial interval is either strict or one of its actual endpoints. The Boolean convention is correctly retained: `portSigma true = -gap` and `portSigma false = +gap`. No local boundary circle is omitted.

Lines 150–158 identify the original outside graph on norm=3 with the original outer annulus at **t=1**; the normal-rim endpoint is included. Lines 163–170 identify both entire local port faces, for either plumbing sign and every circle parameter, with the same original outside graph on the same fixed-radius port circle. The original signed port formula is consumed, and the point equality is passed to the existing outside-port chart. A phase-graph or chart witness is not introduced as a hypothesis.

## Actual whole-disk chart terminal

`WholeDiskFlatness.lean:19–73` consumes all branches of the proved classification:

- **Old caps:** the independently accepted A6 `originalCap_local_flat` applies to every point of the closed `HandleDisk`, including its complete attaching-circle edge. Its chart equation concerns the entire old disk, not just the cap.
- **Local-kept source:** strict radial parameters use A7's actual local-interior chart. Both closed endpoint faces are converted by the pointwise original outside-port equality to the new independently reviewed port chart, retaining the actual geometric off-closed-tube condition.
- **Outside-kept source:** the three equality cases use the complete old outer annulus at t=1 or the two actual port charts; the strict case uses the actual outside-interior chart.
- **Old outer annulus:** every source parameter is covered by A7's complete outer-annulus result. At t=0 the original outer boundary has the half-plane equation; all t>0 have the plane equation, including the closed normal rim t=1. The original source is not shortened to a strict annulus.

Every branch returns an actual `OpenPartialHomeomorph` from the **same S3** to E3, containing the original actual point. On its **entire open source**, membership in the **whole original `range (finiteSpanningDisk sign)`** is equivalent to a plane equation or to a half-plane equation. There is no remaining caller-supplied `hu`, region-cover certificate, or chart existence assumption in `every_disk_point_flat`.

## Precise limits

The terminal conclusion is exactly the stated plane-or-half-plane chart cover. It does **not** separately identify which disjunct corresponds to the intrinsic interior or boundary of the original D2 parameter, center the coordinate image at zero, or prove the boundary-normal trace equations required by stronger native interfaces. It is therefore not being silently upgraded to native `IsBicollared`.

The local charts do not construct a coherent global normal/product map, resolve agreement or injectivity of normal leaves between charts, or give a whole-retained-solid-torus pair recognition. There is no ambient unknotting, corrected full framing, Casson standardness, DET, proper five-dimensional product, or original four-dimensional endpoint claim. These limits are consistent with the author's `HANDOFF.md` and `GLOBAL_PRODUCT_PLAN.md`; the latter is a plan, not a proved consumer.

## Independent gate and provenance

The author final PASS was checked before starting this independent gate; both final source SHAs were rechecked. Development objects and author final objects were excluded. New compilation outputs live only in this review's initially empty `evidence/objects`.

All four port modules come from `casson_port_charts_peer_review/evidence/objects`; all seven A7 modules come from `casson_page_round7_peer_review/evidence/objects`. For both groups the gate checks prior independent PASS, source SHA, exact successful independent output path, and recorded fresh-object bytes. The remaining old sources, selected module objects, and all present loader sidecars are individually matched to A7's accepted frozen cache records. This preserves the independent A6 replacements, old39 cache, and exact old12 whitelist without substituting author objects.

Final mechanical results:

- **2** complete source builds, both empty logs / zero warnings;
- **8** source public / **8** compiled semantic public, no generated extras and no private helpers;
- **6,298** actual recursive source headers including implicit `Init`;
- **6,296** reused old module objects and **48,438** selected loader artifacts;
- **54,786** source/configuration/cache hashes, plus unchanged probe/audit inputs: **54,788** distinct tracked hashes, all unchanged before/after;
- all eight per-declaration axiom queries contain only the standard three;
- no source patches, forbidden proof tokens, unresolved imports, missing selected objects, or same-name new-source fallback.

Old library bodies are reused with explicit accepted provenance, not rebuilt or all newly semantically reviewed. This is a fresh two-source independent gate against identified caches, not a full-library rebuild.

Primary evidence is `evidence/verification.json`, with complete commands, tool version, durations, and exit/diagnostic records. The complete inventory, per-declaration axioms, true-header closure, selected object/sidecar paths, input hashes, fresh object hashes, semantic read record, and final review freeze are retained alongside it.
