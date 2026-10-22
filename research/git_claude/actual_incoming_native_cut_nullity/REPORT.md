# CL-ACTUAL-INCOMING-NATIVE-CUT-NULLITY: author report

Claude proof engineer (LEAD-011), branch `agent/claude`, exclusive scope
`research/git_claude/actual_incoming_native_cut_nullity/`.
- Contract: integration `4da63da0e` (`coord/lead/tasks/CL-ACTUAL-INCOMING-NATIVE-CUT-NULLITY/TASK.md`).
- Spec: CD `ef82fbe09`.

## Result

Both frozen targets are proved with official Lean 4.35. The axioms are only `propext`, `Classical.choice` and
`Quot.sound`.

| frozen target (`IncomingNativeCutTarget`, unchanged) | proof |
|---|---|
| `actualIncomingMarkedCutNullityTarget` | `actualIncomingMarkedCutNullity_holds` (`IncomingMarkedCut`) |
| `actualIncomingNativeCutNullityTarget` | `actualIncomingNativeCutNullity_holds := native_cut_of_marked_cut actualIncomingMarkedCutNullity_holds` |

**Target 1.** For every original `T`, `hT : NoTerminalVertices T`, depth-one `v`, kink `j` and `β`, there is
`H : C(I × Circle, ieSet T v)` with these properties:
- `fVal (H (0, z)) = innerTorPoint T v j (z, β)` for every `z`, with the literal original quotient value;
- `H (1, z) = H (1, 1)`.

The codomain is the SAME `ieSet T v`. It is not the old `saSet`, and no opaque filling range is assumed.

**Target 2.** This is the supplied checked reduction applied to that proof, on the SAME `ieFamily` atlas and the
SAME `ieMarkedChart`.

## Commits

| commit | content |
|---|---|
| `cf491aa76` | ACK, plus a byte-for-byte freeze of the target and the three supplied helpers (`TARGET_FREEZE.sha256`, rechecked OK before every commit) |
| `4a0dad20c` | The four proof modules with their `-001` receipts |
| (this commit) | Audit module, audit receipt, REPORT and MANIFEST |

## Receipts

All receipts come from official `environment/build.py`, with exit 0 on the first attempt.

| module | receipt | peak RSS |
|---|---|---|
| IncomingCutGeometry | `-001` | 4.10 GB |
| IncomingMeridian | `-001` | 3.94 GB |
| IncomingWGenerator | `-001` | 3.92 GB |
| IncomingMarkedCut | `-001` | 3.80 GB |
| AuditIncomingNativeCut | `-001` | 4.65 GB |

The frozen target and helpers keep their earlier `-001` receipts. MANIFEST.json lists every hash.

**Development probe.** The proofs were first developed in a scratch probe. It used the same `lean` and the same
`LEAN_PATH`, and it left no receipts, so it is not evidence. Its compile errors were fixed before the official
builds:
- the `Path.map_symm` direction;
- implicit `n` placeholders, which are now explicit;
- a strict convex bound that `nlinarith` could not close, now done by a case split;
- a nonexistent `Homeomorph.toContinuousMap` field;
- in the audit, a structure-instance syntax error in the raw consumer;
- in the audit, a consumption check that missed generated `proof_k` auxiliaries. The check now follows them.

## Geometry: what was actually built

There are three ways a point gets into the SAME `ieSet`. Each one is proved from the actual predicates.

| kind | lemma | statement and source |
|---|---|---|
| M1 | `ie_of_childInterior` | A non-boundary point of block `v` lies in `depthOneSet ⊆ saSet ⊆ ieSet`. |
| M2 | `ie_of_outerMark` | A child outer mark with normal `< normalRadius` is an ORIGINAL incoming corrected seam point. This uses `outerMark = correctedMark ∘ markingTwist⁻¹`, and `markingTwist_normal` keeps the norm. The point then enters through `footprint_sub`. |
| M3 | `ie_of_rootTrack` | A positive-time SDR track of a parent boundary point off the outer marks is a depth-0 parent interior point (`track_props`). It enters through `footprint_sub`. |

`liftIe` restricts the codomain only after a full-range proof.

### A. The original second-core meridian contracts in ieSet (`ieMeridian_null`, s = 1/2)

Every map is the literal old formula; only its codomain is restricted:

1. **`seamSlide`.** Before its last instant it uses M1: the base norm `slideHeight < outerRadius` and the
   normal `1/16 < 1/8`. At the last instant it uses M2, via `slideOutside_one`.
2. **`outerSlide`** (the `outerArc` slide). M2 at every point.
3. **`descendedAt`** at `faceBPoint`, over times `r·s`. At time 0 it equals the outer mark (`outerMark_eq_tube`)
   and uses M2. After that it uses M3 (`explicitAttachMap_mem_boundary`, `explicitAttach_ne_outerMark`).
4. **The `angleFamily` stages** `dispRot`, `dispLin` and `dispRad`. M3 (`faceLocal_boundary`,
   `faceLocal_ne_outerMark`).
5. **The parent torus square in ieSet** (`IncomingCutGeometry`):
   - `ieRootPt` and `ieAnglePath` give the paths `ieZEps`, `ieZCross`, `ieWCross`, `ieToCorner`, `ieZCorner` and
     `ieWCorner`. Their homotopies are the explicit old squares.
   - The ORIGINAL transport map is rebuilt as `ieTransport`. It uses `trPoint`, which is `transportFun` at the tube
     scale, and is M3 by `transport_good` and `block_ne_outerMark`. Its basepoint track is literally
     `tubeLongitude` (`transport_track`, `longitude_block`). That track equals `longitudeAt` definitionally.
     `original_longitude_nullity_in_ie` (C4, transferred) then contracts it, so the square makes
     `Z_x^ε ≃ W_x` (`ieZEps_homotopic_wCross`).
   - The generic `q_commutator` kills the corner commutator (`ieCornerCommutator_null`).
   - `ieSquareEnd_null` gives the square loop.
   - `ieCornerLoop_val` identifies the corner loop pointwise with the old explicit `cornerLoop`, via `Path.map`.
     This lets the value identity `cornerLoop_eq` be reused.

### B. The strict W-generator (`IncomingWGenerator`)

The old `meridianTransport` and `faceCircle` (first radius 1/8, physical boundary) are NOT used. The audit
forbids them in the closure.

1. **`strictTransport`.** It runs on the SAME joint pushoff and the SAME meridian normal, along the straight path
   from `2i` to `center (j, false) + (7/64) i`.
   - The imaginary part is `(1-τ)·2 + τ·7/64 > 0`, so the path misses every real hole centre.
   - The norm is `< outerRadius` (strict convex bound).
   - Each point is non-boundary by the actual `pushOffInterior_holds`: M1.
2. **The strict end.** By `pushOff_eq_sheet` on sheet `false`, it is `sheetPoint (7/64·i, meridianRadius·z)`.
3. **`radCircle`.** The first radius stays at 7/64 and the second goes from `meridianRadius` to
   `faceRadius = 24/128`.
   - Points are interior by `localInclusion_interior_iff`, since `7/64 < 1/8`.
   - They are off the core, since both coordinates are nonzero.
4. **The end of `radCircle`.** It equals the ORIGINAL `innerTorPoint (i, z)` (`radCircle_one`, through
   `InteriorLine.torAt_one` / `radialAmbient`).
5. **The w-line.** The w-line of the whole ORIGINAL inner torus `ieTor = saIncl ∘ torAt 1` is the meridian, so it
   is null (`ieWLoop_null_base`). `lineLoop_homotopic` moves it to every base.

### C. Marked cut (`IncomingMarkedCut`)

1. The actual `interiorChildLineNullity_holds` (with `k = 1`) is included from `saSet` into `ieSet`. This gives the
   signed line `(-ε, 1)`.
2. `zLoop_null_of_line` takes `ε = epsZ (T.sign 1 v j)` and `epsZ_mul_self`. This gives the line `(1, 0)`.
3. The true `phaseCoordinate.symm` then passes to the literal `Circle` parameter. `β` and both original angles
   are kept pointwise.

## Audit (`AuditIncomingNativeCut-001`)

- **Origin of names.** The two targets, the supplied helpers and about 50 consumed original declarations each come
  from their original modules.
- **std3 and safety.** All 143 declarations in the eight owned modules pass the std3 gate and have no
  unsafe/partial/implementedBy. 61 of them are private or generated.
- **Exact types.** Both proofs have exactly the frozen target types.
- **Transitive closure** (84166 names). It contains none of these:
  - old opaque nullity theorems: `lemma41_meridian_filling`, `longitudeNull_holds`, `correctedParallel_null`,
    `seamSlide_holds`, `tubeMeridian_holds`, `torusCommutator_holds`, `transport_holds`, `depthTwoLoop_null`,
    `child_lineLoop_null`, `squareEnd_null`, `cornerCommutator_null`, `zEps_homotopic_wCross`, `zCross_conj`,
    `wCross_conj`, `wLoop_null_base`, `coordinateLoops_holds`, `torusPi1Zero_holds`;
  - old trap maps: `meridianTransport`, `meridianTransport_one`, `faceCircle`, `faceCircle_one`, `transportBase`,
    `sheetBase`.
- **Through the supplied range-controlled leaves only**, the closure does contain:
  - `depthTwoContractionInSeam_holds`, via `interiorChildLineNullity_holds`;
  - `longitudeAt_mem`, a membership lemma, via C4.
- **Direct consumption.** 34 pairs are checked, including generated auxiliary proofs. They include
  `pushOffInterior_holds`, `pushOff_eq_sheet`, `torAt_one`, `original_longitude_nullity_in_ie`, `transport_good`,
  `longitude_block`, `footprint_sub`, `markingTwist_normal`, `zLoop_null_of_line` and `native_cut_of_marked_cut`.
- **Raw consumers.**
  - `exact_raw_marked_cut`: the loop `z ↦ innerTorPoint T v j (z, β)`, lifted pointwise into `ieSet T v`, is
    `Nullhomotopic`. Its values are stated with literal `Subtype.val`.
  - `exact_raw_native_cut`: the literal native `cutLoop` statement on `ieFamily` / `ieMarkedChart`.

## Not claimed; what remains

This scope does not claim any of the following:
- old-`saSet` nullity of the marked cut;
- simple connectivity;
- Casson-standardness, DET, or 4D topological Poincaré.

`explicitIncomingFootprint ⊆ ieSet` is used only as a proved inclusion.

**Still open.** The next real obligations are the consumers of `actualIncomingNativeCutNullityTarget`: the native
immersed-cap / Casson-tower stages, then the DET and final topological assembly. These are owned by later tasks.
The ORIGINAL final 4D topological Poincaré theorem remains INCOMPLETE.
