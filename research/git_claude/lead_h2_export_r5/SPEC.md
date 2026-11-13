# SPEC — §10 H2: the blueprint export on triad contract R5.1

LEAD-CL-H2-EXPORT-R5, author Claude (Fable 5.2), 2026-11-13. **The original theorem is INCOMPLETE.** This is a design: definitions and
frozen statements. Nothing here constructs a chunk, a blueprint or an export of Freedman's proof.

**Revision 2.1 (2026-11-13).** The frozen file of revision 1, `source/H2R5Target.lean`, is unchanged. `source/H2R5TargetR21.lean`
supersedes its export, blueprint and targets. The changes are marked "R2.1" below and collected in §6.

Notation. `F:n` is line n of `research/sources/freedman1982.txt` (OCR). `T` is `source/H2R5Target.lean`. `W U` is the capped cylinder
`P × [0,1) ∪ U × {1}`. Freedman's `V`, `V'` are the two physical ends (bottom `P × {0}` and top `U × {1}`). Diagrams 10.4–10.8 are absent
from the OCR, so every statement about them is ARGUED from the surrounding text.

Evidence labels: **COMPILED** means an official receipt in `build/`; **ARGUED** means a mathematical argument with no Lean proof.

## 1. The blueprint in Freedman

| Item | Text | Source |
|---|---|---|
| Starting point | The five improvements of the tails `W_n`; the sixth is not done. Whitney moves are deferred "to stay in the smooth category". | p.442–443, F:3543–3558 |
| `∂⁻` of a tail | `∂⁻W_n = Fr(W_n) ∪ V'_n`, `∂⁺W_n = V_n` for n odd; `V`, `V'` exchanged for n even. | p.441, F:3510–3512 |
| Chunks | `z_n = W_n \ W_{n+1}`. For one parity `∂⁺z_n = z_n ∩ V` and `∂⁻z_n = ∂z_n \ ∂⁺z_n`; exchanged for the other parity. | p.443, F:3568–3570 |
| One level | `W` is redrawn so that `∂⁻z_odd` and `∂⁺z_even` form a single "level" "of some handle structure soon to be determined". The vertical boundary is (3-manifold) × interval. | F:3577–3584 |
| Slabs | A slab is `M⁴ × [0,1]` (or `[0,2]`), `M` compact in `∂W`. Slabs are relative collars; they do not change `W`. | F:3586–3592 |
| Blocks | Compact `B_i ⊂ z_i` carry the relative homology to be removed. Slabs and blocks "use up many neighborhoods of infinity", so the indexing is a reparametrization (selected tails). | p.443–444, F:3593–3599 |
| Spec 0–2 | Diagram 10.6 gives incidence; slab shadings are product lines; regions with vertical sides have a product structure there and "a naturally defined upper and lower portion of boundary `∂⁺` and `∂⁻`". | p.444, F:3608–3613 |
| Spec 3 (B) | π₁ of both faces of `B_i` is that of `B_i`. `(B_i, ∂⁻B_i)` has a 2- and 3-handle structure with zero integral boundary map. The handle basis of `C₃` "is required to represent a basis for `H₃(W_i, ∂⁻W_i; Z)`". | F:3614–3621 |
| Spec 4 (X) | `X_i = z_i − B_i`; π₁ of both faces of `X_i` is that of `X_i`. | F:3622 |
| Spec 5 | Seven-fold π₁-death inclusions; slabs inherit them. | p.444–445, F:3623–3632 |
| Construction of B | `Y = W_n \ W_{n+k}` carries a basis. `∂⁻Y = V'_n \ V'_{n+k} ∪ Fr W_n`, `∂⁺Y = V_n \ V_{n+k} ∪ Fr W_{n+k}`. Two slabs are glued "toward and away from ∞" to get `Y⁺`. `(Y⁺, ∂⁻Y⁺)` is given a 2- and 3-handle structure. `B` is all the 2-handles and the 3-handles `{x}` generating the kernel. `∂⁻B = ∂⁻Y⁺`. | p.445–446, F:3633–3679 |
| Incidence | The boundary map is intersection number with the ascending 2-spheres. | F:3680–3682 |
| Construction of X | `Q⁺ = W_{n+k} \ W_{n+k+l} ∪ slabs`; `(Q⁺, ∂⁻Q⁺)` is given a 2- and 3-handle structure. The 3-handles of `Y⁺ \ B` are slid underneath. `X = Z \ B`, `Z = W_n \ W_{n+k+l} ∪ (slabs so far constructed)`. | p.446, F:3683–3718 |
| Remaining slabs | `S³_i = (∂⁻B_i \ ∂⁺Z_{i−1}) × [0,1]`; slabs away from infinity are products over differences of improved neighbourhoods. | p.447, F:3727–3731 |

Three facts decide the design.

1. **Sides.** `∂⁻` and `∂⁺` of a chunk are complementary parts of one boundary, so they meet along 3-manifolds (F:3568–3570, F:3637–3639).
   In this `W U` every chunk frontier meets the cap (review of the R4 export, F3, COMPILED there). A chunk is a sided triad.
2. **Ridges.** `∂⁻Y` is `V'`-part ∪ `Fr W_n`: a 4-manifold with a ridge along `Fr W_n ∩ V'`. An R5.1 triad has smooth, disjoint faces
   separated by a product side. It can only be the chunk with the face junction opened into a thin side and the ridges rounded (review of
   triad R5, S1).
3. **A fresh handle structure.** The handles of `B` and `X` come from a handle structure that Freedman chooses on `(Y⁺, ∂⁻Y⁺)` and
   `(Q⁺, ∂⁻Q⁺)` (F:3663, F:3712). They are not the critical points of the original Morse function. The relative height of a chunk runs from
   `V'` to `V`, across the direction of the original exhaustion (review of H1, finding Q3-a).

## 2. Design decisions

**D1. Core plus collar.** The canonical presentation is a *core* of the chunk: an R5.1 triad `X` with a smooth closed embedding
`final : X → W U` whose image is the chunk with its junctions chamfered and its ridges rounded. A core is a smooth manifold with corners
inside `W U`, so `final` can be a smooth immersion at every point (ARGUED). The legacy chunk `Z : RelTriad U` is the core plus the thin
material removed by the chamfer. `CollarSlabEquivalence` (T) states this explicitly: an isotopy `push` of closed embeddings inside
`Z.carrier`, from `final` to a homeomorphism of triads onto `Z`, which never moves a handle cell.

**What the equivalence does not say (review R3).** `CollarSlabEquivalence` alone does not tie the core to Freedman's chunk. Every core is
equivalent to the triad it carries, by the stationary isotopy (COMPILED `trivialEquivalence`; reviewer's `equivalence_always`). The legacy
`Blueprint` leaves `z i`, `B i`, `X i` free apart from `B_in` and `X_closed_carving`. So "chunk identity up to collar/slab" means: the
legacy chunk is whatever the producer chose, up to a collar. It is not the statement that the chunk is `W_n \ W_{n+k} ∪ slabs`. The only
ties to Freedman's chunks are the class-to-tail comparison (`classToTailTargetR21`) and the provenance target
(`chunkMorseProvenanceTargetR21`, through `ChunkTailProvenanceR21`). `inTailTarget5R21` adds the index link when it is assumed.

**D2. The legacy triad is the opened chunk.** At time one, `push` is injective, so `Z.lower` and `Z.upper` are disjoint and `Z.side` is the
image of the triad's side (COMPILED `CollarSlabEquivalence.faces_disjoint`). This is the "nonempty side" convention of the legacy
`RelTriad` (`boundary = lower ∪ side ∪ upper`, `side ≃ edge × [0,1]`). The legacy `raw : Blueprint` is chosen by the H2 producer, so the
producer chooses the opened triads. Freedman's literal `∂^±`, which meet, are not a legal `Z` for this export; this is recorded, not hidden.

**D3. Handles, marks and incidence are literal.** The middle level, the sphere and tube maps and the incidence are equalities with the
canonical realization, as in R3 and R4. The equivalence is stationary on `handleSupport`, which contains every marked tube
(COMPILED `ascendingTube_mem`, `descendingTube_mem`), so no consumer of H3–H6 sees the collar.

**D4. Smoothness is stated.** `SmoothRealizationR5` is a field of `PresentationExportR5`, so it is part of `H2TargetR5`. It concerns
`final` only. It says nothing about the characteristic cells at handle corners, which is where the old export failed.

**D5. Class-to-tail is a homology comparison.** `classToTailTarget5` maps `(X, lower)` by the realization into an enlarged pair
`(T, D) ⊇ (tail, ∂⁻tail)` whose inclusion is bijective on `H₃`, and equates the two images. The pair is relative to the lower face only
(review of triad R5, F3). The R4 statement is the special case `T = tail`, `D = ∂⁻tail` (COMPILED `classToTailTarget5_of_literal`).

**D6. Provenance.** The vacuous `in_stage` is gone. `chunkMorseProvenanceTarget` has two parts.
- (a) `ChunkMorse`: the triad's own `regular.height` is a relative Morse function whose critical points are exactly the centres of the
  characteristic cells, with indices 2 and 3 and the right levels. R5.1's `Regular` only makes the two cuts regular.
- (b) `ChunkTailProvenance`: the B and X cores lie between improved frontiers whose indices go to infinity. Through `H1Output.provenance`
  this is a sandwich between two levels of the same `R.function` (COMPILED `ChunkTailProvenance.level_sandwich`).

  H1 supplies no more than this level sandwich (review of H1, R4), and Freedman's handles are not the original critical points (fact 3). So
  (b) is the whole tie to the original realization. I did not state that the chunk handles are handles of `R`; that would be false.

**D7. `in_tail` and `slab_faces` are separate.** `inTailTarget5` and `slabFacesTarget5` are open Props outside `H2TargetR5`. Both are at risk
(§4).

**D8. H2 over the H1 output.** `BlueprintR5` is indexed by `O : H1Output R`. `H2TargetR5 R` is `∀ O, ∃ B, …`.

**D9. Consumer interface.** `BlueprintCore E` holds the four things H3–H6 read: `raw`, `BhandleTrace`, `selectedIndex` (with
`selected_strict`), `index_eq`. `BlueprintR5.core` fills `BhandleTrace` with the derived `BhandleTrace5`. See REINDEX.md.

## 3. Field by field on R5.1

| Freedman | Lean (T) | R5.1 fields read | Status |
|---|---|---|---|
| Chunk `B_i` or `X_i` as a compact piece of `W` | `CanonicalPresentationR5.final`, `final_embedding`; `carrier = range final` | `compact` | core only (D1) |
| Chunk identity | `CollarSlabEquivalence.carrier_eq`, `push_in`, `push_zero`, `push_embedding` | — | up to collar/slab; always inhabitable at `C.imageTriad`, so by itself no tie to Freedman's chunk (see D1) |
| `∂⁻`, `∂⁺` (Spec 2) | `lower_eq`, `upper_eq` at time one of `push` | `faces.lower`, `faces.upper`, `lowerCollar`, `upperCollar` | up to collar/slab |
| Vertical side, product with `I` (Spec 2, F:3584) | `side_eq`, `side_chart_eq` | `sides.side`, `sides.product`, `product_bottom` | up to collar/slab; coordinates literal at time one |
| 2- and 3-handles (Spec 3, 4) | `twoTrace`, `threeTrace` (definitions) | `filtration.twoLayer.cells`, `threeLayer.cells`, `threeLayer.inclusion` | literal |
| Handles stay put under the collar | `push_fixed` on `handleSupport` | `OneTriad51.twoTrace`, `threeTrace` | literal |
| Middle level | R2.1: `PresentationExportR21.middle_eq` to `equivalence.middleLevel` (time-one image of the characteristic middle face). Revision 1 used `middleUpper` (the core's level). | `filtration.middleFaces.upper`, `threeLayer.inclusion` | at time one; literal on the handle cells and marks |
| Ascending and descending spheres, tubes | `ascending_eq`, `descending_eq`, `ascending_tube_eq`, `descending_tube_eq` | `marks.ascending`, `marks.descending` | literal |
| Boundary map = intersection with ascending spheres (F:3680) | `incidence_eq`, `reindexedIncidenceR5`, `PresentationExportR5.boundary` | `OneTriad51.boundary` (= `incidence homology`) | literal |
| Zero boundary map on B (Spec 3) | legacy `Blueprint.B_boundary_zero` with `incidence_eq` | `homology` | literal |
| "Represent a basis for `H₃(W_i, ∂⁻W_i)`" (F:3620) | `classToTailTarget5` | `classes.map`, `faces.lower`, `homology` | OPEN, load-bearing |
| "Handle structure soon to be determined" (F:3577, 3663, 3712) | `ChunkMorse` | `regular.height`, `regular.cuts` | OPEN, load-bearing |
| Selected tails, reparametrization (F:3597) | `BlueprintR5.selectedIndex`, `selected_strict`, `index_eq`; `ChunkTailProvenance` | — | fields; provenance OPEN |
| Smooth category (F:3557) | `SmoothRealizationR5` | `manifold`, charts of `X` | stated, part of the export |
| π₁ conditions (Spec 3, 4), Spec 5 | legacy `Blueprint` fields, unchanged | — | legacy |
| Slabs (Spec 1, F:3727–3731) | legacy `Blueprint.slabs`; `slabFacesTarget5` | — | OPEN, separate, at risk |
| Chunk in its own tail | `inTailTarget5` | — | OPEN, separate, at risk |
| Spec 0 (incidence of Diagram 10.6) | not stated | — | missing diagram |

R5.1 fields that the export does not read: `sideCollar`, `sideCollars`, `horizontal`, `lower_edge`, `upper_edge`, `face_normal_form`,
`boundary_eq`, the off-corner smoothness of cells and attaching maps. They constrain the triad; no ambient statement uses them yet.

## 4. Open Props and their risk

(Revision 1 table. After the slab decision the two "at risk" rows are superseded: see the table at the end of §6.)

| Prop | In `H2TargetR5` | Risk | Reason |
|---|---|---|---|
| `chunkExportTarget5` (through `BlueprintR5`) | yes | medium | Needs the chamfered core, the isotopy and the smooth realization. ARGUED only. |
| `classToTailTarget5` | yes | low–medium | Weak form. Needs an enlarged pair with an `H₃`-bijective inclusion; the slabs away from infinity are collars (ARGUED). |
| `chunkMorseProvenanceTarget` (a) | yes | low | A handle decomposition comes from a Morse function. Needs the R5.1 producer to use that function as `regular.height`. |
| `chunkMorseProvenanceTarget` (b) | yes | low | True if the cores are locally finite at infinity. The upper bound alone is automatic by compactness; `low_unbounded` is the content. |
| `inTailTarget5` | no | high | Slab material can leave `W_n` (F:3652–3653, F:3711–3712). |
| `slabFacesTarget5` | no | high | The slabs of Diagram 10.7 are absorbed into `Y⁺ ⊇ B` (F:3652–3672). |
| `ExchangedBoundaryIdentificationTargetR5` | no (H3–H5) | unchanged | The R3 statement moved to the new export type. |

## 5. What is not claimed

- No Freedman chunk is built. The only inhabitants are the no-handle product triad and its middle-half core (`H2R5Sanity`).
- `SmoothRealizationR5` has no instance. The sanity base `[0,1] × S³` has a boundary, so its `W ⊤` carries no capped smooth structure.
- `PresentationExportR5` and `BlueprintR5` have no instance. They need a legacy `Relative23` and an `OriginalRealization`.
- The legacy `Relative23.smooth` structure on the middle level is still unrelated to the triad (review of the R4 export, F1). The
  characteristic middle face has a crease along the feet of the three-handles; the smooth model is the regular level `{height = cuts 1}`.
  No statement here relates the two.
- `H2TargetR5` is necessary only. Spec 0, 1, 5 and the slab identities are not stated.

## 6. Revision 2.1

**R2. Middle level at time one.** In revision 1 the legacy middle level was the core's (`middleUpper`), so it stopped at collar distance
from the side of the chunk (reviewer's `middle_in_core`). Now `Q.middle = equivalence.middleLevel`, the image of the characteristic middle
face under the time-one map. It lies in the chunk (`middleLevel_subset`), meets the side of the chunk wherever the middle face meets the
middle side (`middleLevel_side`), and still contains every marked tube at its literal position, because `push_fixed` covers the handle
cells (`ascendingTube_mem_middleLevel`, `descendingTube_mem_middleLevel`). All COMPILED. Marks and incidence equations are unchanged.
New small risk: the legacy `Relative23.smooth` now asks for smooth charts on a set that is the image of a topological map near the side.
The producer chooses `push`, so this is believed harmless (ARGUED).

**R4. Slab convention (lead decision, ADOPTED).** Freedman: slabs are relative collars along the boundary, "whether stuck on or carved
out" (F:3589).
- One collar of `∂W` of width two is fixed for the blueprint: `BoundaryCollar U`, an embedding of `(P ⊕ U) × [0,2]` into `W U` that is
  `bottom` and `top` at height zero.
- Every legacy slab is carved from it: `CarvedSlab K Z` says `Z.carrier = K.map (base × [lo,hi])` with `base` compact, the two faces at
  the collar heights `lo` and `hi` (either order), and the side a union of collar lines (Spec 1). `slabConventionR21 B` asks this for
  every `raw.slabs i s` with one common collar.
- The H1 tails are not moved; `W U` is not reparametrized. A piece adjacent to a slab is pushed off along the collar coordinate.
- Only the slabs of Diagram 10.6 are legacy slabs. The slabs of Diagrams 10.7 and 10.8 (inside `Y⁺` and `Q⁺`) are part of the B and X
  cores and are not listed in `raw.slabs`. This sentence is a convention about what the producer puts in `raw.slabs`; no Lean field can
  check it.
- Consequences: `slabFacesTargetR21` stays (a pushed-off neighbour meets a slab only in a face or side). The literal `inTailTarget5` is
  false: the away-from-infinity slab of `Y⁺` lies outside `W_n`. It is restated as `inTailTarget5R21`: some tail provenance has
  `low i ≤ tailIndex i ≤ high i`.
- Sanity (COMPILED, `H2R5SanityR21`): a collar of the product `W ⊤`; the slab `P × [0,1/4]` is a `CarvedSlab`; the core pushed off to
  `P × [1/4,1/2]` meets it only in `slab.upper ∩ core.lower`.

**R5. Middle level versus regular level (for H3).** `middleLevelRegularTarget B` is an open Prop outside `H2TargetR21`. For every B and X
triad it asks: the regular level `final '' {height = cuts 1}` is a smooth four-piece of `W U`; the triad's own `middle_transport` is an
isotopy of closed embeddings of the characteristic middle face, from the regular level to the characteristic level; in the regular level
the transported attaching sphere `k` and belt sphere `j` meet in finitely many standard transverse points; and the canonical incidence
coefficient is the signed count (F:3680–3682). Caveats: the signs are labels, as in the existing `SignedIntersectionsR2`; their agreement
with orientations is not stated. The smooth four-piece and the transverse charts are not linked to each other. Sanity: the product chunk
satisfies the topological part (`productChunk_middleLevelRegular`, COMPILED; it has no handles, so no intersection point).

**Open Props, revision 2.1.**

| Prop | In `H2TargetR21` | Risk |
|---|---|---|
| `chunkExportTargetR21` (through `BlueprintR21`) | yes | medium, as before |
| `classToTailTargetR21` | yes | low–medium, as before |
| `chunkMorseProvenanceTargetR21` | yes | low, as before |
| `slabConventionR21` | no | low once leaf A2 is done this way; it is a convention |
| `slabFacesTargetR21` | no | medium; depends on Spec 0 (Diagram 10.6 missing) |
| `inTailTarget5R21` | no | low under the carved convention (ARGUED) |
| `middleLevelRegularTarget` | no | medium; an R5.1 supplier fact that nobody has proved, needed by H3 |
