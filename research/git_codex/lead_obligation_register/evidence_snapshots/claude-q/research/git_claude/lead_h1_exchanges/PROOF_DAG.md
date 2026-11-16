# PROOF DAG — H1 (five improved-end invariants, protected exchanges)

LEAD-CL-H1-DESIGN, 2026-11-13. Status words: PROVED (official build here), OPEN (frozen statement, no proof),
DESIGN-OPEN (the statement of the sub-leaf is not yet fixed). Sizes: S < 100 lines, M 100–400, L 400–1500,
XL more. "Weaker prover" means: can be given as a self-contained statement with no knowledge of Freedman.

```
H1Target R                                              OPEN (frozen, H1Target)
 └─ h1Target_of_leaves                                  PROVED (H1NeatPiece)
     ├─ stage0 R, stage0_cumulative                     PROVED (H1Stage0)
     ├─ improve_step = improveTarget R k + thin         PROVED reduction (H1Assembly, H1Thinning)
     │    ├─ I1 improveTarget R 0  compact components   OPEN
     │    ├─ I2 improveTarget R 1  π0 of both ends      OPEN
     │    ├─ I3 improveTarget R 2  relative π1          OPEN
     │    ├─ I4 improveTarget R 3  alternating H2       OPEN
     │    └─ I5 improveTarget R 4  π1 of the frontier   OPEN
     ├─ toImprovedEnds (six point-set fields)           PROVED (H1Band, H1Assembly)
     ├─ bufferedControlsR2 (selection, parity)          PROVED earlier (Section10SkeletonR2)
     └─ neatPieceTarget U                               PROVED reduction (H1NeatPiece)
          ├─ exists_actual_full_level_smooth_structure  PROVED earlier (ActualRegularMiddleLevelSmooth)
          └─ N  neatLevelTarget U  frontier = level     OPEN
H1TargetR3 R D  ⇐  H1Target R + (protectedExchanges ⇒ D.protected_exchanges)   PROVED (h1TargetR3_of_h1Target)
```

## Proved here

| Node | Declaration | Lines | Uses |
|---|---|---|---|
| Levels strictly increase | `level_strictMono` | 2 | `MorseInputs.lower`, `upper` |
| y1–y4 are monotone in the two compact sets | `stepControl_mono` | 20 | — |
| Tail above its band floor / contains everything above its band ceiling | `BandProvenance.above`, `deep` | 15 | `outside` |
| `nested`, `compact_complement`, `cofinal`, `original_comparison`, `frontier_compact` | `BandProvenance.*` | 45 | `R.exhaustion_eq`, `CompactExhaustion` |
| `control` for consecutive protected tails | `BandProvenance.control` | 10 | `R.control`, `stepControl_mono` |
| Reindexing ("indexing the indexes") | `LocalImprovement.thin`, `thin_cumulative`, `idx_parity` | 90 | explicit `idx (n+1) = idx n + 1 + 2·bound` |
| Stage 0 | `originalNeat`, `stage0`, `stage0_cumulative` | 60 | `MorseInputs.regular`, `bottom_regular`, `top_regular`, `R.bottom_baseline`, `R.top_baseline` |
| Assembly | `toImprovedEnds`, `toOutput`, `exists_stage_of_improve`, `h1Target_of_subtargets`, `h1Target_iff` | 90 | `bufferedControlsR2` |
| Consumers | `H1Output.cofinal` (H6 T2), `H1Output.chunk_between` (H2), `h1TargetR3_of_h1Target` | 30 | — |
| Frontier ⊆ level; neat piece from the frontier identity | `NeatFrontier.frontier_subset`, `neatPieceTarget_of_level` | 30 | `exists_actual_full_level_smooth_structure` |

## Open leaves

Every `improveTarget R k` has the same shape: given a stage `T` with the first k invariants, produce
`LocalImprovement T` (new closed neat tails, equal to `T.tail (sel n)` outside a band, band floors unbounded)
with the first k+1 invariants. The reindexing, the six point-set fields and y1–y4 are NOT part of these leaves.

| Leaf | Statement | Sub-leaves | Existing material (checked to exist; fit NOT checked unless said) | Size | Weaker prover |
|---|---|---|---|---|---|
| N | `neatLevelTarget U`: for a `NeatFrontier`, `{ρ = c} ⊆ frontier {c ≤ ρ}` (the other inclusion is proved) | N1 at an interior point a non-critical point is not a local minimum; N2 at a bottom/top point use the regular restriction to the boundary stratum | `exists_actual_full_level_smooth_chart` gives a chart of the level at each point; Mathlib `mfderiv`, `IsLocalMin.fderiv_eq_zero` | M | YES. Self-contained differential topology. |
| I1 | `improveTarget R 0` | I1a the compact components of a tail are finitely many and each is clopen in the tail (compact frontier, local connectedness); I1b their union C is compact, `tail \ C` closed; I1c a defining function for `tail \ C`: `ρ − M·χ`, χ a smooth cut-off equal to 1 near C and 0 near `tail \ C`; I1d `Inv1` for `tail \ C` | `ActualClosedCompactComponentDeletion.original_closed_compact_component_deletion`, `retained_component_noncompact` (original tails only, `retainedSet`); `ActualClosedTailComponentBridge.*`; Mathlib `exists_contMDiff_zero_one_of_isClosed` | M–L | YES for I1b–I1d from precise statements; I1a needs local connectedness of a neat tail (M). |
| I2 | `improveTarget R 1` | I2a surjectivity on π0 from the end isomorphisms of V, V' into W; I2b finitely many pairs of components to join (compact frontier); I2c thickening of an arc in the end, with a new defining function (1-handle pair in (W,V)); I2d the arc lies in the previous tail (y1) so the band floor is `lo (sel n − 1)`; I2e `Inv1` is kept | `ActualCofinalFiniteAugmentation.exists_cofinal_family`, `bottom_one_step_kernel`, `top_one_step_kernel`, `exists_original_nested_cofinal_kernel_control` (the earlier π0-only construction; its tails are finite augmentations of `retainedSet`, with no `NeatFrontier` certificate that I found) | L | I2a, I2b, I2e: yes from precise statements. I2c: NO (smooth handle shape). |
| I3 | `improveTarget R 2` | I3a the homotopy Δ from `R.bottom_deformation` / `top_deformation`; I3b general position: Δ embedded and transverse to the frontier (dimension 5); I3c 2-handle exchanges along the sub-disks; I3d finiteness from `frontier_compact`; I3e `Inv1`, `Inv2` kept | `BandProvenance.control` (this packet); no transversality or handle-exchange supplier found | XL, DESIGN-OPEN below I3b | NO |
| I4 | `improveTarget R 3` | I4a `H2(tail, ∂⁻)` finitely generated (compact commensurability with (W,V), Freedman's diagram p. 442); I4b generators represented by embedded 2-handles (needs `Inv3`, Hurewicz); I4c subtraction, new defining function; I4d `Inv1–3` kept; the parity of `sel` is used here | `integralRelativeHomology` (definition and maps); no excision or long-exact-sequence supplier for it found | XL, DESIGN-OPEN below I4a | NO |
| I5 | `improveTarget R 4` | I5a π1 of the compact frontier finitely generated; I5b each generator bounds an embedded disk on one side (y3, `R.simply_connected_at_infinity`); I5c back-and-forth 2-handle trade inside int W; I5d `Inv1–4` kept (F:3532, asserted without proof) | none found | XL, DESIGN-OPEN below I5b | NO |

Common DESIGN-OPEN sub-leaf of I2c, I3c, I4c, I5c: "adding or removing one embedded handle to a set with a
`NeatFrontier` gives a set with a `NeatFrontier`, equal to the old one outside a compact neighbourhood of the
handle". This is the handle-exchange step proper. It is not frozen here (SPEC §5): the incidence of a handle with
V and V' is not settled. It should be designed once, with H2, before any of I2–I5 is assigned.

## Order of work

1. N and I1 can be assigned now; they are independent of each other and of everything else.
2. The common handle sub-leaf must be designed next. I2 is its first and simplest user.
3. I3, I4, I5 in Freedman's order; each consumes the stage produced by the previous one through `improve_step`.

## What H2 and H6 get

- H6 T2: `H1Output.cofinal`.
- H2: `H1Output.ends` unchanged for `BlueprintR4` and `ChunkProvenanceR4`; `H1Output.chunk_between` places the
  closed difference of two improved tails between `level (lo m)` and `level (hi n)`, so
  `ChunkProvenanceR4.in_stage` holds with `stage := hi n`; `H1Output.neat` gives the regular defining functions
  of both ends of a chunk.
