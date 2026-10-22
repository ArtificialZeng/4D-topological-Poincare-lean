# CL-ACTUAL-DISTINGUISHED-TORUS-PI1: the actual child torus has zero induced π₁ map (author report)

Author: Claude proof engineer (LEAD-011 Casson lane), on branch `agent/claude`, in the exclusive scope
`research/git_claude/actual_distinguished_torus_pi1/`. Contract: integration `8527d2517`
(`coord/lead/tasks/CL-ACTUAL-DISTINGUISHED-TORUS-PI1/TASK.md`).

## Status

- **Main target `torusPi1ZeroTarget`: proved (Final), `torusPi1Zero_holds`.** For every actual
  `LevelTree T` with `NoTerminalVertices T`, every `v : Vertex T 1`, every kink `j` and every
  `γ : C(loopCircle, Circle × Circle)`, the loop `childTor T v j ∘ γ` is null in
  `ThreeStageLowSpineComplement T`.
- **CP1 `coordinateLoopsTarget`: proved (Final), `coordinateLoops_holds`.**
- **Based form `basedPi1ZeroTarget`: proved (Final).** Its equivalence with the free all-loops form is
  proved, not assumed: `torusPi1Zero_iff_based`, from the generic `free_iff_based`.
- **CP3 `childTorEmbeddingTarget`: proved (Final), `childTorEmbedding_holds`.** `childTor` is a
  topological embedding.
- The gate `AuditTorusLoops-001` passes:
  - 76 owned declarations over 5 modules, all std3, none unsafe, partial or implementedBy;
  - all four proofs have exactly their frozen target types;
  - three exact raw consumers pass.
- Both freeze files verify (`TARGET_FREEZE.sha256` here, and the eight frozen target files of
  `actual_three_stage_meridian`).
- Nothing has been independently reviewed. Nothing was pushed.

**What is NOT claimed.**
- The nullity of the torus map `childTor` itself. It would erase `π₂` information and is not implied.
- The Lemma 4.1 free-group isomorphism.
- The raw/corrected Kirby marking comparison.
- A smooth atlas.
- Torus surgery and algebraic duals (Lemma 4.2 proper), weak Lemma 3.1, Casson reembedding, CH, DET,
  Poincaré.

## Commits

| Commit | Content |
|---|---|
| `34a6d68d7` | New scope; the four targets frozen (`DistinguishedTorusTarget`, sha256 in `TARGET_FREEZE.sha256`) |
| `cfc2079a1` | Generic torus algebra and classification (`TorusAlgebraSplit`); CP1 proved (`CoordinateLoops`); gate over 69 declarations |
| `443f6f2ca` | Main and based targets (`TorusLoops`), CP3 (`TorusEmbedding`); combined gate over 76 declarations. Its message says "all 12 frozen targets sha256 OK"; the accurate statement is that both freeze files verify (9 files) |
| this commit | This report |

## The torus is the existing actual one

`ThreeStageMeridian.childTor T v j` is taken verbatim from
`actual_three_stage_meridian/source/ChildTorus.lean`.
- It sends `(u₁, u₂)` to the local patch point with realization `(normalRadius•u₁, faceRadius•u₂)`.
- The point lies at kink `j` of the depth-1 block `v`, in the actual corrected quotient.
- Its membership in `T₃ − C₁₋₂` was already proved there.
- No quotient is declared to be the torus, and no nullity, torus or simple-connectivity premise is
  added.
- The origin of every consumed declaration is checked by the gate (`childTor`, `lineLoop`,
  `child_lineLoop_null'`, `lemma41_meridian_filling`, `pushOff_eq_core_iff`,
  `AddCircle.isCoveringMap_coe`, `IsCoveringMap.liftPath`, …).

## CP1: both coordinate loops are null (`CoordinateLoops.lean`)

**The w-generator (`wLoop_null_base`): the CP2 meridian, transported.**
1. CP2 (`lemma41_meridian_filling`, `160623043`) bounds the second-core meridian, so it is null
   (`nullhomotopic_of_exists_continuous_closedBall`).
2. That meridian is the child's actual joint pushoff `pushOff (meridianRadius•z)` over the base `2i`
   (`meridianTransport_zero`).
3. Move the base along the straight path from `2i` to `c + normalRadius·i` (`transportBase`), where `c`
   is the real centre of the hole `(j, false)`.
   - The imaginary part is `(1−τ)·2 + τ·normalRadius > 0`.
   - So the path misses every hole centre, all of which are real (`transportBase_ne_center`).
   - So every normal circle on the way is off the child core (`pushOff_mem`, from the existing
     `pushOff_eq_core_iff`).
4. At the end, the pushoff is the local sheet point `(normalRadius·i, meridianRadius·z)` of sheet
   `false` (`pushOff_eq_sheet`, `meridianTransport_one`).
5. Its second radius moves through positive values, from `meridianRadius` to `faceRadius`
   (`faceCircle`), staying in the cross.
6. The end circle is literally `u ↦ childTor (i, u)` (`faceCircle_one`). That is the `(0, 1)` line at
   base `(i, 1)`.
7. Translation of the base (`lineLoop_homotopic`) gives every base.

The contract's suggested route (base path to `centre + normalRadius·i` on the false sheet) is correct as
stated and is the route used. No proposed identity needed refuting.

**The z-generator.**
- The proved local nullity `child_lineLoop_null'` makes the `(−ε, 1)` line null.
- Line splitting (`linePath_split`) gives `(−ε, 1) ≃ (−ε, 0)·(0, 1)` based.
- So the `(−ε, 0)` line is null. Winding scaling by `−ε`, using `ε² = 1`, gives the z-generator
  (`zLoop_null_of_line`).

## From the coordinate loops to all loops (`TorusAlgebraSplit.lean`, `TorusLoops.lean`)

These lemmas are generic in `tor : C(Circle × Circle, X)`.
- **`lineLoop_zsmul`.** Precomposing with `θ ↦ n•θ` multiplies both slopes by `n`.
- **`lineLoop_null_of_coords`.** With both coordinate loops null at every base, the line loop of every
  integer slope `(p, q)` is null. The proof: `(p, 0)` and `(0, q)` are null by `lineLoop_zsmul`, and
  `linePath_split` combines them. Arbitrary windings in both factors are covered, not only `±1`.
- **`exists_circle_lift`.** Each coordinate of a torus loop, read through `phaseCoordinate`, lifts to
  `ℝ`. The lift uses Mathlib's covering map `AddCircle.isCoveringMap_coe` and
  `IsCoveringMap.liftPath`, and its endpoint difference is an integer. No generic classification was
  duplicated; Mathlib's lifting is used directly.
- **`loopPath_homotopic_line`.** Every torus loop is path-homotopic at its own base, after `tor`, to the
  line loop with the lifted windings. The proof is a straight-line homotopy of the lifts, relative to
  the endpoints.
- **`torus_loops_null`.** All line loops null implies all free loops null.
- **`free_iff_based`.** The free and based forms are equivalent. Based and free loops are kept distinct
  throughout.

`torusPi1Zero_holds` combines these with CP1.

## CP3: `childTor` is a topological embedding (`TorusEmbedding.lean`)

`childTor` is the composite of four maps, each an embedding:
- the face-B product torus;
- the existing `closedPlumbingHomeomorph`;
- the existing closed embedding `localInclusion`;
- `blockIn`, an embedding because `InfiniteCorrected.homeomorph` carries it to the closed embedding
  `nodeBlock` (`homeomorph_block`).

No T2, embedding or normal-framing premise is assumed.

This qualifies the LOCAL Hopf torus: the product of the two normal circles at the double point of kink
`j`, which is Freedman's §2 local model. Its correspondence with a global oriented smooth distinguished
torus, and any framing of it, is not claimed.

## Receipts

All builds used official Lean 4.35.0 via `environment/build.py`, under the self-watchdog. Every attempt
in this scope exited 0.

| Receipt | Exit | Notes |
|---|---|---|
| `DistinguishedTorusTarget-001` | 0 | Targets frozen. |
| `TorusAlgebraSplit-001` | 0 | |
| `CoordinateLoops-001` | 0 | |
| `AuditCoordinateLoops-001` | 0 | 69 declarations; prints `CP1_COORDINATE_LOOPS_PROVED_EXACT_FROZEN_TYPE` and `COORDINATE_LOOPS_EXACT_RAW_CONSUMER_PASS`. |
| `TorusLoops-001`, `TorusEmbedding-001` | 0 | |
| `AuditTorusLoops-001` | 0 | 76 declarations over 5 modules, std3. Prints `TORUS_PI1_ZERO_ALL_LOOPS_PROVED_EXACT_FROZEN_TYPE`, `BASED_PI1_ZERO_PROVED_EXACT_FROZEN_TYPE`, `CP3_CHILD_TORUS_EMBEDDING_PROVED_EXACT_FROZEN_TYPE` and `COORDINATE_LOOPS_TORUS_LOOPS_EMBEDDING_EXACT_RAW_CONSUMERS_PASS`. |

All development used a scratch probe with the same Lean binary and `LEAN_PATH`, which produced no
receipts. No probe with holes is offered as evidence.

## What remains

The actual consumer is Freedman Lemma 4.2 (p. 388): torus surgery producing an algebraic dual. Its
premise, `π₁(τ) → π₁` zero, is now supplied for the actual local torus in the actual `T₃ − C₁₋₂`. The
following are not implemented here:
- the surgery itself;
- the smooth or oriented global identification of the distinguished torus;
- weak Lemma 3.1 and the Casson reembedding;
- the CH/DET/Poincaré chain.
