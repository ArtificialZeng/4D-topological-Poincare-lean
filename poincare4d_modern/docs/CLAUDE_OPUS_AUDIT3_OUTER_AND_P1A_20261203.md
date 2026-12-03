# Claude Opus 5.5 — adversarial audit #3: Outer Steps 1B / 2 / 3 and Pillar 1A, 2026-12-03

Scope: the five seams named in the request — Step 1B + O1 bounded spread, Step 2 wiring, Step 3 pipeline,
Pillar 1A Stage 3/4 (incl. the meridian closure), and B4 + progress.

Method and limits — read first:
- Read-only. No `lake build`, no `lean`, no file other than this one written. Build status below is read from
  `.lake/build` timestamps only (an `.olean` newer than its source means that version compiled once).
- Four helper agents swept Step 1B, Step 2, Step 3 and Pillar 1A (≈ 3 MB of Lean). Every finding in the verdict
  table was re-checked by me in the source (marked VERIFIED) or is my own derivation (marked INFERRED, with the
  argument). Book statements are not re-read; where the team's own docstrings make a mathematical claim I say so.
- Files were being edited and rebuilt during the audit (05:30–06:50 +08). Line numbers will drift; declaration
  names are the stable reference. Paths are relative to `poincare4d_modern/Poincare4DModern/`.
- I found no definition of the label "P0 #6" anywhere (sources, `docs/`, `tmp/team_prompts/`). The only
  "Seam 4 P0 #7" text is in the Step 3 docstrings. §6 covers every seam I can identify; if P0 #6 means something
  else, tell me and I will map it.

## 0. Verdict table

New findings (N) first, then status of earlier IDs.

| ID | Sev | Where | Finding |
|---|---|---|---|
| N1 | **P0 (obligation unprovable as typed)** | `BKKPR20Step3Obligation5D` (`Outer/BKKPR20_ActiveEndToEndBridge5D.lean:149–199`) vs `AnnularSphereCollarDualSystem.dual_unique` (`Outer/BKKPR20_Step3_OuterCollarsAndDualsBuild5D.lean:2372ff`) | The obligation is `∀ A : BKKPR20Step2Data5D` and pins `S_sys.sph = sph A.belt A.att`. `dual_unique` demands, for every belt **and** attaching sphere, a dual meeting all spheres and collar cores only at its pole. Such duals make every meridian of S ∪ T bound a punctured dual in the complement, so they force π₁(M_mid ∖ (S ∪ T)) = 1. The team's own docstring (`BKKPR20_Step3_FingerMoveDuals5D.lean:15–18`) says this group "may be nontrivial" and that the duals exist only **after a finger move of T**, i.e. for a new A′ (`BKKPR20Step2Data5D.applySmoothDiffeotopy`, `:1413`, sets `att' = att ∘ F`). The obligation cannot accept A′. Fix in §6: `∃ A′`. |
| N2 | **P0 (clause false when χ ≠ ∅)** | last conjunct of the Step 3 obligation (`Bridge:195–199`); `DoubleTubedCliffordNeckFamily` (`Outer/BKKPR20_Step3_UnconditionalStep3Bridge5D.lean:2538`) | O4, sharpened. The clause quantifies over **every** L with only `range (L k).framing ⊆ C.φ k '' whitneyModelBigCollar`. Take L inside `C.φ k '' whitneyModelOuterOpen`, which is in `C.K_W` (`OuterCollarsAndDualsBuild5D:3616`). Then `agree_north_bot` (`AnnularTubingAndNullhomotopy5D:3417`, z ∈ (5/16, 7/16)) makes ψ₁ equal L's framing, while `neck₁_disj_KW` (`Step3Bridge:2569`, \|z − 1/2\| ≤ 1/8) forbids ψ₁ in `K_W`. These contradict each other for z ∈ [3/8, 7/16). VERIFIED. The consumer already holds the fact that rules this out (`hL_mid_KW`, from `liftThinSuperEllipsoidAnnular_4d`, `Step3Bridge:1061`) but does not pass it (`:3318`). |
| N3 | **P0 (scale)** | `exists_twoScale_prop16_1_output_of_stage3` (`Core/BKKPR15_16Stage4PipingAndGluedMatch4D.lean:3439`, `hloop` at `:3460`), `…_fine_of_stage3` (`Core/BKKPR15_16Stage4Prop16_1FineScale4D.lean:87`) vs `hP1A` (`Bridge:288–290`) | Both producers of `TwoScaleProp16_1Output` need `δ_out ≤ chain(chain(chain(η_fill,3),5),2)`. `hP1A` fixes `δ_out := chain(chain(η_fill,5),2)`. `chainControlRadius` of a constant c is c/(4N) (`Core/ControlRadiusArithmetic.lean:175`). So for η_fill ≡ 1 the bound needs 1/160 ≤ 1/1920, which is false. VERIFIED. The extra factor `chain 3` comes from the field `one_connected_compl_eta` at `(δ_out, η_fill)` (`Core/TwoScaleProp16Interface4D.lean:850`). **No `OG` can be produced for `hP1A` on the current route.** |
| N4 | **P0 (gap; "P0 #7" not closed)** | `Outer/BKKPR20_Step3_FingerMoveDuals5D.lean`, `…Part2_5D.lean` | `exists_fingerMoved_step2_and_geometricDuals_5d` and `exists_annularSphereCollarDualSystem_of_geometricDuals` exist only in the docstring (`:45, :48`); grep finds no declaration. VERIFIED. `exists_annularSphereCollarDualSystem_pair_of_geometricDuals` (`Part2:1111`) takes the duals and `hdual_unique` **as input**. Nothing builds a finger-move chart between T and S, and nothing produces geometric duals. |
| N5 | P1 (A4′ unresolved; typing defect) | `exists_prop16_2_meridianSphere_avoiding_obstacleWExt_of_chart_and_B_dual` (`Core/BKKPR15_16Stage4MeridianClosure4D.lean:2060`) | `G'_B : CInfFramedSphere M OG.obstacleWExt` is meant to be "a clean dual of sheet B". But `obstacleW` contains every `disc'` core (`Interface:879`), and sheet B is part of one. So `G'_B` cannot meet B and cannot be its dual. VERIFIED (types). The real content sits in hypotheses (`hChartMatch`, the tube and patch maps, `hNPlus_avoid`). For the natural chart `flatChartOfEmbedding (twistedEmbedding W_full)`, `hChartMatch` fails: the model south pole (0,0,−4.75,0) lands in the own collar's outer half, outside φ''(model sets) (helper computation, INFERRED). The file has never been compiled (no `.olean`, source 05:37) and nothing uses it. |
| N6 | P1 (hidden leaf) | `exists_spinCompatible_outerCollarSystem_4d` (`Outer/BKKPR20_Step3_CollarSpinTwistBuild5D.lean:3342`) | Spin-compatibility needs `IsSmoothStablyParallelizable4D M_mid`, i.e. a global smooth stable 5-frame (`SpinParityAndCollarTwist5D:161`). The only proof is for `Euc4` (`:228`). For the middle level it is true (TW is trivial over a contractible base) but needs bundle triviality over a contractible smooth manifold, which the tree does not have. VERIFIED (no instance). |
| N7 | P1 (build blocker, 2-minute fix) | `ProperControlMapWitness.weakenRadius` in `Outer/MilnorMorseBoundaryFormula5D.lean:241` **and** `Outer/BKKPR20_Step1_Pure23ClosurePart0.lean:29` | Same fully-qualified name, same namespace. `Pure23ClosurePart1` imports Part0 and, through `BoundedSpreadCobordism5D → SmoothMorseLayerCobordism5D → Regular23HandleHomologyToSlides5D → Regular23PontryaginThomAlgebra5D`, also `MilnorMorseBoundaryFormula5D`. VERIFIED (import path computed). Part1 cannot compile. This is the **only** duplicate name in the whole tree (script scan of all files, VERIFIED). |
| N8 | **P0 (bounded-spread route)** | `exists_boundedSpreadCobordismPackage_of_extended_field_5d` (`Outer/BKKPR20_Step1_BoundedSpreadAssembly5D.lean:1124`) | Its input `hspread` (a uniform spread bound for an extended field `X_ext`) has no producer. The only extended field, from `exists_cap_ascent_field_5d` (`ExtAndFlow:743`), is the mixture `(1 − q)·vertical + q·X_self` in the collars (VERIFIED). The lemma "such mixtures keep a uniform spread" is false in general (§1.1). Fix: add one collar field (X_self vertical on the collars), after which `hspread` holds with L = `R_spread`. |
| N9 | P1 (O2, restated) | `exists_boundedSpread_simultaneous_cancellation_5d` (`Pure23ClosurePart1:288`, `hspread_new` at `:349`); spread lemmas in `OneFourTradingAndSameLevel5D` | The cancellation wrapper does not prove the post-edit spread bound; it takes it as a hypothesis, quantified over **all** admissible edits (VERIFIED). `spread_of_gap_isolated_blocks` gives `L + 2R`, but it needs edit-free gaps wider than R, so it cannot be iterated over rounds (§1.3). O2 is moved, not solved. |
| N10 | P1 | `exists_simultaneous_milnor_cancellation_5d` (`Outer/BKKPR20_Step1_HandleTradingCancelLocal5D.lean:742`; Prop form `SimultaneousMilnorCancellation5D`, `BoundaryCollarAndPure23Assembly5D:2308`) | No wall or radius demand (good). But it needs exact normal forms of both F and X on balls, and **isolation** of every pair: `hSu_p_transit` / `hSs_q_transit` require every other trajectory from p (into q) to leave the band (a, b) inside W₀. The only bounded-spread adapter, `exists_boundedSpread_adapted_morse_field_5d` (`BoundedSpreadLayers5D:283`), assumes all points sit at one level. Neither the separation of pairs nor the adapter for self-indexed non-same-level data exists (§1.2). |
| N11 | P1 (Step 2 unwired) | all Step 2 files | No theorem produces `BKKPR20Step2Data5D`, and no Step 2 file imports the bridge (VERIFIED). The arrows do not match literally (§2.1). `hr0` / `hBelt_inact` of the pasting theorem are not recoverable from the slide theorem's `∃ H'`. There is no multi-slide-per-block lemma and no geometric realisation of `U₂·S·V₃ = δ`. |
| N12 | P2 | build state | Several modules reported GREEN have no current `.olean` (they are being rebuilt): `BoundedSpreadExtAndFlow5D`, `BoundedSpreadAssembly5D`, `Step2_CobordismSlide5D`, `Step3_CollarSpinTwistBuild5D`, `Step3_SmoothDoubleTubeAlgebra5D`. Never compiled: `HalfComplementLoopFilling5D`, `FingerMoveDualsPart2_5D`, `Stage4MeridianClosure4D`, `FramedNeckSlide4D` + Parts 1–3, `OneFourTradingAndSameLevel5D`, `Pure23ClosurePart1/2A`, `Stage3TwoScaleMove4D`, `Stage3SphereAndArcs4D`. Table in §7. |
| N13 | P2 | docstrings | Name theorems that do not exist: `FingerMoveDuals5D:45,48`; `ParallelBlockPasting5D:14–17` (`pasteDisjointBlocksUpper3Handles_5d`, `…Lower2Handles_5d`); `ZeroFiveElimination5D` docstring (claims to prove `WallTrappedZeroFiveEliminationHyp5D`; the file stops at a wall-trapped adapter, `:5045`); Step 1B docstrings `exists_boundedSpread_simultaneous_23_birth_5d`, `exists_wallTrapped_simultaneous_cancellation_uncond_5d`. Do not count these as proved. |

Status of earlier IDs:

| ID | Status now | Basis |
|---|---|---|
| O1 | **open** | Bridge unchanged since 01:28 (source and `.olean` timestamps). All three obligations are still typed over `WallTrappedSelfIndexedStructure`. |
| O2 | open → N9 | |
| O3 | respected | Step 2 has no stabilisation: "stabil" and "birth" have no hits, and every output keeps `R.C` and the `M_mid` type (helper, spot-checked). |
| O4 | open, **worse** → N2 | `ObsAll = ObsSph ∪ ObsCol` (`OuterCollarsAndDualsBuild5D:2432–2437`); the clause is false, not merely hard. |
| O5 | closed in text | `BoundedSpreadMorseStructure5D.toPure23` (`Pure23ClosurePart1:76`) and the collar version (`:112`) exist, but Part1 cannot compile (N7). |
| S2 | **closed** | `modelH2EquivModelH3R` (`CobordismSlide5D:587`) vs `modelH2EquivModelH3` (`Upper3Handles5D:155`); no other Step1/Step2 duplicate. VERIFIED. |
| S5 | open, now precise | `BKKPR20Step2Data5D` has no slab control and opaque ι κ. The loop-filling theorems need a Σ-indexed `R` with `Regular23SlabControl5D`, and the half-complement theorem also needs `L₀`, `hL₀_track`, `hδ_small`, none of which the Step 3 obligation binds. |
| B4 | **closed at assembly level** | §5.1. |
| B5, B6 | open | `Core/BKKPR13_2ModelKinkyHandleSliceDisc4D.lean` started (120 lines, framing docstring, 06:02; being compiled). `…TraceExactTorusModel4D.lean` (T1, 1010 lines) is in progress. |
| A1 | half | Thin-sheet lemmas exist (`Stage4ThinSheets4D:687–757`), but `OuterCollarMatchesTwistedModel` (`Piping:2673`) still uses `thickModelSheetA'` / `thickModelSheetB`. |
| A2, A3 | open | `Stage3FramingPushoutTubes.covers` updated; no producer of `Stage3CleanDualOutput`, `OuterCollarMatchesTwistedModel`, `Stage3FramingPushoutTubes` or `Prop16_2PieceControl`. |
| A4 / A4′ | open → N5; recommend option (i) | §4.1. |
| S3 | blocked by N3 | The fine-scale export exists (`Prop16_1FineScale4D:70`) but inherits `hloop`. |
| S4 | open | `prop16_2_fill_loop_in_exterior` (`Prop16_2Gropes4D:508`) still gives only a continuous disc. |
| F1 | not re-checked today | |

---

## 1. Target 1 — Step 1B and the O1 bounded-spread seam

### 1.1 Does `BoundedSpreadCobordismPackage5D` get built? Not yet, and the obvious route is false (N8)

- **The package mirrors the old one** (VERIFIED: `BoundedSpreadCobordism5D:999` vs `SmoothMorseLayerCobordism5D:290`).
  - It has the same 12 fields (`R`, `ctrl`, `beltAnn`, `attAnn`, `hloTube_eq`, `hhiTube_eq`, `hS_inj`, `hT_inj`, `hS_open`, `hS_bij`, `hT_bij`, `hmid_emb`), plus a separate `bot_eq`.
  - Handles are graded by `⌊max 0 r_sm⌋₊` (`slabCritSet`, `:878`).
  - Step 2 and Step 3 therefore get exactly what they got from the old package: Σ-indexed handles and `Regular23SlabControl5D` with a constant K.
- **Its only producer is conditional.** `exists_boundedSpreadCobordismPackage_of_extended_field_5d` (`Assembly:1124`) needs `X_ext` on `CappedExt U` with `hspread` (constant L), `hX_nn` and `hX_pos`. `exists_extended_capped_ascent_field_5d` (`ExtAndFlow:1054`) supplies `hX_nn`, `hX_pos`, and r-preservation on the caps t ≤ 0 or t ≥ 1, but **no spread bound**.
- **The mixture.** Inside the collars, `exists_cap_ascent_field_5d` (`ExtAndFlow:743`, VERIFIED lines 761–765) uses `(1 − q z)·verticalExtVF + q z·X_self`.
  - `BoundedSpreadPure23Collar5D` (`:809`) constrains F and r on V₀ ∪ V₁ but says nothing about `X_self` there.
  - Positive-collinear curves of a convex combination are not reparametrised curves of either field.
- **Counterexample sketch** (helper, checked by me; INFERRED).
  - Set β ≡ 0, so F = 6t − ½ on a collar band, and `X_self = ∂_t + H`.
  - H alternates between a shear A·σ(y₂)∂_ρ and a rotation of (y₁, y₂) by 3π per cycle.
  - `X_self` orbits get increments +a, −a, +a, …, so their spread is at most a.
  - Where q ≈ 2/3 the mixture rotates by 2π per cycle, so every increment has the same sign and the drift grows linearly.
  - Placing such regions further and further out with A_n → ∞ gives unbounded spread for the mixture while `X_self` stays bounded.
  - Wall signs (pointwise) survive convex mixing; orbit-integral bounds do not.
- **Fix** (one field and one lemma; both INFERRED to be true):

  ```lean
  -- add to BoundedSpreadPure23Collar5D:
  X_vertical : ∀ w : CappedInterior U, w.1 ∈ V₀ ∪ V₁ →
    ∃ c > 0, S.X_self.toFun w = c • (cappedVerticalVF U).toFun w      -- name as in ExtAndFlow
  -- then:
  theorem extendedField_spread (S) (C) :
    let X := (exists_extended_capped_ascent_field_5d S C).choose
    ∀ s t, s ≤ t → ∀ γ, IsPosCollinearCurveBS X γ s t → |rExt S (γ t) - rExt S (γ s)| ≤ S.R_spread
  ```

  - With `X_vertical`, the mixture is a positive multiple of `X_self` on the interior and of the vertical field on the caps, and r is constant along cap fibres. A curve enters the interior once, so L = `R_spread`.
  - The edit constructors already shrink the collar to V ∩ Zᶜ (`OneFourTrading:593, :645`), so the field survives edits. It can be installed at the wall-trapped stage, where it costs nothing.

### 1.2 Q1: do the Milnor cancellation hypotheses match bounded-spread data? Partly (N10)

**Good** (VERIFIED, zero hits in the six `CancelLocal*` files): no reference to `WallTrapped`, `δ_wall`, `slabCut`, `r_sm` or `R_spread`. They work on any smooth T2 5-manifold, with an arbitrary index type and disjoint, locally finite regions `W₀`. There are no false framing, collar or radius requirements.

**Not supplied by `BoundedSpreadPure23Data5D`-type data:**
1. **Exact normal forms** `hφp_F`, `hφq_F`, `hφp_X`, `hφq_X` (X equals `morseGrad2` on closed balls).
   - The bounded-spread adapter (`BoundedSpreadLayers5D:283`) requires `hlevel : ∀ i, F (p i) = v`, all points at one level. It is instantiated only for pure-2/3 data (`:467`).
   - 0/5 elimination and 1/4 trading act on self-indexed but **not** same-level data, so a non-same-level adapter is missing.
2. **Isolation of every pair:** `hSu_p_transit`, `hSu_q_transit`, `hSs_q_transit`, `hSs_p_transit`.
   - Every descending or ascending trajectory other than γ₀ must leave the band (a, b) inside `W₀ i`.
   - If p connects to another index-(k+1) point below b, this is false.
   - So each pair must first be isolated (rearranged critical values, or slides). Nothing in Step 1 does this.
3. **Separate regions:** `W₀ i` pairwise disjoint and locally finite, containing the whole flow-out and no other critical points (`hX_pos_loc`), each with its own complete cut-off flow `Φ₀ i`.
   - Satisfiable once pairs are isolated (INFERRED).
4. **`htrans`**: satisfiable; this is transversality along γ₀.

**Output:** `K_supp i ⊆ W₀ i ∩ {a i < F < b i}`, F and X unchanged outside. There is **no spread clause**, so the uniform `R_spread` after infinitely many simultaneous cancellations is not delivered (N9).

The old route `bkkpr20Step1BObligation5D_of_handleTrading_5d` (`BoundaryCollarAndPure23Assembly5D:3253`) discharges the **wall-trapped** obligation. But it takes `WallTrappedZeroFiveEliminationHyp5D` and `WallTrappedOneFourTradingAndSameLevelHyp5D` (`:3116`, `:3134`) as hypotheses, and these are exactly the O1-blocked statements (walls kept through edits). Do not report Step 1B as closed on that basis.

### 1.3 O2 (N9): the spread lemmas cannot be iterated

| Lemma | Constant | Catch |
|---|---|---|
| `spread_of_gap_isolated_blocks` (`OneFour:785`) | L + 2R, independent of block count | Needs edit-free gaps wider than R between blocks |
| `spread_of_height_band_edit` (`:944`) | R_band + 2R | In-band bound assumed |
| `spread_of_height_band_gap_blocks` (`:1051`) | L + 4R | Same gap condition |
| `spread_of_piecewise_coarse_walls_5d` (`:1735`) | Σ over bands | Needs pointwise walls in every band, which edits destroy |
| `exists_boundedSpread_of_local_edits_5d` (`Layers:157`) | 2R + d, independent of count | Needs same level and point-local edits; cancellation regions do not fit |

**Why the gap lemma cannot be iterated** (INFERRED): after round 1, R₁ = L + 2R₀. Round 2 needs edit-free gaps wider than R₁ > L, but the only edit-free places are round-1 blocks, which have width ≤ L. With pairs at every radius, no finite sequence of rounds covers them all.

**Needed:** a per-region barrier lemma. A flow line crosses each cancellation region (bounded r-diameter d, flow-separated in F) at most once, and the regions at a given radius are finitely many. This gives a constant depending on d and R, not on the number of rounds. Without it, bounded spread does not survive the infinitely many edits.

### 1.4 Q2: does the package supply every field Step 2 and Step 3 need?

- **Step 2:** yes, the same as before. The algebra (`Regular23:2943`), the transversality (`TubeShrinking:1735`) and the control transfer (`TubeShrinking:1179`) consume `R`, `ctrl`, `beltAnn`/`attAnn`, the tube equalities and `hT_bij` literally (helper; arrow 1 spot-checked).
- **Step 3:** only partly.
  - The loop-filling theorems (`MiddleLevelLoopFilling5D:1558`, `HalfComplementLoopFilling5D:2017`) need a Σ-indexed `R` with `Regular23SlabControl5D`. The package has this for `pkg.R`.
  - But Step 3 works on the **slid** spheres `A.belt`/`A.att` (and after N1 on A′). Their cobordism `A.R` has opaque ι κ and no control.
  - The half-complement theorem also needs `L₀`, `hL₀_track` and `hδ_small`, which are not in scope in the Step 3 obligation.
  - S5 and the "uniform `C_extra`" are both closed by giving Step 2 data its own `ctrl` (§6, items 3–4). `exists_proper_controlRescaling_for_step3` then takes `C := max C_extra (12K + 4)` from that `ctrl`.
- The exact bridge diff is in §6.

---

## 2. Target 2 — Step 2 (`hStep2`)

### 2.1 Q1: the chain does not fit together yet (N11)

The real dependency is TubeShrinking → (algebra) → FramedNeckSlide → ParallelBlockPasting, with `FramedNeckSlide4D` **using** `CobordismSlide5D` (`slideUpperHalf_5d`, `shrinkUpperHalf_5d`), not the reverse. Each arrow:

| Arrow | Literal match? | Gap |
|---|---|---|
| Step 1 package → `exists_initial_transverse_upperHalf_isotopy_5d` (`TubeShrinking:1735`) | yes, with `cS := 1/2`; `pkg.hT_bij` is `IsRegular` | — |
| → algebra (`Regular23:2943`) + control transfer (`TubeShrinking:1179`) | yes | The shrink theorem (`:267`) also shrinks `R.lo` and has no control transfer, so it must run last. |
| → single slide `exists_single_annular_handle_slide_upperHalf_5d` (`FramedNeckSlide4D:1397`) | **no** | It takes `H : RegularUpper3Half5D` (not `R`), Finset-indexed `att`, `2·cT ≤ 1`, `θ : SphereS2` (not `unitSphere 3`), finitely many T (VERIFIED signature). `hU_contains` needs the whole `H.hiTube k` inside the block, but `SlabConnectivity:999` gives it only for the shrunk tube. `ElemUnitStep.slide a b` changes column b, while the slide changes handle a. |
| → pasting `pasteDisjointBlocksUpperHalf_5d` (`ParallelBlockPasting:250`) | partly | `hinact`, `hbot` match. `hr0` (`(H_blk b).hi_r₀ = H.hi_r₀`) and `hBelt_inact` have **no producer**: every builder sets `hi_r₀ := H.hi_r₀`, but `H'` is hidden inside the slide theorem's `∃`. `hcol_out` is unconditional where the slide gives a conditional clause. There is no lemma for several slides inside one block. |
| → `BKKPR20Step2Data5D` | **no producer** | Pasting returns only an upper half. Nothing realises `U₂·S·V₃ = δ` geometrically. `hatt_bij` for slid spheres has no producer (the slide gives `IsRegular`, i.e. only at v = 0). Nor do `hfin`/`htrans` against belts outside the slid list. |

Additional points:
- Adjacent pair blocks overlap in space, so blocks must be done in strided rounds. Only `locallyFinite_of_radius_window` exists for this (INFERRED).
- `annularAlgInter` (`Regular23:2778`) and `annularSphereAlgInter` (`AnnularSlidesCore:52`) have identical bodies but no bridging lemma. Both use the order (belt, att); dual slides need `annularSphereAlgInter_comm` (`:82`).

**Mathematics: no falsity found.**
- Kronecker over infinitely many handles uses two block-elementary products plus a permutation moving indices by at most 2.
- No stabilisation is used, so O3 is respected.
- The genericity for `hfin`/`htrans` is sound for countably many spheres. Each `F_j` is finite because locally finite `loTube` meets the compact `hiTube j`, and Sard is applied to a finite family.
- The radius conventions agree: `2cT ≤ 1` is the same as `cT ≤ 1/2`, and `s₀ ∈ [1/2, 1)`.

To do, in order:
1. Make the slide theorem export `H'.hi_r₀ = H.hi_r₀` and `H'.hiBelt3 = H.hiBelt3`.
2. Prove a k-slides-in-one-block lemma.
3. Prove a strided-rounds pasting lemma.
4. Prove `exists_step2Data_of_package_5d : Nonempty (BKKPR20Step2Data5D hU S.Wctrl orient)` in a **new** file that imports the bridge, `TubeShrinking`, `FramedNeckSlide4D` and `ParallelBlockPasting5D`. No import cycle results (closures checked).

### 2.2 Q2: did S2 unblock the joint import?

**Yes for Step 1A + Step 2** (VERIFIED):
- The rename is in place.
- A namespace-aware scan of every `.lean` file finds no duplicate fully-qualified name involving any Step1, Step2, Step12 or Regular23 file, except N7.
- `Upper3Handles5D` is in the bridge's closure, and `CobordismSlide5D` is in every Step 2 closure, so a joint file is now safe.

**But N7 hits any file that imports `Pure23ClosurePart0` together with anything that reaches `MilnorMorseBoundaryFormula5D`.** That includes every Step 2 closure and the bridge's own closure. Rename Part0's copy (or delete it and import the existing one) **before** wiring Step 1B into the bridge.

---

## 3. Target 3 — Step 3 (`hStep3`)

### 3.1 Q1: `exists_rescaled_middleLevel_both_halfComplement_loop_filling_5d` (`HalfComplementLoopFilling5D:2017`)

**Statement** (VERIFIED). Hypotheses: `ctrl : Regular23SlabControl5D Wctrl R` with Σ-indexed R, `eTop : N ≃ₜ Euc4`, `hδ_small`, `L₀`, `hL₀_track`, `C_extra`, `δ_det`. It produces one proper continuous r with:
- (1) filling of all loops in M;
- (2) filling in M ∖ T, where T = cores `R.hiTube j (θ, 0)`;
- (3) filling in M ∖ S, where S = cores `R.loTube i (0, θ)`;
- (4) the `C_extra` diameter transfer.

All fillings use the radius `min (chain δ_det 4) (chain (step3CollarRadius δ_det) 4)`, the same as the obligation's clause, so **the radii are right**.

**Sound** (INFERRED, proof structure read):
- M ∖ νT ≅ N ∖ ν(belt circles of the 3-handles) with N ≅ ℝ⁴. Circles have codimension 3, so the complement is simply connected, and a meridian of T_j is a push-off of a belt circle.
- M ∖ S works the same way from below: P minus circles, with P contractible, using `L₀` and `Wctrl.loop_fill`.
- This needs no duality between S and T; the hypotheses supply exactly what the proof uses.

**Sufficient for the obligation:** clause (1) only. Clause (1) alone is already available as `MiddleLevelLoopFilling5D:1558` (needs only `ctrl`, `eTop`).

**Not applicable as wired:**
- The obligation has no `L₀`, `hL₀_track` or `hδ_small` in scope.
- The theorem is typed for `pkg.R`, while Step 3 needs the half-complements of A's spheres.
- §6 fixes both.

**Is M_mid ∖ (T ∪ S) needed?** Yes. Part 4's immersed Whitney move needs Whitney discs with interiors in M_mid ∖ (S ∪ T_new) (`FingerMoveDuals5D:42`), and N1's `dual_unique` forces π₁(M_mid ∖ (S ∪ T)) = 1. The two half-complements do not give this by themselves. They are inputs to the finger-move and perspective-shift construction (BKKPR pp. 285–286 per the docstring, not re-read), which is exactly the part that is missing (N4).

**Consumers:** none (the file has no importer).

### 3.2 Q2: FingerMoveDuals + Part2 do not close "P0 #7" (N4)

- **`exists_paste_smoothPushDown_isotopy_4d` (`:824`):** a genuine ambient C^∞ diffeotopy from given push charts. Nothing constructs a push chart between T and S.
- **`applySmoothDiffeotopy` (`:1413`):** preserves embeddedness and the bijective derivative, because F is a diffeomorphism. `hfin'`, `htrans'` and `hkronecker'` are **hypotheses**, not derived from the push.
- **`immersedWhitneyMoveAnnularSphere_4d` (`Part2:684`):**
  - Its hypotheses force the Whitney disc to be **embedded** (φ an open embedding, the patch on the model parabola sheet). "Immersed" refers only to the moved sphere.
  - It guarantees only that the moved patch avoids `φ '' (V_dom ∩ range parabSheetF)`. Nothing controls new intersections with other spheres or with the sphere itself.
- **`exists_transverseChart_and_meridian_4d` (`Part2:769`):** hypotheses `hsph_inj`, `hEq`, a closed `ObsOther` not containing the point, and `htrans`. Satisfiable.
- **`exists_annularSphereCollarDualSystem_pair_of_geometricDuals` (`Part2:1111`):**
  - Takes the duals and `hdual_unique` as input. `hdual_unique` is satisfiable only if π₁(M_mid ∖ (S ∪ T′)) = 1 for the moved T′.
  - Unused.
- **Framing preservation:** fine for the diffeotopy part.
- **Missing pieces:**
  - the finger-move charts;
  - the choice of moves that kills π₁(M_mid ∖ (S ∪ T′));
  - the immersed Whitney moves that turn parallel copies into duals avoiding all other spheres and collars;
  - the two docstring theorems.

### 3.3 Q3: what is still unbuilt for `BKKPR20Step3Obligation5D`

No theorem has this conclusion, or the inner `∃ χ pairX pairY, ∀ δ_det, …`. VERIFIED by grep.

| Conjunct | Producer |
|---|---|
| χ, pairX, pairY (excess pairs) | none |
| r, continuity, properness, loop filling | `MiddleLevelLoopFilling5D:1558`, on `pkg.R` only; on A′ it needs A′'s `ctrl` (§6) |
| `C : SmoothOuterCollarSystem` around excess pairs | none (only the spin upgrade C → C′ and the empty-χ case) |
| collar diameter `chain δ_det 4` | needs uniform `C_extra`; closed by §6 item 3 plus `exists_proper_controlRescaling_for_step3` |
| `S_sys`, `S_big` and the four equalities | `Part2:1111`, conditional on duals: N1 + N4 |
| `IsSpinCompatibleWhitneyCollar` | `CollarSpinTwistBuild:3342`, conditional on N6 |
| neck family | none; the clause is false as typed (N2). The model pieces exist (`smoothDoubleTube_algebraic_duality_4d`, `exists_euclidean_neck_blend_4d`, `exists_oppositeSign_annular_parallelPushoff_pair_immersed_4d`, …), but `DoubleTubedCliffordNeckFamily` is never constructed |

**Typing:** the obligation is typed over the old structures. MiddleLevelLoopFilling imports the bridge directly; FingerMoveDuals, Part2 and HalfComplement import it through MiddleLevelLoopFilling. The neck, spin and collar chains do not import it. Because the obligation is a Prop taken as a hypothesis, its proof can live downstream of the bridge; import order is not a blocker.

---

## 4. Target 4 — Pillar 1A (`hP1A`)

### 4.1 Q1: the `D₀ ∪ H₋` meridian closure: obstruction in the current form; recommend A4′ option (i)

**What the model is** (VERIFIED from `modelMeridianExt`, `twistedWIntCore`):
- The sphere lies in the hyperplane {y₁ = 0}. Its north cap is the graph y₂ = `smoothTwistedHeight`(y₀), i.e. the normal plane of W at its centre, inside ‖u‖ ≤ 15/64.
- It meets `twistedWIntCore` (the W_int disc) exactly once, at (0, 0, 3/2, 0), transversally. This is **the right transverse sphere locally**, and it replaces the Clifford torus at p±, so A4's "p± lies in the own collar" problem disappears **in the model**.
- Framing: e = 0 by type (`CInfFramedSphere`). The two hits with sheet B at (0, 0, 1, ±√91/2) have opposite signs (reflection y₃ ↦ −y₃), which fits tubing into ± parallel copies of a dual of B.

**Why it does not close A4:**
1. **Typing defect (N5).** `G'_B : CInfFramedSphere M OG.obstacleWExt` is disjoint from every `disc'` core, including B, so it is no dual of B.
   - The satisfiable statement needs a geometric dual Σ_B of B's disc that meets `obstacleWExt` in exactly one disc of B around one point, avoids all other `disc'` cores, K, the boundaries, **all closed outer annuli** and `G.bodyCarrier`, and is small enough to sit in `interior (N₀ k)` (`hSW_sub`).
   - Nothing produces such a dual. `Stage3CleanDualOutput` and `OG.dual'` are constrained only against discs, not against Whitney collars or grope bodies (`stage3WhitneyObstacle = K ∪ bdry ∪ F′ cores`, `Builder:30`).
   - This is the regress identified in Audit #1 §1.4, moved to sheet B.
2. **`hChartMatch` fails for the natural chart** (N5, helper computation; INFERRED):
   - the model truncates the collar to `ball 0 4`, but `outerCollarClosedHalf` has the full normal D²;
   - the lower hemisphere at normal radius ≈ 4.3–5 passes through ‖u‖ ∈ [1/3, 1), i.e. through the own collar.
   - A valid φ would have to squeeze the collar's normal thickness inside radius 4. Nothing produces such a φ.
3. **Never compiled, no consumer.**

**Recommendation: option (i), drop `S_W`.**
- **The cost of option (ii)** is a clean-dual producer plus a squeezed chart, i.e. the same regress as A4.
- **Nothing downstream uses `S_W`.**
  - `twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_ch17_18` (`Interface:1439–1441`) only threads it through.
  - In the new parallel 1B assembly every `S_W` binder is underscored (`BKKPR26_ParallelPillar1BAssembly4D.lean:86–92`), and `ParallelPillar1BSliceDiscDesignPackage4D` does not mention it.
- **Dropping it is a pure type edit.**
  - Copy `twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_ch17_18` and `…_and_parallelSliceDiscDesign` with the ∃ `S_W` and its three clauses removed from `hP1A`, and the four binders removed from `hCh17_28`. The 10-line proofs go through unchanged.
  - Keep the old theorems as corollaries.
- **Revisit only if the eventual Ch. 17–18 producer of `ParallelSliceDiscTowerStep4D` needs a transverse sphere inside `N₀ k`.** (Audit #2 §1.3; book from memory.) Then do (ii) with the retyped dual above.

### 4.2 Q2: what remains for `hP1A`

`hP1A` reduces to `hStage4` (`Core/BKKPR15_16Stage4SmoothGropeAndDual4D.lean:572`), i.e. ∃ `OG` + `TwoScaleProp16_2Stage4Data OG`. `assemble_twoScale_prop16_2` (`:529`) then proves all 12 clauses. VERIFIED.

| Item | Producer | Status |
|---|---|---|
| ∃ `OG` at hP1A's `δ_out` | `…_of_stage3` (`Piping:3439`), `…_fine_of_stage3` (`FineScale:70`) | **blocked by N3**; also need `Stage3CleanDualOutput`, push tubes, twisted match, collar tubes (none produced) |
| ∃ `δ_geom` | `hgeom` is choosable | but `Stage3CleanDualOutput` at `δ_geom` has no producer |
| Clauses 1–5, 8, 9 (N₀) | `exists_stage4_grope_neighborhoods` (`:404`) | proved, given the Stage 4 data D |
| Clause 6 (transverse) | via `Stage1MeridianClosure` | conditional (N5); dropped under option (i) |
| Clauses 7, 10, 11 | `Prop16_2PieceControl` | **no producer** |
| Clause 12 (inner collar ⊆ stage 1) | `prop16_2_stage1_from_ambient_tubing` (`Prop16_2Realization4D:1232`) | conditional; 0 callers |
| `G_W` | `prop16_2_stage2_from_smooth_caps` (`Realization:83`) | conditional; 0 callers |
| Stage 3 global | `whitney_move_twoScale_core_4d` (`Stage3TwoScaleMove4D:3199`), `fig15_9_push_disc_off_whitney_4d` (`Stage3LocalMoves4D:3890`), arc wrappers (`Stage3SphereAndArcs4D`) | local moves only; the global even/odd iteration producing `Stage3CleanDualOutput` is absent; TwoScaleMove and SphereAndArcs have no `.olean` |

**N3 fix (choose one).** Either way, keep the Ch. 17–18 radius chain unchanged.
- **(a) Re-base the chain.** Set `δ_out := chain(chain(chain(η_fill,3),5),2)` in `hP1A`, `hP1B`, the two DET assemblies (`Interface:1362`, `BKKPR26_ParallelPillar1BAssembly4D:68/133`) and the bridge wrapper (`:287–326`).
  - Smaller `δ_out` strengthens `OG`'s smallness fields and `hN₀_small`, which helps the consumers.
  - It weakens only `one_connected_compl_eta`, whose consumers are `Prop16_2Gropes4D:521` (hP1A side, loop size stated relative to `δ_out`) and the legacy `GenuineDETArchitecture4D:661`.
  - So (a) looks like a consistent edit, but compile it before trusting it.
- **(b) Remove the loss.** Prove a 1-connectedness estimate for the complement of the collars without the extra `chain 3`.

---

## 5. Target 5 — B4 and progress

### 5.1 B4: closed at the assembly level (VERIFIED)

- **The retyped package and assembly exist and compile.** `Core/BKKPR26_ParallelPillar1BAssembly4D.lean` (`.olean` 05:32 > source 05:29) defines `ParallelPillar1BSliceDiscDesignPackage4D` over `ParallelRamifiedBWSpec` and `ParallelSliceDiscTowerStep4D` (`spec`, `hsched`, `step`, `design`, `stage1_*`).
  - `flatFramedDiskFamilyOutput_of_hP1B_and_parallelSliceDiscDesign` and `twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_parallelSliceDiscDesign` are proved by plugging into the existing DET assembly.
- **No forbidden text, no import of the bridge.** No `sorry`, `axiom` or `native_decide`; the closure does not contain the bridge, `Pure23ClosurePart0` or `MilnorMorseBoundaryFormula5D`.
- **No wiring change is needed.** The bridge and `MasterReduction` take `hDET` as a Prop.
- **The spec type permits balanced signed Whitehead nodes, but nothing yet records the balance.** `ParallelRamifiedBWSpec` (`Decomposition/ParallelBingWhitehead.lean:1252`) allows genus-g parallel Bing nodes and signed parallel Whitehead nodes (`WhiteheadNodeSpec.parallel m hm sgn`). B5's condition (balanced kinks) is still not recorded anywhere.
- **What remains of B4's purpose:** the producer of `Nonempty (ParallelPillar1BSliceDiscDesignPackage4D …)` (B3, B6). It is still the deepest unproved block.

### 5.2 Honest progress, same ruler as Audits #1/#2

Weights: Layers 0+1 24%, DET 45%, Outer 29%, final wiring 2%.

| Layer | Audit #1 | Audit #2 | Audit #3 | Basis for the change |
|---|---|---|---|---|
| 0+1 | 95–100% | 95–100% | 95–100% | unchanged |
| DET | 28–36% | 28–34% | **28–33%** | Gains: B4 retype (type-correctness, no producer); T1/B6 model files started (not compiled). Losses: N3 (no `OG` producible for `hP1A` as stated); N5 (meridian closure mistyped and uncompiled). The lower figure does not move: no new producer of a P0 item. |
| Outer | 55–62% | 55–62% | **55–60%** | Gains: CancelLocal, TubeShrinking, BoundedSpread Cobordism/Layers and FingerMoveDuals Parts 1–2 compiled. Losses: N1/N2 (Step 3 obligation needs retyping; the neck clause is false), N4 (no duals), N6 (hidden spin leaf), N8/N9 (bounded-spread `hspread` missing, naive route false, O2 not solved), N11 (Step 2 unwired). More remains than Audit #2 assumed, so the upper bound drops. |
| Final | 50% | 50% | 50% | Reduction compiles conditionally; F1 not re-checked. |
| **Total** | **52–59%** | **52–58%** | **52–57%, lower figure 52%** | lower 22.8 + 12.6 + 16.0 + 1.0 = 52.4; upper 24 + 14.9 + 17.4 + 1.0 = 57.3 |

The lower figure has not moved since Audit #1. Everything compiled since then is either an assembly over open producers or a local piece. None of the four obligations, nor `hP1A`/`hP1B`, has a producer. Two of the obligations (Step 3; and Step 1B in its bounded-spread form) are not provable as currently typed.

Distance by obligation (judgement, ±50%, no measured prover rate on this tree):

| Obligation | Remaining work | Estimate |
|---|---|---|
| `hStep1B` | Retype (§6), N7, the collar field + `hspread` lemma (N8), non-same-level adapter + pair isolation (N10), per-region barrier lemma (N9) | 2–3 weeks. Up from 1–2: O2 is genuinely open. |
| `hStep2` | Slide export, multi-slide, strided rounds, `U₂SV₃` realisation, Data producer with `ctrl` (N11) | 2–3 weeks |
| `hStep3` | Excess-pair collars, finger moves + duals (N4), spin leaf (N6), neck family after the N2 retype | 4–6 weeks. Up from 3–5: N4 and N6 are bigger than assumed. |
| `hP1A` | N3 re-base, Stage 3 global iteration, A1/A2 contract, piece control; S_W dropped | 4–8 weeks |
| `hP1B` | B3/B6/T1/M1 + Ch. 17–18 producer + §28 design | 6–12 weeks; still the critical path |

### 5.3 Top 5 actions, strict priority

0. **Two-minute chore first (N7).** Rename `ProperControlMapWitness.weakenRadius` in `Outer/BKKPR20_Step1_Pure23ClosurePart0.lean:29` to `ProperControlMapWitness.weakenRadius'` (two call sites in Part0/Part1). Better: delete it and import `MilnorMorseBoundaryFormula5D`.
1. **One owner, one commit: the bridge retype of §6** (O1 + N1 + N2 + S5 + the Step 3 `L₀` binders), before anyone proves anything against the obligations.
   - Acceptance: the bridge and `MasterReduction` recompile. The old wall-trapped obligation is kept as `BKKPR20Step1BObligation5D_wallTrapped` with a corollary into the new one (via `WallTrappedSelfIndexedStructure.toBoundedSpreadPure23`, `BoundedSpreadCobordism5D:1279`).
2. **Pillar 1A contract repair** (cheap, prevents wasted Stage 3 work).
   - N3 re-base (§4.2 a). Acceptance: one compiled `example` instantiating `exists_twoScale_prop16_1_output_of_stage3` at hP1A's `δ_out`.
   - A4′ option (i) wrappers (§4.1).
   - A1: switch `OuterCollarMatchesTwistedModel` to the thin sheets.
3. **Step 1B, decide whether bounded spread can work at all.**
   - Add `X_vertical` to `BoundedSpreadPure23Collar5D` and prove `extendedField_spread` (§1.1). This closes the package once `S` is built.
   - Then the per-region barrier lemma (§1.3). If it cannot be proved, bounded spread does not survive the infinitely many edits, and the fallback is wall-preserving local edits.
4. **Step 3 duals (N4) and spin leaf (N6).**
   - Finger-move charts between T and S; the choice of moves making π₁(M_mid ∖ (S ∪ T′)) = 1; immersed Whitney moves into geometric duals avoiding all other spheres and collars.
   - `IsSmoothStablyParallelizable4D (BKKPR20MiddleLevel5D S)`: either from a global frame of `CappedInterior U` (bundle triviality over a contractible base), or by replacing the spin route with a local framing argument.
5. **Step 2 assembly file (N11)**, in the order of §2.1.

Not ranked, but standing: Pillar 1B producers (B3/B6) are still the critical path. They are not cheaper per hour than items 1–5, so they stay with their current owners.

---

## 6. Exact atomic bridge diff (O1 + N1 + N2 + S5 + Step 3 binders; B4 needs no bridge change)

All changes are to `Outer/BKKPR20_ActiveEndToEndBridge5D.lean`, except where marked "outside". None of these names or signatures has been compiled; they are blueprints matched to the current declarations.

**(0) Imports.** Neither file imports the bridge; closures checked.

```lean
import Poincare4DModern.Outer.BKKPR20_Step1_BoundedSpreadCobordism5D   -- BoundedSpreadPure23Data5D, package
import Poincare4DModern.Outer.BKKPR20_Step2_ParallelBlockPasting5D     -- reindexRegular23HandleCobordism5D
```

The second import pulls `CobordismSlide5D` into the bridge closure. That is safe after S2, but slow (478 kB, being rebuilt). The cleaner alternative is to move `reindexRegular23HandleCobordism5D` (`ParallelBlockPasting5D:1375`, about 40 lines) into a small new file imported by both.

**(1) Step 1B (O1).** The package goes inside the obligation, because its producer still lacks `hspread` (N8). Pure-2/3 and same-level are fields of `BoundedSpreadPure23Data5D`.

```lean
def BKKPR20Step1BObligation5D : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (_hL₀_proper : IsProperMap L₀) (δ_in : ControlRadius),
    ∃ S : BoundedSpreadPure23Data5D hU D eU δ_in,
      Nonempty (BoundedSpreadCobordismPackage5D S) ∧
      (∀ (x : P) (t : unitInterval),
        dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
          δ_in (S.Wctrl.r (cappedBottom U (L₀ (t, x)))))
```

**(2) Middle level.** In `BKKPR20MiddleLevel5D`, `exists_middleOrientation`, and every `letI` in the two obligations: `(S : WallTrappedSelfIndexedStructure …)` becomes `(S : BoundedSpreadPure23Data5D …)`, and `regular_level_five_halves_5d S` becomes `S.regular_level_five_halves`. The package's R-type uses the same term (`BoundedSpreadCobordism5D:1009`), so it should unify definitionally.

**(3) Step 2 data gets its own control (S5).** Add `Wctrl` as a parameter and four fields.

```lean
structure BKKPR20Step2Data5D
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} (hU : IsOpen U) {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    {M_mid : Type} [MetricSpace M_mid] [ChartedSpace Euc4 M_mid]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid] (orient : SmoothOrientation4D M_mid) where
  ι : Type
  κ : Type
  R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid (⟨U, hU⟩ : TopologicalSpace.Opens P) ι κ
  -- NEW (S5): radius grading and uniform slab control of the *slid* cobordism
  c₂ : ℕ → ℕ
  c₃ : ℕ → ℕ
  eι : (Σ n, Fin (c₂ n)) ≃ ι
  eκ : (Σ m, Fin (c₃ m)) ≃ κ
  ctrl : Regular23SlabControl5D Wctrl (reindexRegular23HandleCobordism5D R eι eκ)
  bot_eq : …            -- unchanged (now also derivable from ctrl.bot_eq)
  belt … hkronecker     -- unchanged
```

Uses (VERIFIED signature): `reindexRegular23HandleCobordism5D (R : … ι κ) (eι : ι' ≃ ι) (eκ : κ' ≃ κ) : … ι' κ'`.

**(4) Step 2 obligation.**
- Retype `S` and `_pkg` as in (1)/(2): `(_pkg : BoundedSpreadCobordismPackage5D S)`.
- The conclusion becomes `Nonempty (BKKPR20Step2Data5D hU S.Wctrl orient)`.

**(5) Step 3 obligation (N1 + N2 + Step 3 binders).**

```lean
def BKKPR20Step3Obligation5D : Prop :=
  ∀ {P : Type} [...same instances...] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ_in)
    (_pkg : BoundedSpreadCobordismPackage5D S)
    (_hδ_small : ∀ t : HalfLine, δ_in t ≤ 1 / 8)                                   -- NEW
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))               -- NEW
    (_hL₀_track : ∀ (x : P) (t : unitInterval),                                     -- NEW
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ_in (S.Wctrl.r (cappedBottom U (L₀ (t, x))))),
    let M_mid := BKKPR20MiddleLevel5D S
    letI : ChartedSpace Euc4 M_mid := regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid := (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    ∀ (orient : SmoothOrientation4D M_mid) (A : BKKPR20Step2Data5D hU S.Wctrl orient),
    ∃ A' : BKKPR20Step2Data5D hU S.Wctrl orient,                                   -- NEW (N1): finger-moved data
      ∀ (θ_S θ_T : A'.ι → SphereS2) (p : A'.ι → M_mid),
        (∀ i, (A'.belt i).core (θ_S i) = p i) →
        (∀ i, (A'.att (A'.perm i)).core (θ_T i) = p i) →
        (∀ i, manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (A'.belt i) (θ_S i))
          (annularSphereLocalCoreMap4D (A'.att (A'.perm i)) (θ_T i))
          (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1) →
        ∃ (χ : Type) (pairX : χ → A'.ι) (pairY : χ → A'.κ),
          ∀ δ_det : ControlRadius,
          ∃ r _hr _hr_prop C S_sys S_big,
            -- conjuncts 1–8 unchanged, with A' for A
            Nonempty (∀ (discCInf : ∀ k : χ, CInfFramedDisc (C.b_int k))
              (L : χ → AnnularCInfFramedSphere M_mid ∅),
              (∀ k u, ‖(u : Euc 2)‖ ≤ 63 / 64 → (discCInf k).core u ∉ S_big.ObsAll) →
              (∀ k, Set.range (L k).framing ⊆ C.φ k '' whitneyModelBigCollar) →
              -- NEW (N2): the facts the consumer already has from liftThinSuperEllipsoidAnnular_4d
              (∀ k (w : SphereS2) (v : ClosedD2), |w.1 2| ≤ 7 / 8 → (L k).framing (w, v) ∉ C.K_W) →
              (∀ k l, Disjoint (Set.range (L k).framing) (Set.range (C.b_int l).map)) →
              Pairwise (Disjoint on fun k => Set.range (L k).framing) →
              (∀ k, ∃ (u₀ : ClosedD2) (w₀ : SphereS2), |w₀.1 2| < 3 / 4 ∧
                (∀ u w, (discCInf k).core u = (L k).core w ↔ u = u₀ ∧ w = w₀) ∧
                manifoldTransverseSign4D orient (discCoreMap4D (discCInf k))
                  (annularSphereLocalCoreMap4D (L k) w₀) u₀.1 (sphereLocalCoord4D w₀) ≠ 0) →
              (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (Set.range (discCInf k₁).core) (Set.range (L k₂).core)) →
              DoubleTubedCliffordNeckFamily orient C discCInf L)
```

Notes on (5):
- **Outside the bridge, for atomicity:** in `Outer/BKKPR20_Step3_UnconditionalStep3Bridge5D.lean`, give the `buildNecks` binder of `exists_annularGeomData_of_step2_collars_and_necks_4d` (`:3269`) the same type. At `:3318`, pass `hL_mid_KW hL_disj_bdy hL_pw hL_disc_diag hL_disc_off` (already destructured at `:3313`).
- I have **not** shown the strengthened neck clause satisfiable. It only removes the counterexample of N2.
- The counterexample becomes impossible for this reason: the band |w₂| ≤ 7/8 of L, where the necks attach, is off `K_W`.

**(6) Bridge proof (`exists_cappedCylinder_product_preserving_bottom`).** Line numbers are as of 01:28.

```lean
  obtain ⟨S, ⟨pkg⟩, hL₀_track⟩ := hStep1B hU D eU L₀ hL₀_proper δ        -- replaces :212
  -- delete :213 (exists_regular23_cobordism_and_slabControl_of_pure23_morse_5d)
  ...
  obtain ⟨A⟩ := hStep2 S pkg (fun _ => le_rfl) L₀ hL₀_track orient        -- :220 unchanged
  obtain ⟨A', buildA'⟩ := hStep3 S pkg (fun _ => le_rfl) L₀ hL₀_track orient A   -- NEW
  -- :221–233: replace every `A.` by `A'.` (extract_excess_pairs…, mkLocalC1TransversePairData…)
  obtain ⟨χ, pairX, pairY, buildStep3⟩ := buildA' θ_S θ_T p hp_S hp_T hdiag   -- replaces :234
  -- :235–268: replace `A.` by `A'.`; the buildNecks argument of
  -- exists_annularGeomData_of_step2_collars_and_necks_4d keeps its name.
  exact ⟨e, fun m => A'.bot_eq m ▸ he m⟩                                   -- :269
```

Everything downstream is generic (`product_of_regular23_and_annularGeomData_and_DET_5d` takes any `R`, `T`, `buildGeom`; `UnconditionalGeomData5D:559`, VERIFIED).

**(7) Kept and broken declarations.**
- **Keep the old route.**
  - Rename the old Step 1B definition to `BKKPR20Step1BObligation5D_wallTrapped`.
  - In `Outer/BKKPR20_Step1_BoundaryCollarAndPure23Assembly5D.lean:3253/3277`, retarget `bkkpr20Step1BObligation5D_of_handleTrading_5d` and `exists_step1B_data_of_handleTrading_5d` to that name.
  - Add `step1B_of_wallTrapped`. It needs, in addition, a converter `Pure23RegularCobordismPackage5D S → BoundedSpreadCobordismPackage5D (S.toBoundedSpreadPure23 …)`, which does not exist yet; the fields correspond one to one.
- **`applySmoothDiffeotopy` breaks.** It (`FingerMoveDuals5D:1413`) constructs `BKKPR20Step2Data5D` and must also supply `c₂ c₃ eι eκ ctrl`.
  - Until there is a lemma transporting `Regular23SlabControl5D` along a diffeotopy with control tracks, take `ctrl'` as an argument.
- **Final layer:** `MasterReduction` is unchanged (it refers to the obligations by name). B4 needs no bridge edit: hDET is a Prop. For the final file, add a corollary there taking `hP1A` + the parallel `hCh17_28` (`twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_parallelSliceDiscDesign`); after A4′(i), use the no-`S_W` variants.

What this diff does **not** fix: N3 (Pillar 1A scale, §4.2), N4/N6 (Step 3 content), N8–N11 (Step 1B/2 content), B3/B6 (Pillar 1B). It only makes the obligations provable in principle and typed against the live structures.

---

## 7. Build-state table (timestamps, read-only; 06:10–06:50 +08)

| Module | src | .olean | State |
|---|---|---|---|
| Step1 CancelLocal (Local5D, Part123, 4A–4E) | 01:53–05:08 | 01:57–05:09 | current |
| Step1 ZeroFiveElimination5D | 05:32 | 05:54 | current |
| Step1 OneFourTradingAndSameLevel5D | 05:37 | — | never compiled |
| Step1 Pure23ClosurePart0 / Part1 / Part2A | 05:39 / 05:35 / 05:45 | 05:46 / — / — | Part1 blocked (N7) |
| Step1 BoundedSpread Cobordism / Layers | 04:16 | 04:19 / 04:20 | current |
| Step1 BoundedSpread ExtAndFlow / Assembly | 05:32 / 05:14 | — | being compiled (lean processes seen) |
| Step2 TubeShrinking / ParallelBlockPasting / SlabConnectivity | 04:57 / 03:38 / 01:44 | 04:59 / 03:42 / 01:46 | stale against `CobordismSlide5D`'s 05:29 edit |
| Step2 CobordismSlide5D | 05:29 | — | being compiled |
| Step2 FramedNeckSlide4D + Part1/2/3 | 03:30–05:48 | — | never compiled |
| Step3 FingerMoveDuals5D / Part2 | 04:10 / 05:40 | 04:11 / — | Part2 never compiled |
| Step3 HalfComplementLoopFilling5D | 05:11 | — | never compiled |
| Step3 MiddleLevelLoopFilling5D | 03:02 | 03:05 | current |
| Step3 SmoothDoubleTube Algebra / Nullhomotopy / Model | 05:29 / 00:58 / 02:51 | — / — / 02:57 | Algebra and Nullhomotopy have none |
| Step3 ImmersedPushoffAndArc / EuclideanNeckModel | 01:14 / 01:30 | — | none |
| Step3 CollarSpinTwistBuild5D | 06:05 | — | being compiled |
| Bridge | 01:28 | 01:30 | current (old types) |
| Core Stage4 ThinSheets / Piping / Prop16_2Realization / Prop16_2Gropes | 03:24–04:11 | 03:25–04:36 | current |
| Core Stage4MeridianClosure4D | 05:37 | — | never compiled |
| Core Stage3 TwoScaleMove / SphereAndArcs / LocalMoves | 03:30 / 03:31 / 04:16 | — / — / 06:03 | first two never compiled |
| Core BKKPR26 ParallelCollarAdding / ParallelPillar1BAssembly | 05:10 / 05:29 | 05:19 / 05:32 | current |

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `unsafe` in any listed source. The only hits are doc-comment words. VERIFIED by grep.
