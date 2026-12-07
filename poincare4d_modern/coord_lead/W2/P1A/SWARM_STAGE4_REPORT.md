# Swarm Stage 4 Report — Frontier #2 v4 (`P1AWhitneyCompletionHyp_v4`)

Owner: Claude Opus 5.5.

**Status (2026-12-06 12:20Z): NOT CLOSED.** Nineteen modules of this line are compiled to `.olean`
and gated: 01–06, 04B, 04C, 04D, 04E1–04E9 and 04F (round 4, §0000). Last gate: 197 project modules,
31,618 constants, 0 `sorryAx`, axioms `[propext, Quot.sound, Classical.choice]`.

**What is now unconditional.** For every Casson datum `A` at the piece radii,
`swarmW04E_exists_GPFamily` + `SwarmW04EGPFamily.exists_whitneyFamily` (04E9) produce, at the exact
types of `SwarmW02WhitneyDiscData`, 7 of its 15 Whitney/collar fields:
- `b_W` and `whitney k : CInfFramedDisc (b_W k)`, whose whole thickening misses
  `stage3WhitneyObstacle P A.F`; it is the real A4 Whitney disc, with all `F'` hits tubed into `G'`
  push-offs;
- `whitney_small`, `whitney_lf`;
- `whitney_bij_fderiv`, `whitney_dp_open`, `whitney_finite_dp`.

**What is still open.** The 8 collar fields: `b_W_pw`, `b_W_K`, `outerCollar`, `pair_in_collar`, and
the four collar bookkeeping fields (they follow once the collar lies in A4's `N k`).
`swarmW04F_stage3_of_exists_collar` (04F) reduces `Stage3CleanDualOutput` to exactly these, packaged as
`SwarmW04FCollarData`. **No producer of `SwarmW04FCollarData` exists; so no unconditional
`Stage3CleanDualOutput` exists, and `SwarmW02WhitneyDiscObligation` is not discharged.** The
obstruction is in §0000.7.

No `Accept/` file was written. No frozen or peer-owned file was touched.

## 0000. Update 11:40Z — round 4: modules 04E1–04E5 (tubing side of `whitney k`)

### 0000.0 Resume check and builds

The server restarted at 18:58 local (10:58Z). Modules 04E1 (18:34 local), 04E2 (18:47) and 04E3
(18:57) had been compiled by the previous run of this session; the report had not yet been updated.
I checked them:
- build logs `/tmp/swarmW-probe/build-04E{1,2,3}.log`: `Build completed successfully`, no warning
  or error from these modules;
- the 04E3 source equals the last probe file (`runs/050`) byte for byte;
- a word grep finds no `sorry`/`admit`/`axiom`/`instance`.

**04E3 was changed after the restart (non-breaking strengthening, rebuilt 19:12 local).** The chain
state now records that every tube piece lies in the interior image `F_{i p}.framing '' handleInterior`.
`swarmW04E_tube_chain` gains one conclusion: the core lies in `D₀`'s core ∪ those interior images ∪
the push-off cores. Without it the final disc could not be shown to miss `⋃ ∂`. No module outside
this line imports 04E3 (checked by grep). The previous source is kept at
`/tmp/swarmW-probe/r5/W04E3.prev-installed.lean`.

None of 01–06, 04, 04B, 04C, 04D, 04E1, 04E2 was modified. Their `.olean` timestamps are unchanged
(01 16:24, 02 16:25, 03 16:25, 04 17:08, 05 17:00, 06 17:16, 04B 17:36, 04C 17:53, 04D 18:09,
04E1 18:34, 04E2 18:47 local).

Builds are single-target `lake build Poincare4DModern.Core.<Module>`. Every build ends with
`Build completed successfully`, with no warning and no error from the built module. Logs:
`/tmp/swarmW-probe/build-04E3b.log`, `build-04E4.log`, `build-04E5.log`.

Gate: `coord_lead/tools/gate.sh` over 04E5 + 05 + 06 (closure includes 01–04, 04B–04D, 04E1–04E4).
Log: `/tmp/swarmW-probe/gate-04E5.log`.
- 192 project modules, 31,514 constants, closure 100,096;
- `PROJECT_AXIOM_DECLS 0`, `DECLS_USING_SORRYAX 0`;
- `AXIOMS_REACHED #[propext, Quot.sound, Classical.choice]`, `NONSTANDARD_AXIOMS #[]`.

`#print axioms` gives `[propext, Classical.choice, Quot.sound]` for every export. Probe runs
`/tmp/swarmW-probe/runs/036–056` (plain `lean`) are not evidence.

| Module (`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney…`) | Lines | sha256 (first 16) | `.olean` (local) |
| --- | --- | --- | --- |
| `04E1_ThinFramingCleanCore4D.lean` | 439 | `a63dea3185a98458` | 18:34 |
| `04E2_PushoffFamily4D.lean` | 690 | `d0a282ca0ff71758` | 18:47 |
| `04E3_TubeChain4D.lean` | 610 | `5ff557ff7a890890` | 19:12 |
| `04E4_TubeAssemblyPushoffFin4D.lean` | 240 | `63a42df0f5caa2f1` | 19:17 |
| `04E5_TubeDataBuilder4D.lean` | 546 | `2f5bdefa5f2f1d22` | 19:30 |

### 0000.1 Route change: library pipe tubing replaces hand-built `SmoothPipeTubingData`

Round 3 planned to build `SmoothPipeTubingData` by hand (pipe chart along an arc in `F'_i`, normal
forms; estimated 2,000–3,500 lines). The library already has the Stage 2 move
`disc_tube_along_guiding_arc_4d` (`BKKPR15_16GlobalProp16Unconditional4D.lean:14807`). It tubes one
transverse hit of a disc `D` with a disc `F` along a guiding arc in `F` into a push-off `g` of a
dual sphere, keeps the bijective chart derivative, and returns exact formulas for every zone. So the
route is now:
library move per hit (04E3) + library push-off engine `exists_good_parallel_sphere_pushoff` (04E2,
04E4). Module 04C's multi-tube engine is not used on this route. Its unconditional
`PreparedFramedPipeReplacement` producer remains available for Module 07.

### 0000.2 What each module proves

- **04E1** (thinning, 439 lines). `swarmW04EThinDisc`: the normal rescaling `(x, w) ↦ (x, σ(x) w)`
  gives a disc on the same framed boundary with the same core and a smaller thickening, and keeps the
  bijective derivative. `swarmW04E_exists_thin_avoid`: if the core and the framed boundary miss a
  closed set, then some thinning misses it with its whole thickening.
  `swarmW04E_whitney_of_cleanCore` / `…Fields…`: if the core is clean, this gives the four disc fields
  at the exact type.
- **04E2** (push-off family, 690 lines). `SwarmW04EGenFamily`: the general-position invariant of discs
  and active spheres (bijective derivatives, framing/boundary disjointness, disc–sphere and
  sphere–sphere transversality, no triple point with a sphere sheet). `SwarmW04EGenFamily.step`: one
  library push-off keeps the invariant and returns the intersection bijections.
  `swarmW04EThinSphere`.
- **04E3** (tube chain, 610 lines). `SwarmW04ETubeData` (36 general-position fields).
  `swarmW04E_tube_chain` tubes all `n` hits one after the other. Result:
  - a disc on the same boundary whose core misses EVERY `F'` core;
  - bijective derivative; finitely many double points, all interior;
  - core inside `D₀ ∪ int F_{i p} ∪ g p`; thickening inside `D₀ ∪ F_{i p} ∪ g p`.
- **04E4** (240 lines).
  - **`swarmW04E_whitney_of_tubeData`**: tube data ⇒ `W : CInfFramedDisc b_W` at the exact
    `whitney k` type (obstacle `stage3WhitneyObstacle P A.F`). `W` keeps the bijective derivative and
    the double-point fields, and its thickening lies in `D₀ ∪ ⋃ (F_{i p} ∪ g p)`.
  - `swarmW04E_exists_pushoffs_fin`: the push-off iteration that also tracks finiteness of every
    push-off self-intersection and every intersection with originals and other push-offs (fields
    `g_self_fin`, `g_g_fin`).
- **04E5** (546 lines).
  - `SwarmW04EDiscGP A D₀`: the general-position bundle of the Whitney disc alone (13 fields).
  - **`swarmW04E_exists_tubeData`**: Casson data + `SwarmW04EDiscGP` ⇒ all 36 fields of
    `SwarmW04ETubeData`. Ingredients:
    - the relevant finite index set (local finiteness);
    - dual spheres thinned off the Whitney boundary;
    - the initial general-position family; triple points are excluded by Casson's `no_triple` plus the
      bundle (`swarmW04E_triple_aux`);
    - push-offs, with the unique hit point from `diag`/`diag_unique` through the engine's
      bijections.
  - **`swarmW04E_whitney_of_discGP`**: end to end, `SwarmW04EDiscGP A D₀` ⇒ the exact `whitney k`
    disc with `bij_fderiv`, `dp_open`, `finite_dp`, and a thickening inside `D₀` plus finitely many
    Casson discs and duals, each of which meets `D₀`.

### 0000.3 What is still missing for `whitney k` (honest list)

*(11:40Z list. Superseded: every item was compiled later. 04E6/04E7 (§0000.6) supply the bundle; 04E8 (§0000.7) supplies `dp_avoid`; 04E9 supplies `whitney_small`/`whitney_lf`.)*

`SwarmW04EDiscGP A D₀` for the actual disc `D₀` of `SwarmW04BCleanFamily.exists_reparam` (re-typed
to obstacle `K`). Field by field:
- `bij`, `dp_fin`, `dp_open`, `bdy_avoid`, `b_avoid_F`, `hitF_fin`: available from 04D (re-typing
  and set conversions only).
- `hitF_tr`: 04D gives `IsManifoldTransverseAt` for `wCore` at `lensInnerMap ε (κ x)`. It must be
  transported through the reparametrisation `x ↦ lensInnerMap ε (κ x)` (chain rule; derivative
  bijective). Not done.
- `hitG_fin`, `hitG_tr`, `b_avoid_G`: need A4's builder to be called with the `G'` cores added to its
  transversality probes `surf`, and 04D's level choice to avoid the `G'` hits too. A4's builder
  accepts this (`exists_oriented_framedWhitneyDisc_on_disc_strips_A4`, argument `surf`); Module 04
  passed only the `F'` cores. Not done.
- `avoid_dp`: needs A4's builder called with `P_pts` = the finitely many Casson double points in the
  compact envelope. The builder accepts `P_pts` (Module 04 passed `∅`). Not done.
- **`dp_avoid`** (the double points of `D₀` miss the `F'` and `G'` cores): **no library lemma
  gives this.** A4's genericity is relative to probes fixed in advance, and the double points of `W`
  depend on `W`. The condition is necessary for this tubing route: if two sheets of `D₀` cross on
  `F'_i`, the tube around the arc starting there meets the second sheet in a circle. It needs a
  local perturbation lemma (push one sheet near each such double point off `F'`, keeping regularity
  and finiteness). Estimate: 400–900 lines, comparable to the sphere push-off engine.

Also still open for the obligation: `whitney_small` and `whitney_lf`. These are bookkeeping from the
range bound of `swarmW04E_whitney_of_discGP`, but the radius budget must be checked: `D₀` is
`stage4PieceRadius_A3`-small, and the added Casson pieces are `p1aPreparedCassonRadius`-small.
Also open: `outerCollar`, `pair_in_collar`, `b_W_K`, `b_W_pw`, and Module 04F as a whole. 06B was not
attempted (06C, by another worker, reports the smoothing homeomorphism; not checked by me).

### 0000.4 Progress (percentages, basis stated)

- Frontier #2 v4: **0%**, 0 of 1 residuals closed. Unchanged.
- Whitney/collar fields of `Stage3CleanDualOutput` (15): unconditional at the exact type: `b_W`
  (1 of 15, unchanged). `whitney`, `whitney_bij_fderiv`, `whitney_dp_open`, `whitney_finite_dp` are
  now **conditional on `SwarmW04EDiscGP`** (one named hypothesis instead of the whole tubing). Not
  counted as closed.
- Size basis for the Whitney-obligation line:
  - compiled: 5,233 lines (rounds 1–3) + 2,525 lines (04E1–04E5) = 7,758;
  - remaining, my estimate:
    - `SwarmW04EDiscGP` from A4 without `dp_avoid` (builder re-call with probes, level choice,
      transversality transport): 500–900;
    - `dp_avoid` perturbation lemma: 400–900;
    - smallness/local finiteness bookkeeping: 150–300;
    - outer collar with `pair_in_collar`: 800–1,500;
    - `b_W_K`/`pw`/`lf`: 200–400;
    - smoothing homeomorphism for the collar: 0–1,000 (depends on whether 06C applies; not checked);
    - total about 2,050–5,000.
    The round-3 estimate for the tubing (2,000–3,500) is retired: the library route replaced it.
  - So the obligation line is about **61–79%** done by size (7,758 of 9,800–12,800). This is a
    re-basing (new route, new estimate), not only progress. Recomputed on the same basis, the
    round-3 figure would be 5,233 of 7,300–10,200, i.e. 51–72% (it was reported as 42–57% on the old
    estimate).
- Whole-theorem ruler: unchanged by this session.

### 0000.5 Next steps, in order

*(11:40Z plan; items 1–2 were done in 04E6–04E8. See §0000.9 for the current list.)*

1. 04E6: A4 family with `G'` cores in `surf` and Casson double points in `P_pts`; 04D's
   reparametrisation with the level avoiding `F'` and `G'` hits; transport of transversality;
   ⇒ every field of `SwarmW04EDiscGP` except `dp_avoid`.
2. `dp_avoid`: local normal push-off of one sheet near each bad double point (the 04E1 thinning
   mechanism plus a bump-supported shift `(x, w) ↦ (x, φ(x) v + σ(x) w)`), with re-proved
   transversality and finiteness.
3. `whitney_small`/`whitney_lf`; then 04F (outer collar, `pair_in_collar`, wiring into
   `swarmW02_stage3_of_obligation`).

### 0000.6 Update 12:05Z — modules 04E6, 04E7: the bundle for the actual A4 discs

| Module (`…SwarmWhitney…`) | Lines | sha256 (first 16) | `.olean` (local) |
| --- | --- | --- | --- |
| `04E6_GPFamily4D.lean` | 442 | `ccc3c0ba1d3be4cb` | 19:49 |
| `04E7_ReparamDiscGP4D.lean` | 324 | `ee1023f1d418f9d0` | 19:54 |

Builds: single-target `lake build`, `Build completed successfully`, no warning or error from these
modules (`/tmp/swarmW-probe/build-04E6.log`, `build-04E7.log`). Gate over 04E7 + 05 + 06
(`/tmp/swarmW-probe/gate-04E7.log`):
- 194 project modules, 31,556 constants, closure 100,138;
- `PROJECT_AXIOM_DECLS 0`, `DECLS_USING_SORRYAX 0`;
- `AXIOMS_REACHED #[propext, Quot.sound, Classical.choice]`.

- **04E6** — `SwarmW04EGPFamily A` (extends 04B's `SwarmW04BCleanFamily A`), produced
  unconditionally by **`swarmW04E_exists_GPFamily`**. A4's per-pair builder is called again with
  extra probes:
  - `surf` = the `F'` core and the two hemisphere maps of the `G'` core (`swarmW04EGPlus/GMinus`), for
    every index whose thickening meets the compact envelope;
  - `P_pts` = the Casson double points over that finite index set (`swarmW04E_cassonDP_finite`).

  New fields: `G_transverse` (for every local map `sphereLocalCoreMap4D (A.G i) s`), `G_finite`,
  `avoid_dp`. The clean collars are 04B's, unchanged.
- **04E7** — `SwarmW04EGPFamily.exists_discGP`: 04D's reparametrisation, with the level `κ` now
  avoiding the `F'` AND `G'` hits. Re-typed to obstacle `K`, it satisfies every field of
  `SwarmW04EDiscGP` (transversality transported through `x ↦ lensInnerMap ε (κ x)` by
  `swarmW04E_tr_transport`), with `dp_avoid` ⇐ `SwarmW04EDPAvoidAt F k`.
  **`SwarmW04EGPFamily.exists_whitney`** then gives the exact `whitney k` disc, with:
  - its boundary core `x ↦ W.wCore (L (κ x))`;
  - its thickening inside A4's carrier ∪ finitely many Casson thickenings that meet the carrier.

What remains for `whitney k`: `SwarmW04EDPAvoidAt F k`. Planned as 04E8: push one sheet at a time off
the finite set `D₀ ∩ (F' ∪ G')`. Library tools: `normalShearDisc` (same boundary, framing range
inside the old one), `radialBump2D`, `exists_small_normal_shift_transverse_and_avoiding` (generic
small normal shift: transverse to finitely many surfaces, avoids a finite point set), and the
c⁰-avoidance lemma. Induction on the number of bad double-point pairs.

Size basis update: compiled 7,758 + 766 = 8,524 lines. Remaining estimate: `dp_avoid` 600–1,000;
smallness/lf 150–300; outer collar 800–1,500; `b_W_K`/`pw`/`lf` 200–400; smoothing homeomorphism
0–1,000. Total 1,750–4,200 ⇒ obligation line about **67–83%** by size (same basis as §0000.4).
Frontier #2 v4: still 0 of 1.

### 0000.7 Update 12:20Z — modules 04E8, 04E9, 04F; the outer-collar obstruction

| Module (`…SwarmWhitney…`) | Lines | sha256 (first 16) | `.olean` (local) |
| --- | --- | --- | --- |
| `04E7_ReparamDiscGP4D.lean` (rebuilt: also exports `SwarmW04EDiscGP0`) | 360 | `a22b9d79aedd2305` | 20:05 |
| `04E8_DPAvoidPush4D.lean` | 728 | `57a0a46fd938eea8` | 20:11 |
| `04E9_WhitneyFamily4D.lean` | 168 | `0eedd338b076fef5` | 20:15 |
| `04F_OuterCollarAndStage34D.lean` | 148 | `003c698e0269d563` | 20:18 |

The 04E7 rebuild added `SwarmW04EDiscGP0` (the bundle without `dp_avoid`) and `SwarmW04EDiscGP0.toGP`.
`exists_discGP` now also returns `SwarmW04EDiscGP0 A D₀` and `Disjoint (range D₀.framing) (⋃ ∂)`
unconditionally. Only my 04E8 imports it.

Builds: single-target `lake build`, `Build completed successfully`, no warning or error from these
modules (`/tmp/swarmW-probe/build-04E7b.log`, `build-04E8.log`, `build-04E9.log`, `build-04F.log`).
Word grep: no `sorry`/`admit`/`axiom`/`instance` in 04E1–04E9 or 04F. Gate over 04F + 05 + 06
(`/tmp/swarmW-probe/gate-04F.log`):
- 197 project modules, 31,618 constants, closure 100,216;
- `PROJECT_AXIOM_DECLS 0`, `DECLS_USING_SORRYAX 0`;
- `AXIOMS_REACHED #[propext, Quot.sound, Classical.choice]`.

Unchanged `.olean` timestamps (local): 01 16:24, 02 16:25, 03 16:25, 04 17:08, 05 17:00, 06 17:16,
04B 17:36, 04C 17:53, 04D 18:09.

- **04E8 — `dp_avoid`.** `swarmW04E_dp_step` pushes the sheet near one bad double point:
  - `D' = normalShearDisc D (ψ • c)`, with a radial bump `ψ` and a shift `c` from the library's
    `exists_small_normal_shift_transverse_and_avoiding`;
  - the pushed patch is transverse to `D`'s own core and to the nearby `F'` cores and `G'`
    hemisphere maps;
  - the patch avoids the finitely many points of `D ∩ (F' ∪ G')` and the nearby Casson double points;
  - on the transition annulus, c⁰-smallness (`swarmW04E_c0_avoid`) keeps it off `F' ∪ G'`, off the far
    part of `D` and off the Casson double points;
  - `disc_uniform_local_inj` excludes near-diagonal double points.

  Result: same framed boundary, thickening inside the old one, `SwarmW04EDiscGP0` kept, bad pairs a
  strict subset. `swarmW04E_exists_dpAvoid` inducts on the number of bad pairs.
  **`SwarmW04EGPFamily.exists_whitney_unconditional`** removes the hypothesis `SwarmW04EDPAvoidAt` of
  04E7.
- **04E9.**
  - `swarmW04E_small_of_range`: the radius budget, i.e. A4 carrier (`p1aPreparedDiscWhitneyRadius`) +
    Casson pieces (`p1aPreparedCassonRadius`) ⇒ `stage4PieceRadius_A3`, by two
    `hasControlDiameter_star_union`;
  - **`SwarmW04EGPFamily.exists_whitneyFamily`**: the whole family with `whitney_small` and
    `whitney_lf` (`stage3_locallyFinite_anchored_carriers`, anchored on A4's carriers through the
    boundary circle);
  - level window `κ k ∈ (1/4, 1/2)`; boundary formula `x ↦ W.wCore (lensInnerMap ε (κ x))`.
- **04F — reduction only.**
  - `SwarmW04FCollarData F b_W` = `b_W_pw`, `b_W_K`, `outerCollar`, `pair_in_collar`, `collar_in_N`;
  - `SwarmW04EGPFamily.whitneyData_of_collar` builds `SwarmW02WhitneyDiscData`; the four bookkeeping
    fields come from Module 04's `swarmW04_collar_bookkeeping`;
  - `swarmW04F_stage3_of_collar` / **`swarmW04F_stage3_of_exists_collar`** give
    `Stage3CleanDualOutput` with the cores of `A`.

**Why the outer collar is not built (the obstruction, precisely).** `OuterWhitneyCollar4D (b_W k) (b_W_K k)`
is an EMBEDDING of `{1/4 ≤ ‖u‖ ≤ 1} × D²`. It must agree with `b_W k` on the seam `‖u‖ = 1/2` and
with a framed Whitney circle `b_W_K k` (obstacle `K`) on `‖u‖ = 1`. With the seam at level `κ` of A4's
inner disc, the collar must embed the thickened band of A4's Whitney disc from level about `κ/2` out
to the lens boundary. Neither A4's family record nor modules 04–04E rule out:
1. double points of `W.wCore` in that band. They are finite and interior (`core_finite_dp`,
   `core_dp_int`), but they can lie anywhere in the generic region `lensInnerMap ε '' ball(1 - ε²/8)`,
   including outside the inner disc `… closedBall(1 - ε²/4)` where 04D's level lives;
2. intersections of the band with the `F'` cores outside the inner disc. A4's probes act only on the
   inner disc. In the collar region `W = Φ_col ∘ collarTwistMap m`, and the twist adds `|m|` points on
   the second sheet (Module 04's note);
3. intersections between the bands, or between the seams, of different pairs (`b_W_pw`,
   `outerCollar_pw`). The A4 carriers are not tied to the pairwise disjoint `N k`; only `Φ_col`'s
   image is.

Workable route (not compiled):
- (a) Extend A4's probes to the whole generic region, or run 04E's generic normal shift on the band.
  Only `Ψ_W` near the Whitney circle must stay equal to `Φ_col ∘ twist`.
- (b) Put the seam in 04B's clean-collar region, where `W = Φ_col ∘ twist`. There:
  - `Φ_col` is injective with image in `interior (N k)`, which gives the embedding, `b_W_pw`,
    `collar_in_N` and the bookkeeping;
  - 04B's model obstacle gives the exact `F'` intersections, so the `|m|` twist points become
    additional tube data for 04E.
- (c) Match the seam exactly with the tubed disc's framing on the attaching region. This needs 04D's
  explicit `extMap` on the attaching region (not exported today).
- (d) `pair_in_collar` from Module 02's `swarmW02_pair_in_collar_of_parabCorner`.

Estimate 1,200–2,500 lines. This is raised from the 800–1,500 of §0000.4, because items 1–3 were
identified only now.

### 0000.8 Progress (percentages, basis stated)

- Frontier #2 v4 (`P1AWhitneyCompletionHyp_v4`): **0%**, 0 of 1. Unchanged.
- The 15 Whitney/collar fields of `SwarmW02WhitneyDiscData`, unconditional at the exact type:
  **7 of 15 = 47%** (was 1 of 15 = 7% at 10:15Z). The 4 bookkeeping fields are reduced to
  `collar_in_N`; not counted.
- Size basis for the Whitney-obligation line (re-based: the collar estimate is raised):
  - compiled: rounds 1–3 = 5,233 lines; round 4 (04E1–04E9, 04F) = 4,371 lines; total 9,604;
  - remaining: outer collar 1,200–2,500; collar smoothing homeomorphism 0–1,000 (06C by another worker
    claims it; not checked by me); total 1,200–3,500;
  - **73–89%** by size (9,604 of 10,804–13,104).
  - The same basis applied to earlier points (each with the work then remaining, including the parts
    since compiled): 10:15Z 5,233 of about 11,000–13,000 ⇒ 40–48%; 11:40Z 7,758 ⇒ 59–72%;
    12:05Z 8,524 ⇒ 65–79%; 12:20Z 9,604 ⇒ 73–89%. The §0000.4 figures (61–79%, 67–83%) used the
    lower collar estimate. Same work, re-based.
- Whole-theorem ruler: unchanged by this session (the frontier count did not change).

### 0000.9 Next steps, in order

1. Collar route (a)–(d) above: genericity of A4's disc on the band; seam in 04B's clean-collar
   region; `|m|` twist points as extra tube data; exact seam matching (export 04D's attaching-region
   formula); `pair_in_collar`.
2. Then `swarmW04F_stage3_of_exists_collar` closes `Stage3CleanDualOutput` for the actual family, and
   `SwarmW02WhitneyDiscObligation` follows (`D := F.D`).
3. Separately for the piece: corner `SmoothChart4D` → `swarmW05_body_hit_of_quarterNormalForm`;
   Module 07 (meridians), using `swarmW04C_exists_preparedFramedPipeReplacement`.

## 000. Update 10:15Z — round 3: modules 04B, 04C, 04D

Resume check: the server restarted at 17:37 local (09:37Z). Module 04B had been compiled at 17:36 local
by the previous run of this session (probe runs `/tmp/swarmW-probe/runs/008–016`, then `lake build`).
I re-checked it:
- the source equals the last probe file byte for byte;
- the build log has no warning or error for 04B (its only `⚠` lines are replays of upstream
  `DiffTop` modules);
- a word-level grep finds no `sorry`, `admit`, `axiom` or `instance`.

Its `.olean` was not rebuilt. None of 01–06 or 04B was modified; their `.olean` timestamps are
unchanged (01 16:24, 02 16:25, 03 16:25, 04 17:08, 05 17:00, 06 17:16, 04B 17:36 local).

Build: one target at a time,
`PATH=$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH lake build Poincare4DModern.Core.<Module>`.
Both new builds end with `Build completed successfully`. Their only messages of their own are
`#print axioms` infos; 0 warnings, 0 errors. Logs: `/tmp/swarmW-probe/build-04C.log`, `build-04D.log`.

Gate: `coord_lead/tools/gate.sh` over 04D + 05 + 06 (closure includes 01–04, 04B, 04C):
- 187 project modules, 31,292 constants, closure 99,874;
- `PROJECT_AXIOM_DECLS 0`, `DECLS_USING_SORRYAX 0`;
- `AXIOMS_REACHED #[propext, Quot.sound, Classical.choice]`, `NONSTANDARD_AXIOMS #[]`.

An earlier gate over 04C + 05 + 06 gave 186 modules and 31,210 constants, also clean.

`#print axioms` gives `[propext, Classical.choice, Quot.sound]` for every export listed below.
Development probes (`/tmp/swarmW-probe/runs/017–035`, plain `lean`) are not evidence.

| Module (`Poincare4DModern/Core/…`) | Lines | sha256 (first 16) | `.olean` |
| --- | --- | --- | --- |
| `BKKPR15_16Stage4_SwarmWhitney04B_CleanArcCollar4D.lean` | 912 | `80bacfcedd781dca` | 17:36 local |
| `BKKPR15_16Stage4_SwarmWhitney04C_IteratedTubing4D.lean` | 1114 | `1a28435e1c598894` | 17:53 local |
| `BKKPR15_16Stage4_SwarmWhitney04D_SmoothHandleReparam4D.lean` | 857 | `543e002aab488654` | 18:09 local |

### 000.1 Module 04B — clean collar along the Whitney arcs (unconditional)

Item 1 of §00.2. A4's neighbourhoods `N k` avoid `K ∪ ∂ ∪ G'`, but not the other `F'` sheets.
- `swarmW04B_window_partner`: a double point with one preimage in a strip window of pair `k` is a
  corner of pair `k` (`covers`, `stripMap_same`, `stripSep`).
- `swarmW04B_exists_cleanCollar`: there are `c ≤ ρ/16` and `ρ' ≤ ρ` such that, on the
  `ρ'`-thickening of the lens boundary, `Φ_col z ∈ stage3WhitneyObstacle P A.F ↔
  z ∈ swarmW04BModelObstacle c`. This is the explicit Euclidean model obstacle `Z` asked for. The model
  sheet points lie on the correct `F'` cores.
- `SwarmW04BCleanFamily` / `swarmW04B_exists_cleanFamily`: A4's whole family at the piece radii with
  clean collars for every pair.
- `SwarmW04BCleanFamily.whitney_collar_clean`: the same statement for A4's twisted disc `Ψ_W` near
  the Whitney circle. Where `|z₁| ≥ 1/4` (both corner regions), `Ψ_W = Φ_col`.
- `swarmW04BCornerStraighten` / `…Unstraighten` and `SwarmW04BCleanFamily.corner_normalForm`: real
  quarter-plane geometry at both corners of every pair. Near `0`, the obstacle is exactly
  `PlaneA ∪ PlaneB` and the model lens is exactly `ModelWhitneyQuarter`.

Not done in 04B:
- packaging `Φ_col ∘ unstraighten` as a `SmoothChart4D` (needs the inverse function theorem for
  `Φ_col`), so `swarmW05_body_hit_of_quarterNormalForm` is not yet applied;
- the band between A4's inner disc and the `ρ'`-thickening of the lens boundary is not analysed
  against `F'`.

### 000.2 Module 04C — simultaneous multi-point tubing engine (unconditional engine)

Two defects of the library primitive `smooth_tube_cinfFramedDisc_into_dual_sphere` are fixed.
1. Its output is existential, with extension `D.extMap ∘ (id × wSq)`. A second tubing datum must
   match `D'.extMap (x, w)` for every `w`, and the squash breaks that, so it cannot be iterated.
2. It assumes `hTube_loc_inj`, which no library lemma supplies.

Fixes:
- **`swarmW04C_tube_locInj`**: `hTube_loc_inj` holds for every tube width
  `η ≤ swarmW04CEtaTube` (inverse function theorem from `exists_eta_modelFramedTube4D_bijective`).
- **`swarmW04CMultiTube T hdisj hη : CInfFramedDisc b`**: tubes at finitely many points at once.
  All tubing data `T j : SmoothPipeTubingData D (g j)` refer to the same disc `D`, so no iteration is
  needed. Requirements: pairwise disjoint closed parameter balls (`SwarmW04CBallsDisjoint`) and thin
  tubes. Smoothness (`swarmW04C_contMDiff_multi`) and local injectivity (`swarmW04C_multi_locInj`)
  are local: near ball `j` the map is the single tubing `j`, away from all balls it is `D`.
- Exact formulas:
  - `…_framing_outside`: framing unchanged off the balls;
  - `…_extMap_outside_handle`: `extMap` unchanged off the balls for `‖w‖ ≤ 1`, and equal to
    `D.extMap ∘ (id × swarmW04CSq)` in general;
  - `…_framing_tube` (closed annulus) and `…_framing_dual` (inner disc);
  - `…_range_subset`.
- **`swarmW04CMultiTube_disjoint`**: the WHOLE thickened tubed disc misses a set `F` (meant:
  `⋃ F'_i.core`) when three conditions hold:
  1. the old disc misses `F` off the balls;
  2. every pipe chart is clean (`F` meets its radius-2 ball only on `PlaneA`);
  3. the used parts of the dual spheres miss `F`.

  The key model fact is `swarmW04C_tube_not_mem_planeA`: every normal offset of the model tube, not
  only its core, misses `PlaneA`.
- `swarmW04CReobstacle`: same boundary map, larger obstacle. A disc tubed for `K ∪ ⋃ ∂` (which the
  `G'` push-offs avoid) becomes a disc for the full `stage3WhitneyObstacle`.
- **Bonus**: `swarmW04C_exists_preparedFramedPipeReplacement` is an unconditional producer of the
  Prop `PreparedFramedPipeReplacement D D' g` (used by the meridian fields of
  `P1APreparedStage3Output_piece`, i.e. Module 07) from any thin `SmoothPipeTubingData`.

Not done in 04C: producing `SmoothPipeTubingData` for the actual hits. It needs:
- a pipe chart along an arc in `F'_i` in which `F'_i` is exactly `PlaneA`;
- the Whitney disc exactly in linear normal form on the outer annulus of its ball;
- the `G'_i` push-off exactly in inverted form.

The derivative and double-point fields after tubing are also not re-proved.

### 000.3 Module 04D — lens → `StandardHandle` reparametrisation (unconditional for the inner disc)

Item 3 of §00.2, first half.
- `swarmW04D_exists_reparam`: for any A4 Whitney disc `W`, any level interval `(κ₁, κ₂) ⊂ (0, 1)`,
  and any closed `Z` that A4's core meets only finitely often below `κ₂`, there are:
  - a level `κ`;
  - a framed boundary `b` (obstacle `K_fill`) whose image misses `Z`;
  - a genuine `CInfFramedDisc b` with globally smooth `extMap`.

  It satisfies `core x = W.wCore (lensInnerMap ε (κ x))`, `δ_W`-smallness, `whitney_bij_fderiv`,
  `whitney_dp_open` and `whitney_finite_dp`. Construction:
  - a tight squash `swarmW04DSqR` (identity on `‖x‖ ≤ a`, `a > 1`) keeps `κ x` in the unit disc;
  - `κ` avoids the finitely many double-point levels (`core_finite_dp`) and `Z`-hit levels;
  - injectivity on a thickening of the boundary circle (`exists_open_nhds_injOn_of_compact_immersion`)
    gives an embedded framed boundary.
- **`SwarmW04BCleanFamily.exists_reparam`** (the actual Casson family at piece radii), for every
  Whitney pair `k`:
  - `b_W : FramedDiskBoundary M (stage3WhitneyObstacle P A.F)`, i.e. the `b_W k` field at its exact
    type;
  - `D : CInfFramedDisc` on the same map, `stage4PieceRadius_A3`-small, with the three regularity
    fields;
  - `D.core` transverse to every `F'` core (Module 04's `inner_transverse`);
  - **finitely many `F'` hits**. These are exactly the inputs of 04C's tubing.

Not done in 04D:
- `whitney k` itself. `D`'s thickening still meets the `F'` cores at those finitely many points;
  removing them is `swarmW04CMultiTube` + `swarmW04CReobstacle`, which wait on `SmoothPipeTubingData`.
- `outerCollar` / `pair_in_collar` / `b_W_K`: an `OuterWhitneyCollar4D` from the level-`κ` circle
  to the lens boundary. A4's core may have double points in the band above level `κ`. They are
  inside A4's inner disc, so choosing `κ₂` near `1 - ε²/4` is necessary but not shown sufficient.
- `b_W_pw`, `whitney_lf` (A4's images are not tied to `N k` in the family record).
- `SwarmW06SmoothingHomeo` for the collar's model obstacle.

**Why 04D does not use a degenerate filler (audit, not a falsity claim).** The obligation's collar
only has to avoid `K`, not `F'`. So a thin "racetrack" collar along a Whitney arc, with a tiny pushed-off
disc as `whitney k`, could plausibly inhabit `SwarmW02WhitneyDiscObligation` without any tubing. Such a
producer would close the obligation, but it is useless for `P1AWhitneyCompletionHyp_piece`
(`body_transverse`, `body_hit`, `inner_match` need the real Whitney disc). The frontier residual is
`P1AWhitneyCompletionHyp_piece`, not the obligation, so 04D builds the real disc.

### 000.4 Progress (percentages, basis stated)

- Frontier #2 v4: **0%**, 0 of 1 residuals closed. Unchanged.
- The 15 Whitney/collar fields of `Stage3CleanDualOutput`:
  - unconditional at the exact type: `b_W` (per pair; `b_W_pw` still open), so 1 of 15;
  - `whitney_small`, `whitney_bij_fderiv`, `whitney_dp_open`, `whitney_finite_dp` hold for the
    pre-tubing disc. After tubing they must be re-proved, so they are not counted;
  - 4 collar bookkeeping fields follow from "collar ⊆ `N k`" (unchanged);
  - open: `whitney` (obstacle avoidance), `b_W_K`, `outerCollar`, `pair_in_collar`, `b_W_pw`,
    `whitney_lf`.
- Size basis for the Whitney-obligation line:
  - compiled: 5,233 lines in modules 01–06, 04B, 04C, 04D;
  - remaining, my estimate:
    - `SmoothPipeTubingData` (arc choice in `F'_i`, tubular chart along the arc, normal form of the
      disc and of the `G'` push-off): 2,000–3,500 lines;
    - re-proving the derivative and double-point fields after tubing: 400–800;
    - outer collar homeomorphism with `pair_in_collar`: 800–1,500;
    - bookkeeping (`b_W_K`, `pw`, `lf`): 200–400;
    - `SwarmW06SmoothingHomeo` for the collar: 500–1,000;
    - total about 3,900–7,200.
  - So the obligation line is about **42–57%** done by size. That is not the frontier: the piece's
    other fields (Clifford assembly, meridians = Module 07, `body_hit`) come after it.
- Whole-theorem ruler: unchanged by this session.

### 000.5 Next steps, in order

1. `SmoothPipeTubingData` for the hits of `SwarmW04BCleanFamily.exists_reparam`'s disc. The plan:
   - straight segment in `F'_i`'s parameter disc from the hit to the `G'_i` hit (avoiding the
     finitely many bad parameters);
   - tubular chart from `F'_i`'s own framing (`openPartialHomeomorph_of_injOn_bijective_fderiv`);
   - bi-sheet chart at the hit: disc and `F'_i` as coordinate planes;
   - framing interpolation along a rotation path, not a straight line (orientation sign!).
2. Re-prove `whitney_bij_fderiv` / `dp_open` / `finite_dp` for `swarmW04CMultiTube`.
3. Outer collar from the level-`κ` circle to the lens boundary, then `SwarmW06SmoothingHomeo` for its
   obstacle.
4. Corner `SmoothChart4D` from 04B's normal form → `swarmW05_body_hit_of_quarterNormalForm`; then
   Module 07 (meridians, using `swarmW04C_exists_preparedFramedPipeReplacement`).

## 00. Update 09:20Z — round 2: modules 04, 05, 06

Resume check: the previous run stopped at 16:43 local. No partial `SwarmWhitney04*` file existed, so the
work restarted cleanly.

Build: one target at a time,
`PATH=$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH lake build Poincare4DModern.Core.<Module>`.
Each build ends with `Build completed successfully`. Each module has 0 warnings and 0 errors of its
own. (The build log also replays a linter warning from the upstream file
`BKKPR15_16Stage4PiecePrepared4D.lean:158`; that file is not mine.) The three files contain no `sorry`,
`admit`, `axiom` or `instance` (word-level grep, comments included).

Gate: `coord_lead/tools/gate.sh` over modules 04+05+06 (their closure includes 01–03):
- 184 project modules, 31,018 constants, closure 99,595;
- `PROJECT_AXIOM_DECLS 0`, `DECLS_USING_SORRYAX 0`;
- `AXIOMS_REACHED #[propext, Quot.sound, Classical.choice]`, `NONSTANDARD_AXIOMS #[]`.

`#print axioms` gives `[propext, Classical.choice, Quot.sound]` for every export listed below.

Development probes (`/tmp/swarmW-probe/runs/001–007`, plain `lean` with no `.olean`) are not evidence.
Only the `lake build` runs and the gate above are.

| Module (`Poincare4DModern/Core/…`) | Lines | sha256 (first 16) | `.olean` |
| --- | --- | --- | --- |
| `BKKPR15_16Stage4_SwarmWhitney04_Stage3WhitneyDiscs4D.lean` | 403 | `6c0dcebb9222a910` | 17:08 local |
| `BKKPR15_16Stage4_SwarmWhitney05_CleanCornerChart4D.lean` | 680 | `db881b2d888c637e` | 17:00 local |
| `BKKPR15_16Stage4_SwarmWhitney06_SmoothingHomeo4D.lean` | 195 | `72db614e0a4abe04` | 17:16 local |

### 00.1 Module 05 — clean corner chart and Clifford lift (unconditional)

The missing piece from §0.3 was the clean-chart clearance that `swarmLiftCliffordModel` needs. It is now
proved for **every `S : Stage3CleanDualOutput P δ_3`, every control radius and either corner**.

- `swarmW05_exists_cleanTransverseChart` (generic). Setup: two `C^∞` surfaces cross transversely at
  `p ∉ K`, and for every `ρ > 0` an obstacle is covered by
  (closed set missing `p`) ∪ `g₁ '' ball x₁ ρ` ∪ `g₂ '' ball x₂ ρ`. Conclusion: there is a
  `SmoothTransverseChart` whose scaled ball of radius `4` meets the obstacle only in
  `PlaneA ∪ PlaneB`, and both planes up to radius `4` lie in the sheets.
  - Proof: re-derives the straightening from `exists_euc4_smooth_transverse_straightening`. It keeps
    `ph`, shrinks the radius to `R' ≤ R` so the chart ball misses the closed remainder, and uses
    injectivity of `ph` together with `ph (z,0) = e₀ (g₁ (x₁+z))`.
  - `MaxSmoothTransverseChart` did not record this property, so a new derivation was needed.
- `swarmW05Rest`, `swarmW05Rest_closed`, `swarmW05_obstacle_subset`, `swarmW05_corner_not_mem_rest`: the
  Stage 3 remainder. It is closed by `FG'_lf` and compactness, and it misses the corner by `no_triple`.
- `swarmW05_exists_cleanCornerChart`, with the chosen form `swarmW05CleanCornerChart` and the facts
  `…_clean`, `…_planeA`, `…_planeB`, `…_obstacle_eq`:
  - the chart has the literal type of `P1APreparedStage3Output_piece.cornerChart`;
  - `…_obstacle_eq`: `scaledEmbed '' closedBall 0 4 ∩ stage3WhitneyObstacle P S.F' =
    scaledEmbed '' ((PlaneA ∪ PlaneB) ∩ closedBall 0 4)`.
- `swarmW05_tubNhd_disjoint_planes`, `swarmW05_body_disjoint_planes`, `swarmW05_puncture_disjoint_planes`:
  the model body and puncture lie in `cliffordTubularNhd 1`, which misses both planes.
- `swarmW05_body_clear`, `swarmW05_puncture_clear` (= `hObsBody`, `hObsPunc`), and
  **`swarmW05CliffordModel : SwarmLiftedCliffordModel (swarmW05CleanCornerChart S δ cornerSide k).chart _`**.
  This is `swarmLiftCliffordModel` instantiated at every corner with obstacle
  `stage3WhitneyObstacle P S.F'`, unconditionally.
- `swarmW05_body_hit_of_quarterNormalForm` is a **hypothesis form**. If a set `D` meets the scaled
  ball of radius `4` exactly in `scaledEmbed '' (ModelWhitneyQuarter ∩ closedBall 0 4)`, then
  `body.coreSurface ∩ D = {scaledEmbed (cliffordParam 1 (0,0))}`. This is the shape of the piece's
  `body_hit`.

Not done in Module 05:
- that the Whitney discs of `S` ARE in this quarter normal form. That depends on how they are built
  (Module 04's open part);
- assembling `SwarmLiftedCliffordModel` into the piece's `clifford`, `transverseSurface`
  (`EmbeddedCappedSurface4D`), `torusPuncture` … fields. Not attempted; the cap/meridian fields there
  need the tubed meridians.

### 00.2 Module 04 — general position of A4's Whitney discs with respect to `F'` (partial)

- `swarmW04_exists_A4_family_F_generic`. A4's whole Whitney family at the piece radii (same `D`,
  `N k`, collars and strip identities as `exists_stage3_disc_framedWhitney_family_A4`, plus
  smallness of `N k`). Two new conclusions:
  - every inner Whitney disc `lensInnerMap ε '' closedBall 0 (1 - ε²/4)` is **transverse to the core of
    every `A.F i`**;
  - **the set of intersection triples `(p, i, y)` is finite**.
  - Proof: a control-small carrier anchored in compact `N k` lies in the compact sublevel set
    `{r ≤ R_k}` (`swarmW04_subset_envelope`, proper `r`). Only finitely many `F'` framings meet that
    set (`FG_lf`), and their cores go to A4's per-index builder as `surf`. The other discs miss the
    carrier, so for them transversality is vacuous.
- `swarmW04_collar_bookkeeping`: if each outer collar lies in its `N k`, then `outerCollar_small`,
  `outerCollar_lf`, `outerCollar_pw` and `outerCollar_avoid_bdy` hold. Radius comparisons:
  `swarmW04_loopRadius_le_piece`, `swarmW04_discWhitneyRadius_le_piece`.
- Helpers: `swarmW04LensLift`, `swarmW04_contDiff_lensLift`, `swarmW04InnerDisc`,
  `swarmW04_inner_mem_lens`, `swarmW04_isCompact_innerDisc`, `swarmW04_wCore_contMDiffOn`.

**Not discharged:** `SwarmW02WhitneyDiscObligation`. What remains, in order:
1. **Collar-region general position.** A4's builder gives transversality only on the inner disc.
   - A4's `N k` avoid `K ∪ ∂ ∪ G'` but not the other `F'` sheets.
   - A4's boundary twist adds `|m|` intersection points with the second sheet in the collar.
   - Proving that the collar meets `F'` only in the two strip sheets needs a clean-collar argument
     along the Whitney arcs (like Module 05's, but along arcs). The strips contain no foreign double
     points (`stripSep` + `covers`), so this is plausible, but it is not compiled.
2. **Tubing.** Each of the finitely many points goes into a `G'_i` push-off. The only compiled
   primitive is `smooth_tube_cinfFramedDisc_into_dual_sphere`. It takes a ready-made
   `SmoothPipeTubingData` (one pipe chart in which the disc is already in exact linear normal form near
   the point AND the sphere is in the inverted-cap form), and its output fixes only `framing` off the
   ball, not `extMap`, so it cannot be iterated as stated. Needed:
   - pipe charts along arcs in `F'_i`;
   - a local normal-form isotopy of the disc;
   - a multi-point version.

   The Stage 3 library of Frontier #1 has no such engine (checked: its Whitney machinery is the mixed
   F–G "clean state" / triple-point pipeline).
3. **Reparametrisation.** Turn the lens disc and collar into `CInfFramedDisc` on `StandardHandle` plus
   `OuterWhitneyCollar4D`, with `whitney_bij_fderiv`, `whitney_dp_open` and `whitney_finite_dp`
   re-proved after tubing.

**Audit note (not a falsity claim).** `SwarmW02WhitneyDiscData` only loosely ties `whitney k` to the
pair `k`: only `pair_in_collar` and the collar seam connect them. So a degenerate filler far from the
corner might inhabit the obligation, but it would make the piece's `body_transverse`, `body_hit` and
`inner_match` unprovable. Any producer must keep the real Whitney geometry. The obligation is necessary
for the frontier, not sufficient.

### 00.3 Module 06 — smoothing homeomorphism: reduced to one Euclidean statement (NOT constructed)

New finding, sharper than §0.1. Boost's parabola box `boostParabBox` is cut out by
`R(x) = x₁² + |x₂|`, so its faces are **creased along `x₂ = 0`**, at the Whitney corners.
- A local diffeomorphism cannot carry the smooth faces of `outerCollarClosedHalf` onto creased faces.
- So for a smooth collar, `collarMap '' closedHalf = Φ '' boostParabBox` is impossible, and composing
  with Module 01's `swarmW01AnnulusToParab` does not help.
- Two things are creased, not one: the PL sheets AND the parabola box.

Exports:
- `SwarmW06SmoothingHomeo δ λ Z` (`Prop`): a self-homeomorphism of `boostAnnulusOpen δ` that preserves
  `boostAnnulusBox` and carries `boostAnnulusObstacle λ` exactly onto a model set `Z`.
  - `swarmW06SmoothingHomeo_refl`: trivial case `Z = PL obstacle` (shows non-vacuity, no smoothing).
  - `SwarmW06SmoothingHomeo.trans`: transport along box-preserving homeomorphisms.
- `swarmW06Excision_of_smoothCollar` and the literal field `swarmW06PieceExcision_of_smoothCollar`.
  They produce the `excision` field from four inputs:
  - (i) `E k` an open embedding on `boostAnnulusOpen (δ k)` agreeing with the collar on the closed
    half (for the piece: `collarExt_eq`, with `E := collarExt`);
  - (ii) a clean collar: `E k y ∈ obstacle ↔ y ∈ Z k`;
  - (iii) `SwarmW06SmoothingHomeo (δ k) (λ k) (Z k)`;
  - (iv) local finiteness, disjointness and smallness of the open images.
  `E k` may be `C^∞`; only `Ψ k = E k ∘ g k` is merely a homeomorphism.

**Not constructed:** the explicit `g` for a smooth `Z`. `Z` is the obstacle preimage of the actual
smooth collar, so it is fixed only once Module 04's collar is built. A canonical smooth model must
also match the order of the PL curves against the faces `‖u‖ = 1/2` and `‖u‖ = 1`. Boost's sheets
exit through `‖u‖ = 1` exactly where `λ s > 1`. Choosing `Z` before the collar would put an untested
constraint on Module 04.

### 00.4 Progress (percentages, basis stated)

- Frontier #2 v4: **0%**, 0 of 1 residuals closed. Unchanged.
- `Stage3CleanDualOutput` (40 fields): still 25 supplied from `A` + A4 + defaults, as in §0.4. Of the
  15 Whitney/collar fields:
  - 0 are unconditional;
  - 4 (the collar bookkeeping fields) now follow from "collar ⊆ `N k`"
    (`swarmW04_collar_bookkeeping`).
- `P1APreparedStage3Output_piece`:
  - `cornerChart` + `cornerSide` are unconditional AND clean (2 of 81);
  - the `SwarmLiftedCliffordModel` inputs of the Clause 1 / Clifford fields are now unconditional at
    every corner, but they are not assembled into the piece fields;
  - `excision` is reduced to (i)–(iv) of §00.3.
- Basis of my §4 estimate: of about 20 of 147 "conditional" fields, the clean-chart condition is gone.
  They still wait on the Whitney quarter normal form and the tubed meridians, so none of them is
  unconditional yet.
- Whole-theorem ruler: unchanged by this session.

### 00.5 Next steps, in order

1. Clean collar along the Whitney arcs (Module 05's method along the arcs), which closes the collar
   part of step 1 in §00.2.
2. Multi-point tubing engine: pipe charts along arcs in `F'_i`, a normal-form isotopy near each
   point, and an `extMap`-level output so the steps compose.
3. Lens → `StandardHandle` reparametrisation with the outer collar. Fix the collar's smooth model
   here, then prove `SwarmW06SmoothingHomeo` for that `Z`.
4. Whitney quarter normal form at the corner (then `swarmW05_body_hit_of_quarterNormalForm` gives
   `body_hit`), then meridian tubing (Module 07).

## 0. Update 08:30Z — compiled modules 01–03

Build command, single target each:
`PATH=$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH lake build Poincare4DModern.Core.<Module>`.
All three end with `Build completed successfully`. There is no `sorry`, no `admit`, no `axiom` and no
`instance` in the three files, and no warning from them.

Independent gate: `coord_lead/tools/gate.sh` over the three modules walked 30,240 project constants
(closure 98,813). Result: `PROJECT_AXIOM_DECLS 0`, `DECLS_USING_SORRYAX 0`, axioms reached
`[propext, Quot.sound, Classical.choice]`, `NONSTANDARD_AXIOMS #[]`.

| Module (`Poincare4DModern/Core/…`) | Lines | sha256 (first 16) | `.olean` |
| --- | --- | --- | --- |
| `BKKPR15_16Stage4_SwarmWhitney01_ParabolaExcision4D.lean` | 478 | `e4c95a3b9ddd2390` | 16:24:33 local |
| `BKKPR15_16Stage4_SwarmWhitney02_Stage3CleanDual4D.lean` | 336 | `814dd3466fb0e062` | 16:25:34 local |
| `BKKPR15_16Stage4_SwarmWhitney03_CornerChart4D.lean` | 258 | `34c8bb500c7c9818` | 16:25:37 local |

`#print axioms` in each file gives `[propext, Classical.choice, Quot.sound]` for every export listed below.

### 0.1 Module 01 — parabola-lens excision in the exact `excision` field shape

Found first: the Boost lane had already compiled the Hopf-linked parabola excision
(`p1aRelativeCollarExcision_of_parabCollarCharts_Boost`, `Core/BKKPR15_16Stage4_BoostRelativeExcision4D.lean`,
`.olean` 15:44 local). Module 01 does not duplicate it. It composes Boost's charts into the literal type
of `P1APreparedStage3Output_piece.excision`. There, `B k = (S.outerCollar k).collarMap '' outerCollarClosedHalf`,
which is a different set from Boost's `Φ_col k '' boostParabBox r₀`.

Exports:
- `swarmW01AnnulusToParab` (`boostAnnulusOpen δ ≃ₜ boostParabOpen r₀ δ`),
  `swarmW01AnnulusToParab_mem_box_iff`, `swarmW01AnnulusToParab_mem_sheets_iff` (annulus obstacle
  of slope `4/r₀` ↔ `range parabSheetF ∪ range parabSheetG`).
- `swarmW01_handleToEuc4_closedHalf`: `handleToEuc4 '' outerCollarClosedHalf = boostAnnulusBox`.
- Excision constructors:
  - `swarmW01Excision_of_annulusChartsSetEq` (core, set form);
  - `swarmW01_collarHalf_eq_of_pointwise`;
  - `swarmW01Excision_of_annulusCollarCharts`, `swarmW01Excision_of_parabCollarCharts` (pointwise forms).
- Literal field: `swarmW01PieceExcision_of_annulusChartsSetEq`, `swarmW01PieceExcision_of_annulusCollarCharts`,
  `swarmW01PieceExcision_of_parabCollarCharts`. Each returns
  `P1ARelativeCollarExcision (fun k => (S.outerCollar k).collarMap '' outerCollarClosedHalf) r η_fill
  (stage3WhitneyObstacle P S.F')`.
- Model facts:
  - `swarmW01_annulusObstacle_inner_free`: `{‖u‖ < 3/4}` misses the obstacle, so the inner seam
    `‖u‖ = 1/2` misses it;
  - `swarmW01_annulusSheets_cross_iff`: the only crossings are `u = (±3/4, 0)`, `v = 0`;
  - `swarmW01_annulusCorner_mem_box`, `swarmW01_parabCorner_mem_box`, `swarmW01_parabCorner_eq_sheets`.
- Radius hierarchy: `swarmW01_not_mem_parabOpen_of_far`, `swarmW01_disjoint_parabOpen_of_far`,
  `swarmW01_disjoint_image_parabOpen_of_far`. With `ρ_col = 4 r₀`, anything at distance `≥ ρ_col` from
  `parabLensBdry4D` misses the open collar, and also misses it through any chart injective on a common
  domain. This applies to pipe tubes with `r_pipe ≥ ρ_col` and to corner-chart pieces at scale
  `σ > r_pipe`. It is model-level only. The manifold-level σ-vs-collar comparison needs the corner chart and
  the collar chart in one coordinate system, which nobody provides yet.

**Design finding (new, matters for the producer).**
- The piece type demands a `C^∞` regular `collarExt` that agrees with `collarMap` on the whole annulus,
  closed half included (`collarExt_smooth`, `collarExt_regular`, `collarExt_eq`).
- Boost's model obstacle `boostAnnulusObstacle` / `boostFlatObstacle` has a crease
  (`max 0 (λ s)`) at the corners, and `boostD2Square` has corners.
- Hence a collar that agrees pointwise with a Boost-model chart on its closed half cannot be `C¹` there.
  This affects the pointwise constructors above and also Boost's own `Φ_col '' boostParabBox`
  (that box has edges, while the smooth image of `outerCollarClosedHalf` has only the codim-2 corner of
  annulus × disc).
- The set-form constructor `swarmW01Excision_of_annulusChartsSetEq` removes the conflict at the API
  level. It asks only `collarMap '' closedHalf = Ψ k '' boostAnnulusBox` with `Ψ k` a homeomorphism.
- The remaining model lemma (not built): for the actual smooth sheet germs at a Whitney corner, a
  homeomorphism of `boostAnnulusOpen δ` that preserves `boostAnnulusBox` setwise and carries the PL
  obstacle onto the smooth sheets.

### 0.2 Module 02 — `Stage3CleanDualOutput` from `A`

Field count correction: `Stage3CleanDualOutput` has 39 named fields plus the index type `κ`, so 40.
§1 below said 39 and did not count `κ`.

The 40 fields by source:
- **18 from `A`** (`F' := A.F`, `G' := A.G`, smallness by radius monotonicity, transversality by
  `Stage3CassonGeometricData.geom_dual_transverse`).
- **3 from A4's compiled pairing** (`κ`, `whitneyPair`, `whitneyPair_covers`; `swarmW02_pairCovers_of_A4`).
- **4 moving-patch fields** with an empty default (`SwarmW02MovingData.empty`). Whether the empty patch is
  compatible with the later `OuterCollarMatchesTwistedModel` field is NOT decided.
- **15 Whitney disc and outer collar fields**: `SwarmW02WhitneyDiscData`. **No producer exists.**

Exports:
- `swarmW02CleanDualOutput`, `swarmW02CleanDualOutput_F'` / `_G'` (both `rfl`).
- `swarmW02_exists_cleanDualOutput_of_A4`.
- `swarmW02_exists_cleanDualOutput_of_noDoublePoint`: **unconditional** when the discs of `A` have no
  double points (`κ` empty).
- `swarmW02_cassonRadius_le_piece`, `swarmW02_A4_pairing_exists`.
- `SwarmW02WhitneyDiscObligation` (a `Prop`) and
  `swarmW02_stage3_of_obligation : SwarmW02WhitneyDiscObligation → ∀ η_fill P A, ∃ S, cores of S = cores of A`.
- `swarmW02_pair_in_collar_of_parabCorner`: links Module 01 to `whitneyPair_in_collar`.

So Module 02 **reduces** the global Stage 3 producer to `SwarmW02WhitneyDiscObligation`. It does **not**
discharge that obligation.
- What the obligation needs: Whitney discs whose whole framing (`CInfFramedDisc (b_W k)` with
  `b_W k : FramedDiskBoundary M (stage3WhitneyObstacle P F')`) avoids every `F'` core, together with
  outer collars.
- From A4's `FramedWhitneyDiscOnCollar4D` (which avoids only `K ∪ ⋃ bdy`) the missing steps are:
  1. reparametrise the lens disc to `D² × D²` as a `CInfFramedDisc`;
  2. put `W` in general position with respect to `F'`;
  3. tube each `W ∩ F'_i` point into a parallel push-off of `G'_i` along an arc in `F'_i`. A push-off of
     `G'_i` meets `F'` only at its single point on `F'_i`, because `geom_dual_off_diag` and
     `geom_dual_diag_unique` hold;
  4. shrink the normal radius so that the whole framing, not only the core, avoids `F'`.
- None of 1–4 is compiled. They are the bulk of the remaining Stage 3 work. I make no claim that the
  obligation is false.

### 0.3 Module 03 — corner charts

- `swarmW03_exists_cornerChart` (**unconditional for every `S : Stage3CleanDualOutput P δ_3`, every
  control radius, either corner**) and the chosen form `swarmW03CornerChart`.
- `swarmW03CornerChart` has the literal type of `P1APreparedStage3Output_piece.cornerChart` once
  `δ := stage4PieceRadius_A3 η_fill`.
- Helper results:
  - `swarmW03_pair_points_open`: both paired points are in the open disc, also for distinct discs;
  - `swarmW03_core_not_mem_obstacle`: the corner lies off `K ∪ ⋃ bdy`;
  - `swarmW03_pair_transverse`: transversality from `Stage3WhitneyDoublePointPair.signed`;
  - `SmoothTransverseChart.monoSheets`, `swarmW03_contMDiff_discCoreMap4D`,
    `swarmW03_core_mem_boundary_of_not_open`, `swarmW03CornerChart_center`, `swarmW03CornerChart_room`
    (`4·scale < radius`, small, misses `K`).
- Not built:
  - the `ModelWhitneyQuarter` normal form of the Whitney disc in this chart;
  - the clean-chart property that `swarmLiftCliffordModel` needs. Its arguments `hObsBody` / `hObsPunc`
    require the obstacle inside the chart ball to be exactly the two planes. `SmoothTransverseChart` only
    gives "planes ⊆ sheets".
- Both depend on how the Whitney discs are built (the obligation of Module 02). Module 04 (meridian
  tubing) was not started. Its fields sit downstream of the Clifford surface, which needs the clean chart.

### 0.4 Progress (percentages, basis stated)

- Frontier #2 v4: **0%** (0 of 1 residual closed). The frontier count is unchanged.
- `Stage3CleanDualOutput` (40 fields): 25 are now supplied by compiled code from `A` (18 + 3 + 4).
  15 have no producer. The structure as a whole has an unconditional producer only when there are no
  double points.
- `P1APreparedStage3Output_piece` (81 fields):
  - given any `S`: `cornerChart` (+ `cornerSide`) unconditional, so 2 of 81;
  - `excision`: compiled constructor, conditional on collar charts;
  - the other 78 fields: unchanged from §3/§4 below.
- Field counts are a weak measure. The 15 open Stage 3 fields and the Clifford/meridian/contraction
  fields carry most of the geometric work.
- Whole-theorem ruler: unchanged by this session.

### 0.5 Next steps, in order

1. `SwarmW02WhitneyDiscObligation`: steps 1–4 of §0.2.
2. Clean corner chart (obstacle ∩ chart ball = the two planes; shrink by local finiteness, no triple
   points and isolated double points). Boost proved the analogue for `F` vs `G'` in a private lemma of
   `BoostDiscCollar4D`.
3. The smoothing homeomorphism of §0.1, needed to use the set-form excision with a smooth collar.

---

## Earlier assessment (08:04Z, before modules 01–03; kept unchanged below)

## 1. What the target demands

- For every `η_fill`, `M`, `P` and Casson data `A`, it must produce `Qv : P1APreparedStage3Output_v4 η_fill P`
  whose `F'`/`G'` cores equal `A.F`/`A.G` cores.
- `Qv.Q : P1APreparedStage3Output_piece` has 81 fields. It contains `S : Stage3CleanDualOutput` (39 fields).
  The v4 structure adds 27 fields. That makes **147 fields** to inhabit.
- The `F'` cores are pinned to `A`, and `whitneyPair_covers` forces a Whitney disc for every
  `F'`–`F'` double point. So `κ` is nonempty whenever `A` has a double point. There is no degenerate
  shortcut.

## 2. What exists (compiled, `.olean` fresh at 07:5xZ)

| Piece | Where | What it gives |
| --- | --- | --- |
| Shifted Clifford model | `Core/BKKPR15_16Stage4_SwarmShiftedClifford4D.lean:2244,2357` | `swarmLiftCliffordModel C hR hKObs hObsBody hObsPunc : SwarmLiftedCliffordModel C hKObs`. It needs any `SmoothChart4D` with `4·scale < radius` and obstacle clearance of the model body and puncture. It gives all Clause 1 data plus the model meridians. |
| Contraction model | `Core/BKKPR15_16Stage4_SwarmContractionModel4D.lean:3585,4536` | `exists_swarmLiftContraction`: a contraction sphere built from ANY tubed B-cap `M_B` that agrees with `swarmModelMeridianB` on `‖p.1‖ ≥ 1/2`. |
| A4 Whitney family | `Core/BKKPR15_16_A4_DiscWhitneyFamily4D.lean:1107` | `exists_stage3_disc_framedWhitney_family_A4`: pairing, Whitney arcs, control neighbourhoods `N k`, parabola-lens collar charts, and `W k : FramedWhitneyDiscOnCollar4D`. These avoid **only** `K ∪ ⋃ bdy`. They do not avoid the `F'` cores or `G'`, and they are not transverse to each other. |
| Tubing | `Core/BKKPR15_16UnconditionalProp16_1And16_2.lean:1639` | `smooth_tube_cinfFramedDisc_into_dual_sphere`. It takes a given `SmoothPipeTubingData`; constructing that data along arcs is not provided. |
| Excision mover | `Core/BKKPR15_16Stage4RelativeCollarExcision4D.lean` and `Core/BKKPR15_16_A4_RelativeExcision4D.lean:974` | `exists_disc_move`, and `p1aRelativeCollarExcision_of_modelCharts_A4`. The second needs charts onto the **unlinked** `a4ModelObstacle`, so it does not apply to the Hopf-linked parabola-lens corners. This agrees with the brief. |

These local models are real and useful. However, they are Euclidean models lifted into one chart.
They do not construct any global object in `M`.

## 3. What is missing (no producer anywhere in `Poincare4DModern/`, checked by grep)

1. **No producer of `Stage3CleanDualOutput` exists.** Every occurrence of `∃ S : Stage3CleanDualOutput` is
   inside a hypothesis (`P1AWhitneyCompletionHyp` and its variants). The missing parts are:
   - Whitney discs whose interiors avoid the `F'` cores. Each `W ∩ F'_i` point must be tubed into a
     pushoff of `G'_i`.
   - Conversion of `FramedWhitneyDiscOnCollar4D` into `b_W`, `whitney : CInfFramedDisc`,
     `OuterWhitneyCollar4D`, `whitneyPair_in_collar`, `b_W_pw`, `whitney_finite_dp`, `whitney_dp_open`,
     `movingDisc`/`movingPatch`/`moving_inj`, and the smallness and local-finiteness fields.
2. `pushTubes : S.Stage3FramingPushoutTubes` and `charts : S.OuterCollarMatchesTwistedModel`.
3. `excision` on the actual parabola-lens collar, whose corners are Hopf-linked transverse double points.
4. The corner chart: a `SmoothTransverseChart` at a Whitney corner. It must straighten both `F'` sheets
   AND place the Whitney core inside `ModelWhitneyQuarter` on `body ∪ puncture`. This is needed by
   `body_transverse`, `body_own_whitney_model`, and every `clifford_model*` field. Only after this
   can `swarmLiftCliffordModel` be applied.
5. Meridian tubing into `G'` pushoffs (`meridian_dual_tube` with `PreparedFramedPipeReplacement`),
   which needs pipe data along arcs in `F'`. Also `meridian_unique_sheet_hit` and `meridian_tubed_clear`.
6. `contraction_unique_hit`. The contraction contains two pushoffs of the tubed cap, and therefore
   pushoffs of a `G'_{i*}` sphere. Any Whitney disc that meets `G'_{i*}` gives an extra hit. For `i`
   not a sheet of `l`, the algebraic count `W_l · G'_i` is fixed by the Whitney circle (up to closed
   classes in `M ∖ F'`), so it cannot always be made zero.
   - Possible way out (my analysis, NOT compiled): slide every `W ∩ G'_{i*}` point along `G'_{i*}` into
     the small disc that the tube removes at the dual point `F'_{i*} ∩ G'_{i*}`.
   - This must be built. It is not a falsity claim.
7. `final_tubing`, `final_cap_whitney_clear`, and `caps_alg_trivial_distinct`/`caps_self_trivial`. These
   need a `ControlledWhitneyPairing` for every cap–cap intersection pair.
8. v4 Clause 4 (`CrossGeneric_v4`): transversality of all Whitney cores, self-intersections included,
   and no triple points. This needs a general-position theorem for the whole family.
9. v4 Clause 6 discs `D`.
   - They must avoid the closed tori `T_m` (body thickening ∪ puncture).
   - The brief's `Z_GG` device covers only the `G`–`G` pairs.
   - Cap intersections also come from contraction pushoffs, and from pushoffs of the same `G'_i`. There,
     each self-intersection gives two points of the SAME sign, which must be paired across different
     self-intersections.
   - Algebraically, `D · T_m = 0` because the loop stays away from the corner ball. Making `D`
     geometrically disjoint from `T_m` still needs a local `π₁` argument near each corner.

## 4. Size estimate (basis stated)

- Fields with an unconditional producer today: **0 of 147**.
- Fields with a conditional producer (given a corner chart from item 4 and a tubed B-cap): about 20 of 147.
  These are Clause 1 (6), `clifford_model` and its 6 matching fields, `capB_matches_model_collar`, and the
  contraction fields through `exists_swarmLiftContraction`.
- Comparable compiled work, in lines:
  - local contraction model: 4,686;
  - local Clifford model: 2,533;
  - A4 Whitney family: 1,198, on top of the Stage 3 arc/collar library;
  - Frontier #1 closure: 2,346 new lines, on top of the large existing Stage 3 Casson library.
- Items 3.1–3.9 are global constructions in an arbitrary `M`. My estimate, from these comparisons only
  and with no per-item measurement: an order of 20,000–40,000 lines. This is not closable in one session.

## 5. Progress (percentages)

- Frontier #2 v4: **0%** (0 of 1 residual closed). By field count, 0% unconditional and about 14%
  conditional (20 of 147).
- Whole-theorem ruler: unchanged by this session.

## 6. Recommended order

0. Decide the target first: v4 or `_piece`. v4 adds 27 fields, Clause 6 above all. Their only stated use
   is the torus lane (#3). Confirm with lane #3 that each added field is actually consumed before
   anyone proves it.
1. Stage 3 global producer `S` from `A` (items 3.1–3.3). Both `_piece` and v4 need it.
2. Corner chart with the `ModelWhitneyQuarter` normal form (3.4). This unlocks `swarmLiftCliffordModel`.
3. Meridian tubing and the `W ∩ G'` sliding (3.5–3.6), then the contraction via `exists_swarmLiftContraction`.
4. Final tubing and cap algebra (3.7), `CrossGeneric_v4` (3.8), Clause 6 (3.9).

## 7. Files (as of 08:04Z)

- Created then: this report only. Modules 01–03 were added at 08:15–08:26Z, see §0.
