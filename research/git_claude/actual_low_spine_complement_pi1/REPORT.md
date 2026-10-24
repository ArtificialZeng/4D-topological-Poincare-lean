# REPORT — CL-ACTUAL-LOW-SPINE-COMPLEMENT-PI1 (milestone 3: the main target)

- Contracts:
  - integration `b98079a37` (Freedman 1982 Lemma 4.1, printed pp. 387–388);
  - the exact continuation in integration `f2a2e3d67` (CL-TWO-LIFT-SEMANTIC-CHECK, part 2: continue
    `CollarInjObligation`).
- Author: Claude-Q (`agent/claude-q`), exclusive scope `research/git_claude/actual_low_spine_complement_pi1/`.
- Commits:
  - ACK `0264dad11`; freeze `5edbad90b` (committed BEFORE any proof);
  - milestone 1 `a20ff8a92`; milestone 2 `16cd1c460` (surjectivity);
  - injectivity leaf freeze **`86fc7bbec`** (committed BEFORE any leaf proof);
  - **milestone 3 proof `17558d6d8`**.
- Status: AUTHOR_VERIFIED. Independent semantic acceptance is still to come.

## What is proved (exact frozen types, no premise)

**`lowSpineComplementPi1Target_holds : lowSpineComplementPi1Target`.** For every tree without terminal vertices:
- `T₃ − C₁₋₂` is nonempty;
- the literal inclusion `T₃ − C₁₋₂ → T₃ − C₁` of the actual unfilled corrected prefix induces a BIJECTION on `π₁`
  at EVERY basepoint.

The checkpoints are also supplied separately: `lowSpineNonemptyTarget_holds`, `lowSpineSurjectivityTarget_holds`
(milestone 2) and **`lowSpineInjectivityTarget_holds`**. The frozen raw consumers `exactRaw`/`exactInjRaw` are
applied to the real producers.

## The injectivity proof (milestone 3)

The root-collar reduction (milestone 1) reduces injectivity, at every basepoint, to `CollarInjObligation`. That
obligation is now proved (`collarInjObligation_holds`) from three leaves, frozen before their proofs. No
transversality, general position or intersection count is used: the argument is local disk pasting.

**(A) `gridPushoffTarget_holds` — generic grid pasting** (`GridPushoff`, pure topology).
- Setting: `C` closed in `B`; every point of `C` has an open `LoopDead` neighbourhood (any two paths off `C`
  inside it with common ends have homotopic images in `Z`); flat pieces form a neighbourhood basis at `C`.
- Conclusion: a homotopy in `B` between two paths of `B − C` gives a homotopy of their images in `Z`.
- Proof:
  1. A Lebesgue grid of the homotopy square, each cell inside `Cᶜ` or inside a `LoopDead` set.
  2. Vertices are whiskered off `C`, and edges meeting `C` are pushed off it, inside the intersections of their
     cell sets (`path_pushoff_of_flat` on the open subspace). Edges off `C` are kept literally.
  3. Cells inside `Cᶜ` commute through the actual square (DG `square_boundary_homotopic`); the other cells commute
     by `LoopDead`.
  4. Rows paste by a ladder lemma over Mathlib `Path.concat`. The boundary rows are the two paths, and the boundary
     columns are constant.

**(B) `sourceMeridianNullTarget_holds` — meridians** (`SourceMeridian`).
- Claim: every normal circle of the actual joint pushoff `jointPush`, at a non-centre point of a depth-1 source
  disk and of any radius `0 < r ≤ normalRadius`, is null-homotopic in `T₃ − C₁₋₂`.
- Path-connectedness: the source disk minus the hole centres is path-connected (countable complement in `ℂ`, plus
  the radial retraction onto the closed disk).
- The slide: along such a path to `meridianBase = 2i`, radius moving to `meridianRadius`, the circle stays in
  `T₃ − C₁₋₂` (`pushOff_eq_core_iff`, `child_point_not_mem_lowSpine`). It ends literally at the second-core
  meridian.
- That meridian bounds a disk by CP2 `lemma41_meridian_filling` (claude `160623043`, consumed, not re-proved).
- **This is the only use of meridian nullity.** It is not claimed to give injectivity by itself.

**(E) `collarFreeGoodBasisTarget_holds` — local loop death** (`ProductPieces`, `ProductLoopDead`, `CollarInj`).
- Product pieces at every collar-free spine point, inside any neighbourhood, transported from the depth-1 blocks
  (`childPiece_open`).
- The core in each chart:
  - outside and seam charts: `{w = 0}`;
  - local charts: `{w = 0}`, `{z = 0}`, or both at a kink;
  - the outer band (`A × ball`): `{w = 0}`.
- Every normal slice is literally a `jointPush` normal family, possibly composed with the norm-preserving
  `planeTwist`:
  - `outsideChart p = jointPush (p.1, p.2)`;
  - `finiteSeamMap a q = jointPush (center a + q.1, q.2)`;
  - local sheets: `jointPush (center (k,false) + p.1, p.2)` and `jointPush (center (k,true) + twist p.2, twist p.1)`.
- By (B) and the radial deformation (`nullhomotopic_punctured`) every punctured slice is null-homotopic, hence
  path-rigid; convex slices are path-rigid trivially.
- A path in a product is homotopic to its two legs (`PathRigid.prod`). This gives `LoopDead`
  (`loopDead_of_productChart`).
- At a kink both slice families are meridian families, of the two sheets.

**Assembly.**
- `collarInjObligation_holds`: lift the loop and the collar-free null-homotopy into the collar-free part, then
  apply (A) with the basis (E).
- `main_of_injObligation` (milestone 2) then gives the main target.

## Evidence

**Official 4.35 builds.** One environment, sha256 `4fa1179c…`. All exit 0, zero warnings, std3. Each receipt's
source, olean and environment hash equals the live file, re-checked at report time.

| build | source sha256 | olean sha256 |
|---|---|---|
| Target-002 (frozen `5edbad90b`, unchanged) | `914a39ff…` | `306dc270…` |
| Raw-002 (frozen, unchanged) | `8509e8a5…` | `1bb4b138…` |
| LowSpineCollar-001 | `f86531b2…` | `f16f6f1a…` |
| PathPushoff-001 | `2538f9f1…` | `4c2c108f…` |
| BlockFlatPieces-001 | `1f67d506…` | `56b4bbd6…` |
| CollarSurjectivity-001 | `e294466a…` | `2198bea7…` |
| LowSpinePi1-003 | `75b151e1…` | `5347f6eb…` |
| CollarInjTarget-001 (leaf freeze `86fc7bbec`, unchanged) | `91d4893a…` | `ffba31bf…` |
| GridPushoff-001 | `a1fd9055…` | `c6e4aca9…` |
| SourceMeridian-001 | `425f1534…` | `1126cd26…` |
| ProductLoopDead-001 | `b0c3972a…` | `9822b1d1…` |
| ProductPieces-001 | `ce19872c…` | `912ee651…` |
| CollarInj-001 | `8aa8e950…` | `328e6c89…` |
| GateLowSpinePi1-003 | `1ff7c754…` | `52e4d8df…` |

**Gate-003:**
- ALL388 owned declarations over 14 modules (private 4, generated 101), all std3; no owned axiom, unsafe, partial
  or implementedBy;
- transitive closure 82,834;
- `SUPPLIED` with the EXACT frozen types: the main target, the nonemptiness, surjectivity and injectivity
  checkpoints, and the four injectivity leaves;
- 46 direct USES, including CP2 `lemma41_meridian_filling`, `jointPush_on_piece`, `pushOff_eq_core_iff`, the chart
  maps and seam formulas, DG `square_boundary_homotopic`/`nullhomotopic_of_exists_continuous_closedBall`,
  Mathlib's Lebesgue number lemma, `Set.Countable.isPathConnected_compl_of_one_lt_rank` and
  `Path.Homotopic.prodHomotopy`;
- collaring-type names only via canonical `nodeBlock`.

**Supplier check (`SUPPLIER_PINS.json`).**
- `MeridianDisk.olean` equals its `160623043` receipt; its source equals both the commit blob and the live file.
- The import closure needed here resolves to byte-identical oleans under this environment and under claude's
  committed CP2 environment `40494ded…`: 6937 modules (1234 outside Mathlib/core), 0 differences.

**Probes.** Runs 001–061 are all retained, including 22 failures (13 earlier, 9 in milestone 3). See
`PROBE_PROVENANCE.md`.

## Authorship and scope

- Authorship:
  - mine: all owned modules;
  - upstream, not mine: the CP1/CP2 meridian lemmas (`agent/claude`) and the canonical stable435 block, chart and
    pushoff libraries;
  - not done: an audit of the upstream libraries beyond the exact supplier and byte checks above.
- **Not claimed:** the free-basis description, a reembedded tower, 4.2–5.1, framing, DET. The original theorem
  remains OPEN.
