# REPORT — CL-ACTUAL-LOW-SPINE-COMPLEMENT-PI1 (milestone 2)

- Contract: integration `b98079a37`. Freedman 1982 Lemma 4.1 (printed pp. 387–388).
- Author: Claude-Q (`agent/claude-q`), exclusive scope `research/git_claude/actual_low_spine_complement_pi1/`.
- Commits:
  - ACK `0264dad11`; freeze `5edbad90b` (committed BEFORE any proof);
  - milestone 1 `a20ff8a92` (report `003e48927`, handoff `e2ca57c3f`);
  - **milestone 2 `16cd1c460`**.
- Status: AUTHOR_VERIFIED.
- **Fully supplied, no premise:**
  - `lowSpineNonemptyTarget`;
  - **`lowSpineSurjectivityTarget` — the inclusion `T₃ − C₁₋₂ → T₃ − C₁` is `π₁`-SURJECTIVE at EVERY basepoint.**
- **NOT proved:** `lowSpineInjectivityTarget`, hence not the main target `lowSpineComplementPi1Target`. The gate throws
  if any owned theorem has either of those types.

## The surjectivity proof (four modules)

1. **Root-collar reduction** (`LowSpineCollar`, milestone 1).
   - The actual root `positiveRay` chart (my `f83202f09`) pushes the root collar to time one: a deformation of
     `T₃ − C₁` that preserves `T₃ − C₁₋₂`.
   - Seam compatibility is derived from `adjacent_block_equal_iff`. Spine points of the collar are ray-saturated.
   - `surjective_of_collar`/`injective_of_collar` reduce both checkpoints, at every basepoint, to collar-free
     obligations.
   - Off the collar, `C₁₋₂ = ⋃_w C₂(w)` (`collarFree_lowSpine_iff`).
2. **Generic pushoff** (`PathPushoff`, pure topology).
   - Setting: a closed set `C` such that every point has a good neighbourhood `V` (paths in `V` with equal ends are
     homotopic; `V − C` is joined in `V`) and short whiskers off `C`.
   - Conclusion: every path with ends off `C` is homotopic rel ends to a path off `C` (`path_pushoff`).
   - Proof: DG uniform subdivision `standardSubpath`/`standardConcat_quotient_eq` and Mathlib
     `lebesgue_number_lemma_of_metric`, then induction over `Path.concat` with whiskers in the intersections of
     adjacent pieces.
   - A `FlatPiece` (an open embedding of a convex `K ⊆ ℂ²` pulling `C` back to `P`, with `K \ P` path-connected and
     dense) supplies both hypotheses (`path_pushoff_of_flat`).
3. **Block flat pieces** (`BlockFlatPieces`).
   - Core characterizations in every original finite-kink block:
     - an outside point is a core point iff its normal vanishes, port points included (`outside_core_iff`);
     - a patch point is a core point iff a `closedRealization` coordinate vanishes (`local_core_iff`).
   - In each canonical chart the core is one or two coordinate planes (`chartMap_core_iff`): outside `{w=0}`, local
     `{z=0}∪{w=0}`, seam `{w=0}` (low/high pieces).
   - Polydisk pieces cover every interior core point (`chart_flatPiece` via `exists_chartMap`).
   - Closed-disk×ball pieces in the outer band (`isOpenEmbedding_outerOpenMap`) cover the core boundary circle
     (`band_flatPiece`). Boundary core points are exactly outside points at the outer circle with zero normal.
   - Each piece avoids the positive boundary, and the corrected marks it meets have normal `< normalRadius`
     (`core_flatPiece`).
   - **(P-S)** `block_path_pushoff`: block paths with ends off the core are homotopic rel ends to paths off the core.
4. **Collar-free assembly** (`CollarSurjectivity`).
   - The canonical `interiorBoundaryTube` with `diskScale` shows the open attaching tube is relatively open in the
     parent boundary (`explicit_open_tube`, `tubeOpenAt_rel_open`).
   - **(P-N)** `childPiece_open`: a child-block open set avoiding the positive boundary, meeting corrected marks only
     with normal `< nR`, is open in the collar-free part of `T₃ − C₁`. This uses a closed-set separation over the
     root positive boundary minus the open tube, the other depth-1 blocks, depth-2 blocks and the complement.
   - Transported pieces (`collarFree_flatPiece`) then give `collarSurjObligation_holds` and
     `lowSpineSurjectivityTarget_holds`.

No general position, smoothing or measure argument is used for surjectivity; the core is flat in the existing charts.

## Remaining obligation (exact)

```
CollarInjObligation T : ∀ (y : ThreeStageLowSpineComplement T) (γ : Path y y), (∀ t, (γ t).val ∉ collarSet T) →
    ∀ F : (γ.map (lowSpineRootInclusion T).continuous).Homotopy (Path.refl (lowSpineRootInclusion T y)),
      (∀ p, (F p).val ∉ collarSet T) → γ.Homotopic (Path.refl y)
```

With it, `main_of_injObligation` gives the main target. The planned route reuses the same flat pieces. Make the
null-homotopy disk meet the depth-1 cores in finitely many transverse points of the flat pieces. The core is a
coordinate plane there, so the boundary loop of a small disk around each point is a fibre loop. It is null in
`T₃ − C₁₋₂` by CP2 `lemma41_meridian_filling` (`160623043`, consumed, not re-proved). Then refill the small disks and
paste. Meridian nullity alone is NOT claimed to give injectivity. The transversality/finite-intersection step (2+2=4)
is the open part.

## Evidence

**Official 4.35 builds.** One environment, sha256 `4fa1179c…`. All exit 0, zero warnings, std3:

| build | source sha256 | olean sha256 |
|---|---|---|
| Target-002 (frozen, unchanged from `5edbad90b`) | `914a39ff…` | `306dc270…` |
| Raw-002 | `8509e8a5…` | `1bb4b138…` |
| LowSpineCollar-001 | `f86531b2…` | `f16f6f1a…` |
| PathPushoff-001 | `2538f9f1…` | `4c2c108f…` |
| BlockFlatPieces-001 | `1f67d506…` | `56b4bbd6…` |
| CollarSurjectivity-001 | `e294466a…` | `2198bea7…` |
| LowSpinePi1-003 | `75b151e1…` | `5347f6eb…` |
| Gate-002 | `65965cdb…` | `efeaab64…` |

Each receipt's source, olean and environment hash equals the live file.

**Gate-002:**
- ALL214 owned declarations over 8 modules (private 4, generated 55), all std3; no owned axiom, unsafe, partial or
  implementedBy;
- closure 81,946;
- `SUPPLIED` nonemptiness and surjectivity (exact frozen types); `NOT_CLAIMED` main and injectivity;
- `@exactNonemptyRaw` and `@exactSurjRaw` on the real producers, `@exactRaw` only through the conditional assembly;
- 32 direct USES;
- collaring names only via canonical `nodeBlock`.

**Direct pins:**
- claude `fc2b4231c`/`c36e60cbb`/`79a46b775`/`e1a492a58`/`4e0b93ed5` (`ThreeStageMeridianTarget`/
  `ThreeStageMeridian`/`SpineFaithful`/`ChildTorus`/`MeridianFilling`);
- root `d6dc3bf60` `StageRetainedBoundaryLocal`;
- my `f83202f09`;
- root `dbd9f7237`.

Each olean matches its receipt, and each receipt's source matches both the commit blob and the live file. Canonical
stable435 charts and DG are used directly.

**Probes.** Runs 001–039 are all retained, including 13 failures.

Independent semantic acceptance is distinct from this author verification. The original theorem is OPEN.
