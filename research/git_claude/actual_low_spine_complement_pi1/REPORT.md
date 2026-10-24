# REPORT — CL-ACTUAL-LOW-SPINE-COMPLEMENT-PI1 (milestone 1)

- Contract: integration `b98079a37`. Freedman 1982 Lemma 4.1 (printed pp. 387–388).
- Author: Claude-Q (`agent/claude-q`), exclusive scope `research/git_claude/actual_low_spine_complement_pi1/`.
- Commits: ACK `0264dad11`, freeze `5edbad90b` (committed BEFORE any proof), milestone proof `a20ff8a92`.
- Status: AUTHOR_VERIFIED milestone. **The main target `lowSpineComplementPi1Target` is NOT proved, and neither is
  either checkpoint unconditionally.** The gate throws if any owned theorem has one of those types.

## Fully supplied (no premise)

| theorem | statement |
|---|---|
| `lowSpineNonemptyTarget_holds : lowSpineNonemptyTarget` | `∀ T, NoTerminalVertices T → (threeStagePrefix T \ lowSpine T).Nonempty`, at the exact frozen type. The root has a kink, so a depth-1 vertex exists, and its literal CP1 meridian point lies in `T₃ − C₁₋₂` |
| `lowSpineRootInclusion` (frozen) | the identity on quotient points. Well-definedness is `rootCore_subset_lowSpine`, from the literal `lowSpine` union |

## Proved reduction (`source/LowSpineCollar.lean`)

Notation: `X = T₃ − C₁` (`RootComplement T`) and `Y = T₃ − C₁₋₂`.

1. **Root mapping-cylinder chart.** `rayHomeo : PositiveBoundary × (0,1] ≃ₜ (root core)ᶜ`. It is the ACTUAL root
   `positiveRay`, and the homeomorphism comes from my open-embedding theorem (`f83202f09`).
2. **Collar push.** `pushFun τ` moves the root collar time `s ↦ s + τ(1−s)` and fixes everything else.
   - `pushX : C(I × X, X)` is jointly continuous. This uses the finite closed cover {root block, depth-1/2 blocks} with
     `ContinuousOn.union_of_isClosed`.
   - On the overlap the two descriptions agree. This is derived from the ORIGINAL seam (`adjacent_block_equal_iff`): a
     root point shared with a depth-1 block is an explicit tube point, hence lies in the root `PositiveBoundary` at
     time one (`root_overlap_mem_positiveBoundary`). Depth-2 points never meet the root (`root_ne_depth2`).
   - `pushFun 0 = id`.
3. **`Y` is preserved** (`pushY`). Spine points of the root collar are ray-saturated (`blockPush_lowSpine_iff`): a
   collar point `positiveRay (b, s)` is in `C₁₋₂` iff `b` is a generator tube core point (`TubeBase`).
   - Child cores enter only through the normal-zero corrected mark, by `outerMark_not_mem_core` and `markingTwist_norm`
     (`root_child_core`).
   - Cylinders are root rays over the tube cores (`vertex0_track`).
4. **Time one leaves the open collar** (`pushFun_one_not_collar`). In the collar-free part, `C₁₋₂` is EXACTLY
   `⋃_w C₂(w)` (`collarFree_lowSpine_iff`), and `C₂(w)` never meets the collar (`childCore_not_collar`).
5. **Reductions at EVERY basepoint.** Both use the square `(τ, s) ↦ H(τ, γ s)` (DG `square_boundary_homotopic`) and
   the explicit basepoint track `pushTrack` inside `Y`.
   - `surjective_of_collar : CollarSurjObligation T → ∀ y, Surjective (map ι y)`.
   - `injective_of_collar : CollarInjObligation T → ∀ y, Injective (map ι y)`.
   - `LowSpinePi1.lean` assembles `surjectivity_of_collarObligation`, `injectivity_of_collarObligation`,
     `main_of_collarObligations` and `lowSpineMilestone`.

## Remaining obligations (exact, not assumed anywhere)

- `CollarSurjObligation T`: every loop in `X` based in `Y` that avoids the open root collar is homotopic in `X` to the
  image of a loop of `Y`.
- `CollarInjObligation T`: a loop of `Y` avoiding the collar, with a null-homotopy in `X` that also avoids the collar,
  is null in `Y`.

By `collarFree_lowSpine_iff`, both say only: push loops (resp. null-homotopy disks) off the depth-1 cores `C₂(w)`,
which are compact, pairwise disjoint and each inside its own child block. The planned producers:
- **(P-N)** `C₂(w)` has a neighbourhood in the collar-free part contained in `blockIn T 1 w`. This needs the
  interior of the corrected attaching tube to be open in the root positive boundary (canonical
  `interiorBoundaryTube` openness).
- **(P-S)** block-local path surjectivity. In `FiniteKinkPlumbing.Space sign`, every path with endpoints off
  `coreSet` is homotopic rel endpoints to a path off `coreSet`. Route:
  - push the pinched-interval graph off the core with a tilted normal pushoff at the kinks, homotopic to the
    inclusion;
  - this makes `π₁(B − C) → π₁(B)` surjective via the existing `FiniteKinkHomotopyType`;
  - add connectivity of `B − C ≅ PositiveBoundary × (0,1]`.

  Then generic segment replacement gives `CollarSurjObligation`; child points off their core avoid `C₁₋₂`
  (`child_point_not_mem_lowSpine`).
- **(P-I)** for injectivity: general position of a null-homotopy disk against `C₂(w)` in the block's normal
  coordinates (finitely many transverse points, each with a meridian boundary loop). Each meridian is null in `Y` by
  CP2 `lemma41_meridian_filling` (`160623043`, consumed, not re-proved). Then refill the small disks and paste.

Meridian nullity alone is not claimed to give injectivity.

## Evidence

**Official 4.35 builds.** One final environment, sha256 `4fa1179c…`: own objects + the claude `actual_three_stage_meridian`
path VERBATIM + root-lineage directories appended after byte checks (see `PROBE_PROVENANCE.md`). All exit 0, zero
warnings, std3:

| build | source sha256 | olean sha256 |
|---|---|---|
| Target-002 (frozen source, unchanged from `5edbad90b`) | `914a39ff…` | `306dc270…` |
| Raw-002 | `8509e8a5…` | `1bb4b138…` |
| LowSpineCollar-001 | `f86531b2…` | `f16f6f1a…` |
| LowSpinePi1-002 | `da1ce2ac…` | `5d7f279f…` |
| Gate-001 | `987e18da…` | `c0df5c8a…` |

Each receipt's source, olean and environment hash equals the live file.

**Gate-001:**
- ALL108 owned declarations (private 0, generated 27), all std3; no owned axiom, unsafe, partial or implementedBy;
- closure 81,602;
- `NOT_CLAIMED` for the main target and both checkpoints; `SUPPLIED` for nonemptiness (exact type);
- `@exactNonemptyRaw` on the real producer, `@exactRaw` only through the conditional assembly;
- 21 direct USES;
- collaring names only via canonical `nodeBlock`.

**Direct pins** (`SUPPLIER_PINS.json`):
- claude `fc2b4231c` / `c36e60cbb` / `79a46b775` / `e1a492a58` (`ThreeStageMeridianTarget` / `ThreeStageMeridian` /
  `SpineFaithful` / `ChildTorus`);
- my `f83202f09` `PositiveRayOpen`;
- root `dbd9f7237` `KinkyBlockCylinder{Main,Map,Positive,Descent}`.

Each olean matches its receipt, and each receipt's source matches both the commit blob and the live file.

**Probes.** Runs 001–017 are all retained, including the failures 002/004/006/007/009/011/015.

Independent semantic acceptance is distinct from this author verification. The original theorem is OPEN.
