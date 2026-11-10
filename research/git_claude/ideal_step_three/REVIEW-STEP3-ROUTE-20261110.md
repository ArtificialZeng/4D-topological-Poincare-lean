# Independent pre-proof review: `relLevelStagesTarget` and the Step 3 route (2026-11-10)

Reviewer: a fresh-context independent agent (task `a4d722e0564892132`), launched by the lead at commit `658aa4093`
with the frozen target `source/RelLevelStagesTarget.lean` and `SPEC.md`. The reviewer did not read the lead's draft
proofs. Part I is the lead's dispositions. Part II is the reviewer's report, verbatim.

The original theorem is INCOMPLETE. Nothing in this record is a proof of Step 3.

## Part I. Dispositions of the lead

| Finding | Disposition |
|---|---|
| Target verdict PASS_WITH_SCOPE (true as stated; conclusion does not give the setwise statement of (C′)) | ACCEPTED. The frozen `relLevelStagesTarget` is kept unchanged (hash unchanged) and is proved as the case `C = ∅` of the pairs form. |
| MAJOR 1 (the slab model is not a cone) | ACCEPTED. Already corrected by the lead in `SPEC.md` §6 (`5c5797651`), found independently. The two remaining points (outer end `λ₁`: the upper taper range lies in `(λ₁, λ₁ + γ(ε)]`, the cone coordinates extend beyond `λ₁`, `A` does not contain the shell just beyond `λ₁`; (M2) margin: a new injectivity argument for a neighbourhood of hole and disk, thinner than `δ_i` at the hatches) are recorded in `SPEC.md` §8. |
| MAJOR 2 (setwise invariance has no mechanism) | ACCEPTED, fix (a). A pairs form of the level criterion is frozen as a new target `relLevelPairTarget` (same chart hypotheses, a closed `C` with `frontier C ⊆ A`, conclusion `e '' C = f '' C`). The statement and its scratch proof are the reviewer's; for this leaf the roles are exchanged: the lead reads the statement and is responsible for the official compile and audit. Fix (b) (`SPEC.md` §7, two applications and gluing) is withdrawn. |
| MAJOR 3 (one fibre of `b` meets `q_c(B_i)`: the disk with its hairs) | ACCEPTED. `SPEC.md` §7 already treats it (`b = b₂ ∘ b₁`, the `diskShrink_holds` moves restricted to pieces missing `B_i`). The sentence "They miss `B_i`" of §3 is corrected in §8, with the depth condition `1.2 · 3^{-n₀} < δ_i`. |
| MINOR 4 (an affine level map is impossible in H6) | ACCEPTED: piecewise linear level maps with both taper ranges compressed (as `winH` in I5b). Recorded in §8. |
| MINOR 5 (`A` in (C′)) | ACCEPTED: a fixed margin `γ₀`, `γ(ε) ≤ γ₀`. Recorded in §8. |
| MINOR 6 (`E_mod` is not the subcone over the faces only) | ACCEPTED; corrected in §6. |
| NOTE 7 (first instantiation of Theorem 7.4 proper) | Noted as a risk of H6 in §8. |
| NOTE 8 (`Type`-only) | Kept: matches `compactQuotientTarget`. |
| NOTE 9 (closeness of `a′` to `a` is unused) | Noted; H9 will consume existence only. |
| C.4 missing leaves | Added to the leaf table in §8: charts through `q_c`; a smallness lemma for maps constant on the classes of a piece system; the nearest-point cone structure of a compact convex disk; Step 2 on the quotient by one disk. |
| Not checked by the reviewer | "whether `truncEdge 2` is a constant-direction longitude in `tubeChart` coordinates" and "that a neighbourhood of hole and disk embeds under the placement" remain open obligations of (M2). |

Scratch files of the reviewer (not project evidence), copied to `dev/review-scratch/` with their hashes:

| File | sha256 |
|---|---|
| `RelLevelReview.lean` | `30f884dde4c229e65f830e0f5f290762972d032332271d160870aec7c1ca39af` |
| `RelLevelOctober.lean` | `a9eb8ec4c73497e65064b78f7760c7b4a2fc1075640287d5c2691d4e5ffe2b19` |
| `RelLevelPair.lean` | `27303ce33869a27bbc6d15b2c71c80c31c1117ed6841c8fde91ff2bdc3ea9e66` |

## Part II. The reviewer's report (verbatim)

# Independent review: `relLevelStagesTarget` and the Step 3 route (commit `658aa4093`)

Read-only on the repository; scratch Lean only in `/private/tmp/claude-502/review-stepthree/`. I did not open your draft proofs (`dev/probe-runs/*` was not read).

**State change during the review.** The worktree advanced from `658aa4093` to `128c75846`.
- `RelLevelStagesTarget.lean` is byte-identical to the `658aa4093` blob and to `TARGET_FREEZE.sha256` (`6be6b074…5ce8`, re-checked at the end).
- `SPEC.md` changed: the blob at `658aa4093` is `4b7b0d3c…14e2`, the working tree is `b8d5fcc5…fdb9` (new §6 and §7).
- I reviewed the `658aa4093` text. Findings 1–3 were reached before I saw §6/§7; where your later commits already address one, I say so and list only what remains.

## Verdicts

| Object | Verdict |
|---|---|
| `relLevelStagesTarget` | **PASS_WITH_SCOPE**. True as stated; scratch-proved on the three standard axioms. Its conclusion does not give the setwise statement that (C′) needs. |
| Route, `SPEC.md` §§2–5 at `658aa4093` | **SOUND_WITH_GAPS**. Three MAJOR gaps, each with a concrete fix. No BLOCKER. |

## Findings

**MAJOR 1 — (M): the slab model is not a cone.** `SPEC.md` §3, `𝒢_mod` and (M).
- A ray through a face must end on `∂D`, so it leaves the slab `|t − c₊| ≤ η` at level `c₊ − η`. Below that level the rays over one continuum `Δ` are no longer identified.
- So the radius-`t` level of `X_mod` is `S³` below the slab and `S³/Wh₊` inside it. "The quotient is the cone on `Z`" is false; getting a cone would need Addendum C a second time.
- Fix: crush the radial copies along the whole rays, `0 < λ ≤ λ₁`. This is Freedman's Stage 2 (Addendum C on `F × [0, ∞)`).
- Your §6 (`5c5797651`) makes this correction. I confirm it independently. Two things remain:
  - **Outer end `λ₁`.** §6 lists tapering only towards `λ → 1` and `λ → 0`. At `λ₁` the copies are not small in `X_c`. The upper taper range of the outside window must lie in `(λ₁, λ₁ + γ(ε)]`, where there are no elements, and `γ` must be small enough that cross-sections there are still `a`-small (the criterion's `f`-smallness clause covers the whole torus). So the cone coordinates must extend beyond `λ₁`, and `A` cannot contain the shell just beyond `λ₁`.
  - **(M2) margin.** `flatChart` is a thin chart; its injectivity (`flat_no_shift`) covers only the `η`-ball. Extending to a neighbourhood of the hole needs a new injectivity argument: in the capsule frame the other sheet's hatch lies inside `V`, at height `≥ δ_i` from `J`. The neighbourhood may reach beyond the faces by less than `δ_i`, and must be thinner than `δ_i` at the hatches.

**MAJOR 2 — (C′): setwise invariance has no mechanism.** `SPEC.md` §3 (C′) at `658aa4093`.
- `NearHomeomorphismRel a A` gives agreement on `A` only. The transported moves do preserve `q_c B`, but the conclusion discards that.
- Fix (a), compiled in scratch: `relLevelStages_pair`. Same chart hypotheses as the frozen target, plus `IsClosed C` and `frontier C ⊆ A`; conclusion adds `e '' C = f '' C`. Saturation of `C` and `G C = C` follow from the existing hypotheses, because each charted torus is connected and misses `frontier C`. It rests on `nearHomeomorphismRel_pair`, the Baire argument with two more closed conditions (about 100 lines).
- Fix (b), your §7 (`2ba8bcc1e`): two applications on `q_c B` and `X_c − int q_c B`, then glue. It is valid with the frozen target. It costs charts into two subtypes, two restricted surjections and a pasting lemma.
- A black-box derivation from `NearHomeomorphismRel` alone needs connectedness of `X_c − q_c B`, which is real geometry. I do not recommend it.

**MAJOR 3 — (E′): one fibre of `b` meets `q_c(B_i)`.** `SPEC.md` §3 (E′), "They miss `B_i`".
- The class of `D_i` in `𝒢_act` is `D_i ∪ hairs`. In `X_c` this is a nondegenerate fibre `{[D_i]} ∪ q_c(hairs)`, and `[D_i] ∈ q_c(B_i)` through the edge longitude.
- Consequences:
  - No criterion that asks nondegenerate fibres to miss `A` applies to the Wh part (Theorem 7.2 relative, `rel_of_disjoint`).
  - Plain Step 1 homeomorphisms move `D_i` and do not descend to `X_c`. The `diskShrink_holds` moves are needed.
  - Clause 3 of `idealStepTwoTarget` does not cover the other disks: it needs `A` to miss all disk images, and the image of `B_i` contains the edge.
- Your §7 (`b = b₂ ∘ b₁`, `diskShrink_holds` restricted, `starLikeEmbed_holds`) is the right repair and matches what I derived. Remaining: correct the sentence in §3, and take `n₀` with `1.2 · 3^{-n₀} < δ_i` so that the hairs lie in pieces missing `B_i`.

**MINOR 4 — H6 "affine level" is impossible.** `SPEC.md` §4, row H6.
- Every cross-section of a charted torus must be `a`-small, and elements in a taper range must have small slabs. So the lower quarter of an affine window lies within `δ(ε)` of the face, while its inner half must cover `[c₊ + δ, c₊ + η]`. That forces `δ ≥ η/3`.
- Stacking does not help. Tori containing one `Δ` have nested 3-dimensional parts, so their windows must be disjoint, and finitely many disjoint closed inner ranges cannot cover an interval.
- Fix: a piecewise linear level map, as `winH` in I5b, with both taper ranges compressed.

**MINOR 5 — `A` in (C′).** "Everything off the two slabs" contradicts `Disjoint (torus) A` once the upper taper range leaves the support of `𝒢_mod`. Fix a margin `γ₀` and take `γ(ε) ≤ γ₀`.

**MINOR 6 — `E_mod` is not the subcone over the faces only.** Rays enter `B` through all of `∂B − ∂D`. §6 corrects this ("closed star over the image of `T`").

**NOTE 7.** (C′) is the first instantiation of Theorem 7.4 proper. No proof in the tree uses `nearHomeomorphism_of_standardLevelStages`; Step 1 used the local move only. H6 is the first test of the interface with a nondegenerate fibre.

**NOTE 8.** The target is `Type`-only. This matches `compactQuotientTarget`.

**NOTE 9.** The transfer of the star-like chart needs only the existence of `a′` with `a′(q_c B) = a(q_c B)`. Closeness to `a` is unused.

## A. The target

**A.1 — true.** `relLevelStages_review : relLevelStagesTarget` compiles: exit 0, 19.8 s, axioms `propext`, `Classical.choice`, `Quot.sound`.
- Proof: the hypothesis at `ε/2`; uniform continuity of the finitely many charts; `exists_levelMove hs hd`; `exists_transport'`; `exists_homeomorph_of_pairwise_disjoint_supports`; three cases; `nearHomeomorphismRel_of_shrinkableRel`.

**A.2 — hypotheses.**
- Nothing is redundant and nothing is missing for truth.
- `2 * s` is exact: two points of one level set end within `s` of `t` each.
- The slab alternative is what the proof needs: `h p` lies in the slab of `S` because levels move by at most `s`. It is not vacuous, and it is satisfiable near a crushed face (B.1).
- The third alternative must ask the fibre to miss all tori; otherwise `G` could tear it.
- `A` need not be closed. Agreement extends to `closure A`, and `G` fixes the frontier of every torus.
- The hypotheses force every nondegenerate fibre to miss `A` (compiled: `fibre_meeting_A_small`). So `f` is injective on `A`.
- `n = 0` is fine: the hypothesis then says `f` is injective (compiled: `injective_of_no_charts`), and the proof goes through with `G = id`.

**A.3 — yes, in universe 0.** `october_of_target` compiles: take stage `K` and `s = min (s₁/2) s₂`, `A = ∅`, first alternative only. The abstract `LevelMoveData` form and the `Type*` form are not implied.

## B. Adequacy for (C′)

**B.1 — one family per `ε` works, with non-affine level maps.** For the top face, in the corrected cone model (`λ` = normalized radius, face at `λ = 1`):
- **Depth.** `K(ε)` such that every tube `T'` over `e, 1, 0^K` below `p` has `diam q_c(T' × {c₊}) < ε/3` and `diam (T'/Wh₊) < ε/3` in the base of the cone. This is uniform by finite branching and compactness.
- **Small zone.** `δ(ε)` such that the radial copies of `T'` at `|λ − 1| ≤ 2δ` are `ε`-small in `X_c`, by uniform continuity of `q_c`. That is why copies near the face are small in `X_c` though not in the model.
- **Charts.** One per pair (`p'` of depth `K`, first step `st` below it) and side: `placeChart p' st` composed with the radial parametrization, times a piecewise linear radius map.
  - Outside window: `[-1, -1/2] ↦ [1 + δ/2, 1 + δ]`, `[-1/2, 1/2] ↦ [1 + δ, λ₁]`, `[1/2, 1] ↦ [λ₁, λ₁ + γ]`.
  - Inside window: `[-1, -1/2] ↦` a thin range near the apex, `[-1/2, 1/2] ↦ [λ_lo, 1 − δ]`, `[1/2, 1] ↦ [1 − δ, 1 − δ/2]`.
- **Fibres.**
  - Inner range: first alternative. The next tubes lie in `placeChart p' st '' levelTube (1/64)`.
  - Taper ranges next to the face or the apex: second alternative.
  - Between a window and the face, or below the inside window: third alternative.
  - Beyond `λ₁`: no fibres.
- One window per sub-tube and side is enough. If stacked windows were needed the criterion would not apply (`Pairwise Disjoint` fails); they are not needed.

**B.2 — see MAJOR 2.** What must be added is a closed `C` with `frontier C ⊆ A`, and a pairs form of the Bing criterion. The frozen target is usable through two applications and gluing; the pairs form is the right generic statement if you want one application.

**B.3 — confirmed, with a qualification.** It is not plain vertical closeness: `p`, `q` have arbitrary 3-dimensional positions. It holds because `T'/Wh₊` is small (this is where `K(ε)` enters), the level map has bounded slope, and the taper beyond `λ₁` is thin.

**B.4 — yes.**
- `T_j = ⋃ {tube p' | p' ∈ P (e, 1, 0^{j-1}), p <+: p'}` is a nested sequence of finite disjoint unions.
- Each `p' ++ st :: r` lies in `placeChart p' st '' levelTube (1/64)`. This is the 3-dimensional content of `piece_subset_chart` (`tubeChart_mem_levelTube`).
- Different first steps give disjoint unit tori (`first_step_anti`, `outer_unit_ne`), all inside the open tube of `p'`.
- Several steps per digit do no harm.
- Padded cells play no role in (C′), since the windows are free. A cell of a longer word meets `closedGap e` only for `e, 1, 0^k` and `e, 0, 1^k`.
- The windows avoid the hatches because they stay within `δ_i` of `J`.

## C. The route

**C.1 — (E′) is true and derivable from the proved machinery, not from the frozen `idealStepTwoTarget`.**
- Upper semicontinuity at the crushed face is needed for exactly one thing: the straddling pieces of large depth have small images in `X_c`, so they can be left untouched.
- A direct use of `nearHomeomorphismRel_of_shrinkableRel` on `X_c` is the simplest tool.
- The other disks cause no problem. `b₁` does not crush them; for `b₂` they are null, miss the image of `B_i` (clause 3 of `idealHolesTarget`), and may accumulate at it.

**C.2 — (M).**
- The cone structure is right only after the correction of MAJOR 1.
- Deviations from Freedman at `658aa4093`:
  - the product structure is in slabs, where his is along the whole lines;
  - the subcone is over the faces only;
  - he gets the lines normal to `α₁(d)` from Lemma 8.1, where you keep `d` uncrushed and treat the hairs in (E′);
  - his Stage 4 uses Corollary 7.1, where you need Theorem 7.2 on the quotient by one disk.
- The straightening is legitimate.
  - `θ = gapCentre + boxHeight W` exactly off the hatch interiors, and `boxHeight = ∓W` on the hatches (`boxHeight_of_hatchLow`).
  - So only lines over `V` near the two hatch angles move, at heights beyond `δ_i` from `J`.
  - A fibrewise piecewise linear map fixing `[c₋ − η, c₊ + η]` does it. It is the identity on `∂V`, because hatch boundary points have the exact value.
  - `η < δ_i` suffices: `δ_i ≤ W − gapHalfWidth` holds automatically.
- It must also preserve the core and collar, `B` pointwise, and the region carrying `𝒢_mod`.
- It can be absorbed into the shear `flatShearHomeo` with `H = θ`.

**C.3 — I see no materially simpler route.**
- The cone point must be `[D]`: the pinch point of `B/∂D` is not locally a product with an interval.
- (C′) is needed on both sides. Inside, `B/(Wh × face)` is a cone only by Addendum C. Outside, the rays through crushed face points need the collar.
- Shrinking directly in the manifold `X` fails. The red blood cells are not null there, and the available moves fix one disk at a time.
- Reordering so that Wh is not crushed first is not upper semicontinuous at the faces.
- A general theorem for recursively star-like null families (as in the Behrens–Kalmár–Kim–Powell–Ray book) would replace `b₂` only, and costs more than Theorem 7.2 relative. Not checked.

**C.4 — leaves and risks.**
- Missing:
  - the pairs form, or the gluing lemma;
  - charts through `q_c` (a closed quotient map restricted to a saturated open set on which it is injective is an open embedding);
  - a smallness lemma for maps constant on the classes of a piece system;
  - the nearest-point cone structure of a compact convex disk (M1);
  - Step 2 on the quotient by one disk.
- Dependencies:
  - H3 and H6 depend on the cone coordinates of H8;
  - H4 depends on `diskShrink_holds` and `idealLemma81_holds`, not on `idealStepTwoTarget`;
  - H6 is not affine.
- Understated in §5: the (M2) injectivity margin, the outer end `λ₁`, and NOTE 7.

## Decision for you

Revise the target to the pairs form before its official compile, or keep it and glue. I would revise: the proof is the same plus `nearHomeomorphismRel_pair`, and it removes the subtype charts from H6. The catch is a new freeze and Target receipt.

## Checked / not checked

**Compiled in scratch** (exit 0, three standard axioms, no `sorry`):
- `relLevelStages_review`
- `october_of_target`, `injective_of_no_charts`, `fibre_meeting_A_small`
- `nearHomeomorphismRel_pair`, `torus_dichotomy`, `relLevelStages_pair`

**Read:**
- the freeze hash against the file and the blob;
- `LevelStages.lean`, the statement and move of `LevelUnclasp.lean`, `RelativeBing.lean`, `RelativeFacts.lean`, `NullStarLikeRel.lean`, `StarLikeChart.lean`;
- `IdealStageShrink.lean` (charts, `piece_subset_chart`);
- the targets of scopes `ideal_step_one`, `ideal_step_two`, `ideal_lemma81`; `IsDiskHeight`; the `boxHeight` lemmas;
- Freedman lines 2400–3110;
- `SPEC.md` §6–§7 and `RestrictHomeoTarget`, `BranchWhTarget`, `IdealHolesTarget` (statements only, read for alignment, not reviewed).

**Argument only:** B.1, MINOR 4, MAJOR 1 and 3, the straightening, B.4, C.3.

**Not checked:**
- the proofs of the leaves cited as proved;
- whether `truncEdge 2` is a constant-direction longitude in `tubeChart` coordinates;
- that a neighbourhood of hole and disk embeds under the placement (the margin argument is heuristic);
- connectedness of `X_c − q_c B`;
- the exact text of the new targets after `658aa4093`.

## Scratch files

All in `/private/tmp/claude-502/review-stepthree/`; logs and source snapshots are in `logs/`.

| File | sha256 |
|---|---|
| `RelLevelReview.lean` | `30f884dde4c229e65f830e0f5f290762972d032332271d160870aec7c1ca39af` |
| `RelLevelOctober.lean` | `a9eb8ec4c73497e65064b78f7760c7b4a2fc1075640287d5c2691d4e5ffe2b19` |
| `RelLevelPair.lean` | `27303ce33869a27bbc6d15b2c71c80c31c1117ed6841c8fde91ff2bdc3ea9e66` |
| `run.py` (watchdog runner, 240 s / 8 GiB) | `a6e7159f838ac1ca5e945000da49dc26f8888e5ab893ff3e3d3f0d9045583fbb` |
