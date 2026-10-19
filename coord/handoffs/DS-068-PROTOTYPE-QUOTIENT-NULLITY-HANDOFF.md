# DS-068 COMPLETE — nullity of the actual prototype upper-box images

**Scope**: `research/git_deepseek/DS-068-prototype-quotient-nullity/PrototypeQuotientNullity.lean`,
namespace `Poincare4D.BingShrinking.Whitehead.PrototypeQuotientNullityContract`, importing the fixed
contract `PrototypeQuotientNullityContract` (source/object bank `176c5ec7`).  Packet: integration
`7619d1f8`.  Claude's actual quotient inputs (`e87e3f26`, `d0f34895`, `99bfc7f3`) are consumed, not
rebuilt; DS067 (`7939e71b`) is untouched.

## Actual compiler result (official Lean 4.35)

```
python3 …/DS-068-prototype-quotient-nullity/compile.py PrototypeQuotientNullity
→ PrototypeQuotientNullity EXIT 0
→ build/PrototypeQuotientNullity-001.json: exit_code 0,
  source_sha256 = fb930abacc7abb95e52507eaefcd07124411e475a095150e165790ffdedbdf37
```

## Delivered terminals (both on `[propext, Classical.choice, Quot.sound]` only)

1. **Checkpoint 1 — uniform nullity by depth.**
```lean
theorem uniform_upper_box_nullity_checkpoint : UniformUpperBoxNullityCheckpoint
```
Supporting lemma `uniform_infDist_eventually`: for every `η > 0` there is `N` with
`infDist p whSpatial < η` for all `p ∈ rotStage n`, `n ≥ N`.  Proof: otherwise arbitrarily deep stages
carry points at distance `≥ η`; compactness of `rotStage 0` (`IsCompact.tendsto_subseq`) gives a limit of a
deep subsequence, every stage is closed (`isCompact_rotStage _ |>.isClosed`), so the limit lies in
`whSpatial` and `infDist · whSpatial = 0`, contradicting the closed condition `η ≤ infDist · whSpatial`
preserved in the limit.  No convergence rate is claimed.

Then for `v` with `max N₁ K ≤ |v|` and `x, y ∈ upperBox v`:
* spatial: by `dist_collapseMap` and the literal `min` formula
  `collapseDist ≤ infDist a whSpatial + infDist b whSpatial < ε/8 + ε/8 = ε/4`;
* radial: `x.2.1, y.2.1 ∈ closedGap v = Icc (leftEndpoint v) (rightEndpoint v)`, so
  `dist ≤ rightEndpoint v - leftEndpoint v = (1/3)^(|v|+1) < ε/4` (DS045 `gap_width`);
* the product metric is `max` (`Prod.dist_eq`), so the quotient distance is `< ε`.

2. **Checkpoint 2 — finitely many large images.**
```lean
theorem finite_large_upper_boxes_checkpoint : FiniteLargeUpperBoxesCheckpoint
```
Apply checkpoint 1 with `ε/2`, giving `N`.  Each image `levelCollapse '' upperBox v` with `N ≤ |v|` has
pairwise distances `< ε/2`, hence `diam ≤ ε/2 < ε` (`diam_le_of_forall_dist_le`), so it is not in
`{v | ε ≤ diam …}`.  Thus that set is contained in `{v | |v| < N}`, which is finite by the imported
`CantorExit.finite_words_length_lt`.

## Honest limits

This is prototype-quotient shrinking data only (finite-large-elements input for the actual prototype
quotient upper-box family).  It is **not** the signed/ramified actual `α`, and a compact injection is
**not** treated as locally flat.  Threading-disk image nullity can later reuse the same estimate with
the author's exponentially small radial thickening.  The complete signed/ramified identification, α-ABH,
flatness, Casson standardness, DET and the proper product remain open.
