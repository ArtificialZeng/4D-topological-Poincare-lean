# DS-069 COMPLETE — nullity of the original threaded disk images in the actual prototype quotient

**Scope**: `research/git_deepseek/DS-069-threaded-quotient-image-nullity/ThreadedQuotientImageNullity.lean`,
namespace `Poincare4D.BingShrinking.Whitehead.ThreadedQuotientImageNullityContract`, importing the fixed
contract `ThreadedQuotientImageNullityContract` (C specification `25cb9d15`).  Packet: integration
`7e440e3c`.  DS068 (`3dad705e`) is reused, not reproved; Claude's original `levelCollapse`/`placedDisk`
inputs are fixed and untouched.

## Actual compiler result (official Lean 4.35)

```
python3 …/DS-069-threaded-quotient-image-nullity/compile.py ThreadedQuotientImageNullity
→ ThreadedQuotientImageNullity EXIT 0
→ build/ThreadedQuotientImageNullity-001.json: exit_code 0,
  source_sha256 = 69d132bd11db846d1c7c35dc4e79529b8b11ff48d6874222ffb9bb395f4b8885
```

## Delivered terminals (both on `[propext, Classical.choice, Quot.sound]` only)

For **every** original family satisfying the existing `FamilyInput` — the actual all-gap `TaggedOutput`,
`0 < ε v`, `0 < κ v` and `ε v + κ v < (1/3)^(|v|+1)` — the original `θ` family is preserved:

1. `uniform_threaded_image_nullity_checkpoint` :
```lean
∀ W θ ε κ, FamilyInput W θ ε κ → ∀ η > 0, ∃ N, ∀ v, N ≤ v.length →
  ∀ x ∈ placedDisk v (θ v), ∀ y ∈ placedDisk v (θ v),
    dist (levelCollapse x) (levelCollapse y) < η
```
Proof: `placedDisk_spatial_subset` (from `placedDisk_spatial_mem`) puts the whole disk in `rotStage |v|`;
DS068 `uniform_infDist_eventually` at `η/4` bounds both spatial `infDist`s, and
`dist_collapseMap`/`collapseDist ≤ infDist + infDist` gives spatial distance `< η/2` (no compactness
argument is repeated).  Radially, `placedDisk_height_mem_window` (fed by the `TaggedOutput` fields
`gapHalfWidth v < W v`, `W v < gapHalfWidth v + ε v` and the extracted `SubinductionDisk`) puts both
heights in `Ioo (leftEndpoint v - (ε v + κ v)) (rightEndpoint v + (ε v + κ v))`, so their oscillation is
at most `gap_width v + 2(ε v + κ v) < 3·(1/3)^(|v|+1)`, which tends to `0` uniformly with depth.  The
product metric is `max` (`Prod.dist_eq`), hence the quotient distance is `< η`.

2. `finite_large_threaded_images_checkpoint` :
```lean
∀ W θ ε κ, FamilyInput W θ ε κ → ∀ η > 0,
  {v | η ≤ diam (levelCollapse '' placedDisk v (θ v))}.Finite
```
Checkpoint 1 at `η/2` gives `N`; every deep image has pairwise distances `< η/2`, hence diameter
`≤ η/2 < η` (`diam_le_of_forall_dist_le`), and the remaining words satisfy `|v| < N`, which is finite by
`CantorExit.finite_words_length_lt`.

## Honest limits

Original domains, metrics and maps are preserved; no nonempty-family, prescribed-rate, nullity or
local-flatness hypothesis is added, and no substitute family is chosen.  This supplies the
finite-large-elements datum for adjoining the original threaded-disk images to gaps/holes in the existing
countable-null extension/shrinking machinery.  It does **not** identify arbitrary signed/ramified designs,
prove image local flatness, α-ABH, Casson standardness, DET or the Poincaré theorem; a compact injective
quotient map is never reported as locally flat.
