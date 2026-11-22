# TRUTH — LEAD-R17-H2-FIT

No statement of this brief is marked UNREVIEWED. The checks below were run on
the TYPE `SharpFittedPatches` (not on prose) before the R2 supplier was fixed.

## Which certificates are missing from the old fit?

| Role / index | What the type gives | Verdict |
|---|---|---|
| `yToward`, `qAway`, `qToward`, every index | fields `yt_eq`, `qa_eq`, `qt_eq`: each base is ONE coordinate ball | certified by the fields; no supplier certificate needed |
| `yAway`, index `i > 0` | `bottom_eq`, `lower_clear`, `yAway_extends` force `bottomExtra = some E` with `E` disjoint from the resident ball | certified by the fields for EVERY fit of the type: `Poincare4D.H2N.fit_positive_away_clearance` (compiled, `H2NFitR2`; it takes an arbitrary `D`, no choice property) |
| `yAway`, index `0` | `yAway_extends` is vacuous (`first 0 = 0`); two touching balls allowed | NOT certified: the accepted refutations `zero_fit_allows_touching_away`, `zero_fit_allows_singular_away_slab` stand |

Hence ONE certificate, `i = 0 → bottomExtra = none`, is put into the R2
existence statement `sharpFittedPatchesR2_at` (together with the accepted
squeeze scale `D.b = (designedFit O i).b`, which the reused smooth track,
raw motion and slab depth read). Nothing else is missing.

## Degenerate inputs tried

- Index 0, role `yAway`: certificate present (`designedFitR2_zero_no_extra`);
  the wall there is inhabited (`away_zero_frontier`,
  `joint_slab_wall_residentR2_zero_away`), so the R2 product read
  `joint_slab_wall_product_readR2` is not vacuous at index 0.
- Index 1: the A2 enlargement clause is witnessed by `(D 1).yAway_extends`
  for every fit family (`short_yAway_enlargesOf`).
- Old layout as an instance: `jointLayoutOf (designedFit O) = jointLayout O`
  by `rfl` (also slabs and push), so the parametric construction is a strict
  generalisation, not a variant.

Verdict: the R2 supplier statement SURVIVES (inhabited at every index by
`sharpFittedPatchesR2_at`, compiled).
