# LEAD-R16-H2-E1-A1, continuation 4 (time box: 110 minutes) — ONE corrected layout on which A2 and A3 both hold

`COMMON_R16.md` stays binding (non-vacuity rule at its end). Same scope, new sub-scope `joint/` based on `a3_marked/`, prefix
`H2J`. Run 3 is accepted (gate AcceptH2CanonicalLayout): the canonical port carries A2 but its rounded inputs are EMPTY at the
pushed Q⁺ corner, so it cannot be the layout of the H2 frame.
LEAD DECISION on your question. The layout frozen for every downstream H2 leaf is the CORRECTED one: `H2J.jointLayout O B X`
(with its slabs, push and marks), DEFINED BY NAME — not `∃` — as the image of `canonicalLayout` under one slab-preserving
motion per index, with A2 by your transport and A3 by `a2_a3_of_reshaped_bands`. Until it is a closed definition, no
downstream leaf is credited.
DIRECTION for the global correction — avoid patching chart corrections across overlaps altogether. Every active ridge and
join of the canonical carriers is the common zero set of TWO GLOBALLY DEFINED depth functions with independent differentials
there (the fitted cut/height function of the push, and the collar coordinate of `boundaryCollar U` or the slab coordinate).
So: (i) a SIMULTANEOUS INWARD FIELD `v` near the ridge with `df v = 1` and `dg v = 1` exists globally, because that condition
is affine (convex) in `v`: local fields from your actual charts glue by a partition of unity with no compatibility condition;
(ii) the correction is the flow of `v` for the time given by your planar profile evaluated at the global depths,
`x ↦ flow v (s (f x, g x)) x`, which in the coordinates `(f, g)` IS your `diagonalChamferPush` — one formula along the whole
ridge, supported in `{f, g < width}`, fixing the four slabs and the complement of the collar if the width is below your
footprint clearance; (iii) the rim correction the same way with its regular height and unit descent direction; (iv) distinct
ridges and rims have disjoint closed supports for a small common width at each index (compactness), so the composition is a
single motion per index. If a pair of depths is NOT globally defined somewhere, say exactly where — that is the real residue.
Targets, in this order; stop one only at its strike limit; VACUOUS / NON-VACUOUS for every proved statement:
T1 (first 25 minutes). `H2JStatements.lean` (official compile) and `JOINT_PLAN.md`: the list of active ridges and rims of
    `canonicalLayout` at a general index with their two depth functions; the definition shape of `jointLayout`; the exact
    inputs still needed by `a2_a3_of_reshaped_bands`.
T2. The global simultaneous inward field and the flow-profile motion: `SlabPreservingMotion` at EVERY index (index zero
    first, then general), with the exact time-one carrier germs (quadrant ↦ rounded) along the whole ridge.
T3. `MarkedCollarSupply` on the corrected Y⁺ and Q⁺: marks, the three collars, the nonempty side, the product germ, the
    protected bands, the middle-height seed points; then `a2_on_joint`, `a3_on_joint` (frozen types) and the compiled
    inhabitants (`RoundedInput`, R2 and collar-band R3 data NONEMPTY at the corner that was empty).
T4. `CANONICAL.md` rewritten for `jointLayout` (what B1, B2, B3/D1 must use, by name).
Final message ≤ 15 lines: is `jointLayout` a closed definition; A2 / A3 on it PROVED non-vacuously or what exactly is open.
