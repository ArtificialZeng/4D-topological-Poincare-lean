# Step 3 of Freedman §8 for the ideal path design — route specification (lead, 2026-11-10)

Status: **specification only. Nothing in this file is proved.** It fixes the route for row I6c of the lead plan
(`integration coord/lead/LEAD_PLAN-20261110.md` §4b) and records why. The original theorem is INCOMPLETE.

## 1. What Step 3 has to deliver

Notation (all proved objects): path design `P`, disk family `θ`, compact core `X = ↥coreK`, a Step 1 map `π`,
`α₁ = restrictPiece π coreK : X → X₁`, a disk quotient `α₂ : X₁ → X₂` (`idealStepTwoTarget`, frozen).
For an index `i = (e, p)`, `p ∈ P e`:

* `B_i = closedHole e p = V × J`, `V = pathMap p '' stageT`, `J = closedGap e = [c₋, c₊]`;
* `D_i = placedDisk p (θ e p)`; `D_i ∩ B_i` is the edge longitude at the height `gapCentre e`; the two hatches of
  `D_i` are meridian discs of `V` at heights outside `J`, at distance `≥ δ_i > 0` from `J` (clearance clause of
  `IsDiskHeight` for `w = []`, `v = e`);
* the elements of Wh in `B_i` lie in the two end faces `V × {c₋}`, `V × {c₊}` (`closedHole_saturated`,
  `same_height`) and contain no point of a disk (`no_disk_at_gap`).

`E_i = α₂ (α₁ (B_i))`. Step 3: the quotient `α₃ : X₂ → Y` by the family `{E_i}` is approximable by homeomorphisms
relative to the image of the collar. With the October Theorem 7.2
(`nearHomeomorphismRel_of_countableNull_of_starLike`) this needs:

1. `{E_i}` closed, pairwise disjoint, null (easy: saturation of the holes, `hole_disjoint`, `small`);
2. the quotient `α₃` (generic `compactQuotient_holds`);
3. **a star-like chart (`StarLikeChart`) of every `E_i` in `X₂`** — the content of Freedman's four stages
   (pp. 429–430).

## 2. Why the end faces force Addenda C and E

`α₁ (V × {c₊}) = V / Wh₊` is not a manifold (`Wh₊` is the generalized Whitehead decomposition of `V` cut out by the
design along the Cantor branch of `c₊`). So no homeomorphism of pairs `(X, B_i) ≅ (X₁, α₁ B_i)` exists, and a
cone structure through `E_i` cannot use the vertical lines of the model: the lines over the points of one continuum
`Δ × {c₊ - s}` all end at the single face point `[Δ]`. The lines through the face have to be the lines of a
**bicollar** `(V / Wh₊) × (-η, η) ↪ X₁` of the crushed face. Its existence is Theorem 7.4 with Addenda C (inside
the gap: only the face level carries elements) and E (outside: elements at the Cantor levels accumulating at the
face). Freedman's Corollary 7.1 (agreement on a closed set over which the map is a homeomorphism) rests on the
majorant shrinking principle (Edwards–Kirby) and is NOT available; every use is replaced by a direct relative
shrinking statement.

## 3. Route: compare with a model decomposition

Fix `i` and `η < δ_i`, `η` smaller than the padding of the cells next to the gap. In the core `X` consider three
decompositions (closed equivalence relations; the quotients exist by `compactQuotient_holds`):

* `𝒢_c`: the continua of Wh in the two end faces of `B_i`, and `D_i`. Quotient `q_c : X → X_c`.
* `𝒢_act`: all elements of Wh and all disks (with their hairs). `X / 𝒢_act = X₂`.
* `𝒢_mod`: `D_i` and all level copies `Δ × {t}`, `Δ ∈ Wh_±`, `|t - c_±| ≤ η` (product decomposition in the two
  slabs around the faces). `X / 𝒢_mod =: X_mod`.

Both `𝒢_act` and `𝒢_mod` are coarser than `𝒢_c`; let `b : X_c → X₂`, `a : X_c → X_mod` be the induced maps
(`exists_factor`).

**(E′)** `b` is approximable by homeomorphisms which agree with `b` on `q_c (B_i)` (and on the collar). Elements of
`b`: the continua of Wh off the two face levels, and the other disks. They miss `B_i`. Near the faces they are small
in `X_c` (upper semicontinuity at the crushed face), so only finitely many pieces have to be shrunk, by the Step 1
and Step 2 homeomorphisms restricted to pieces which miss `B_i`. This is Addendum E in a relative form, with the
other disks added.

**(C′)** `a` is approximable by homeomorphisms `a′` with `a′ (q_c B_i) = a (q_c B_i)` and `a′ = a` on the faces and
off the two slabs. Elements of `a`: level copies at levels `≠ c_±`. The shrinking homeomorphisms are the level
moves of Theorem 7.4 (`exists_levelMove`: lift, twist, compression), charted on the sub-tubes of `V` times level
windows which do not contain `c_±`, tapered towards the face (windows of height `→ 0`, deeper sub-tubes); each is
supported inside `B_i` or outside it, so `B_i` is preserved as a set. Near the face the level copies are small in
`X_c`. This is Theorem 7.4 with Addendum C on both sides, as a statement about pairs.

Then `Θ = b′ ∘ a′⁻¹ : X_mod ≃ₜ X₂` carries `E_mod := a (q_c B_i)` onto `E_i`, so a star-like chart of `E_mod` in
`X_mod` gives one of `E_i` (`starLikeSubtype_holds`, clause 2).

**(M)** A star-like chart of `E_mod` in `X_mod`. Here everything is explicit:

* Pull the picture back to the capsule frame of `p` by `lift4 (placeMap q st)` (injective and open on the frame,
  `idealPlacement_holds`): `V` becomes the standard clasp tube, `D_i` the graph `heightLift θ '' truncDisk 2`.
* Straighten the disk by a homeomorphism which preserves every vertical line, is the identity on
  `V × [c₋ - η, c₊ + η]` and carries the graph of `θ` to the graph of a fixed piecewise linear profile (possible
  because the hatch heights keep the distance `δ_i > η` from `J`).
* For the standard red blood cell (solid torus × interval with a disk on a longitude at mid height) build the
  mapping cylinder coordinates of Freedman's Stage 1 (p. 429): a 4-ball `N ⊇ B ∪ D`, rays from `∂N` to `D`,
  vertical in the two slabs, `B` a union of rays ending on `∂D`. Crushing `D` gives a cone on `∂N = S³`; the
  product decomposition in the slabs is a product along the rays, so the quotient is the cone on
  `Z = S³ / (Wh₊ ⊔ Wh₋)` and `E_mod` is the closed subcone over `(V / Wh₊) ⊔ (V / Wh₋)`:
  `q = q₀ · 1_F`, upper semicontinuous.

Only `Wh_±` as abstract closed decompositions of the solid torus enter (M); the Whitehead geometry enters (C′) only.

## 4. Leaves (statement first; each one frozen and compiled before its proof; interfaces reviewed first)

| Leaf | Content | Depends on |
|---|---|---|
| H1 | holes in the quotients: `α₁ B_i` pairwise disjoint, saturated, null; `E_i` pairwise disjoint, closed, null; the quotient `α₃` exists | `closedHole_saturated`, `hole_disjoint`, `idealDiskNull_holds`, `compactQuotient_holds` |
| H2 | the 3-dimensional decomposition `Wh_c` of a tube along a Cantor branch as a closed relation; the face levels of a hole are such branches (`c₊`: address `e,1,0,0,…`; `c₋`: `e,0,1,1,…`) | `IsPathDesign`, `wordMap` |
| H3 | `X_c`, `X_mod`, the maps `a`, `b` | `compactQuotient_holds` |
| H4 | (E′): relative shrinking of the continua off the face levels and of the other disks, fixing `B_i` | Step 1 and Step 2 machinery; a version of `ShrinksInside` with infinitely many pieces accumulating at the face |
| H5 | a relative, one-sided form of the level criterion `nearHomeomorphism_of_levelWhiteheadStages` (fibres near the fixed set are small; the others lie in charted level sets) | October `LevelStages.lean` |
| H6 | (C′): charts for the level copies in the slabs (product charts `placeChart × affine level`), `hvert`, `hslab`, tapering | H5, `exists_levelMove`, `piece_subset_chart` |
| H7 | straightening of the disk in the capsule frame | `heightLift`, clearance |
| H8 | the standard red blood cell: mapping cylinder coordinates, the cone chart modulo the slab decompositions | explicit; `Cone`, `StarLikeChart` |
| H9 | Step 3: `StarLikeChart` of `E_i`; `α₃` approximable by homeomorphisms relative to the collar | H1–H8, Theorem 7.2 |
| H10 | assembly on the core (`nearHomeomorphismRel_comp₃`) and extension to the whole model (`Localization.lean`) | H9, `idealStepTwoTarget` |

Order of work: H1 (cheap, fixes the interface of `α₃`), then H5/H6 (the mathematical core: Theorem 7.4 in the form
actually needed), then H8 (the largest explicit construction), then H4, H7, H9, H10.

## 5. Risks

* H8 is long explicit four-dimensional geometry. A shorter description of the cone structure (for example through
  the two half-cylinders `D² × [m₀, c₊]` coned to a boundary point, fibrewise over the circle) should be looked for
  before coding.
* H5/H6: the October criterion is absolute and for charts covering all elements; the relative one-sided form needs
  its proof repeated with a tapering sequence of stages.
* H4: `ShrinksInside` asks for finitely many charted tori per stage; near a face there are infinitely many pieces.
  The finitely many large ones are shrunk, the others are small in `X_c`; this needs a direct use of the relative
  Bing criterion (`nearHomeomorphismRel_of_shrinkableRel`) on `X_c` instead of `ShrinksInside`.
* Type III (the central 4-cell) and the attaching region are not in the model at all; they belong to the adapter
  between the model and the handle (plan row I2).
