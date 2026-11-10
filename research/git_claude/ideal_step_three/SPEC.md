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
| H1 | holes in the quotients: `α₁ B_i` pairwise disjoint, saturated (nullity before `α₂` is NOT claimed; correction after `REVIEW-H1H2-20261110.md`, NOTE 3); `E_i` pairwise disjoint, closed, null; the quotient `α₃` exists | `closedHole_saturated`, `hole_disjoint`, `idealDiskNull_holds`, `compactQuotient_holds` |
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

## 6. Correction to §3 (lead, 2026-11-10, found while preparing H8; before the route review arrived)

**§3 as written is wrong in one point.** With the level copies crushed only in slabs `|t - c_±| ≤ η`, the quotient
`X_mod` is NOT a cone on `S³ / (Wh₊ ⊔ Wh₋)` near the image of the hole: at the inner level `c₊ - η` the same
transition between crushed and uncrushed levels reappears that the face had (the lines over the points of one
continuum merge), so no cone structure passes through it. Freedman's Stage 2 (p. 430) uses the product structure
on the WHOLE of `α₁(B) - ∂α₁(d)` (Addendum C on a half-open product), not on a slab.

Corrected model. Let `κ : N°/D ≃ Cone°(∂N)` be a cone structure on a neighbourhood of `B ∪ D` after crushing the
one disk `D`, in which `B` is a closed star (`B/∂D` is the closed cone on the solid torus
`T = ∂B - (open neighbourhood of the longitude)`, which contains the two end faces; Freedman: "the closed cone on
`S¹ × D²` with two disjoint generalized Whitehead decompositions divided out at the base"). Let `𝒲` be the
decomposition of `∂N` given by the radial images of the continua of the two faces. Then

* `𝒢_mod`: `D` and all radial copies `κ⁻¹ (Δ × {λ})`, `Δ ∈ 𝒲`, for ALL normalized radii `0 < λ ≤ λ₁`
  (`λ = 1` on `∂B`, `λ₁ > 1`). Near the apex the radial copies are small, so the relation is closed.
* `X_mod` is, for radii `< λ₁`, the cone on `∂N / 𝒲`, and `E_mod` is the closed star over the image of `T`.
* (C′) is as before but in cone coordinates: the "level" is the normalized radius, the charts are
  (Step 1 chart of a sub-tube of a face) × (radius window) composed with the radial parametrization
  `(v, λ) ↦ κ⁻¹ (z(v), λ q_B (z(v)))` of the cone over the face. The windows avoid `λ = 1`; tapering is needed
  towards the face (`λ → 1`, both sides) and towards the apex (`λ → 0`, where everything is small).
  Verticality of the rays near the faces is NOT needed.
* (M) reduces to: a cone structure `κ` on `N°/D` in which `B` is a closed star with a continuous positive radius
  on the directions of `T` ("the hole with its disk is a red blood cell, recursively star-like"). Plan: (M1) the
  round model `D_std = {|u| ≤ 1, v = 0}`, `B_std = {(|u| - 2)² + |v|² ≤ 1}` in `ℂ²`, where the rays are the segments
  to the nearest point of the convex disk and `B_std` is a union of such segments (its normal cross-sections are
  round balls through the edge point); (M2) a homeomorphism of triples from a neighbourhood of `B ∪ D` in the
  capsule frame onto the round model, built on the October flat chart `flatChart` of the lifted spanning disk
  (`WhiteheadSpanningDiskFlat.lean`), in whose coordinates the hole is `{|ζ ∓ 1| ≤ ρ(s)} × [c₋ - m, c₊ - m]`
  along the sides because `boxHeight` vanishes near the edge of the spanning domain.

Leaves H3, H6, H8 of §4 are to be read with this correction; H1, H2, H5 and the conditional assembly are not
affected.

## 7. Notes for (E′) and for the use of the level criterion (lead, 2026-11-10; arguments, nothing proved)

**(E′) in two stages.** `b = b₂ ∘ b₁`, `b₁ : X_c → X₁ / α₁(D_i)` (the remaining elements of Wh), `b₂` (the other
disks).

* Smallness at the faces in `X_c`. An element at a level `t` close to `c₊` lies in `p_k × {t}` for a tube `p_k` over
  `e, 1, 0^k` with `k = k(t) → ∞` as `t → c₊`; the same tubes cut out the face decomposition, so
  `diam q_c (p_k × {c₊}) → 0` uniformly, and by uniform continuity of `q_c` the straddling pieces
  `p_k × cellN (e, 1, 0^k)` of large depth have small images (their part inside the hole has height `≤ pad_k → 0`).
  For a fixed `k` this is false: the image of a straddling piece is as long as the tube.
* For `ε` take a depth `n₀ > |e|` beyond which the straddling pieces are `ε`-small in `X_c`. Every other piece of
  depth `n₀` misses `B_i` (a cell of a longer word meets the closed gap of `e` only at an end level). The
  homeomorphisms of `diskShrink_holds` (supported in a stage, preserving its components, fixing `D_i`) restricted to
  the pieces which miss `B_i` are the identity on `B_i ∪ D_i`, descend to `X_c`, and shrink the elements in those
  pieces. This needs the relative Bing criterion on `X_c` directly (`nearHomeomorphismRel_of_shrinkableRel`), not
  `ShrinksInside`: `ShrinksInside (stage4 P) (D_i ∪ B_i)` is false.
* `b₂`: the images of the other disks in `X₁ / α₁(D_i)` are a null family of star-like charted sets
  (`idealLemma81_holds`, restriction to an open set missing `α₁(D_i)`, `starLikeEmbed_holds`), disjoint from the
  image of `B_i` (`idealHolesTarget`, clause 3); Theorem 7.2 relative to that image.

**Setwise invariance in (C′).** `NearHomeomorphismRel a A` gives agreement on `A` only. Apply the level criterion
twice, on the compact subspaces `q_c (B_i)` and `X_c - int q_c (B_i)`, each relative to their common frontier (where
`a` is injective), and glue the two homeomorphisms along the frontier. Then `a′ (q_c B_i) = a (q_c B_i)`.
The frozen `relLevelStagesTarget` is generic enough for both applications.

## 8. After the independent route review (lead, 2026-11-10; record `REVIEW-STEP3-ROUTE-20261110.md`)

Verdicts of the reviewer: `relLevelStagesTarget` PASS_WITH_SCOPE; route SOUND_WITH_GAPS (three MAJOR gaps with
fixes, no BLOCKER). Adopted changes; nothing below is proved unless it says so.

* **(C′) uses a pairs form of the level criterion.** New frozen target `relLevelPairTarget`
  (`source/RelLevelPairTarget.lean`): the chart hypotheses of `relLevelStagesTarget`, a closed `C` with
  `frontier C ⊆ A`, conclusion `e '' C = f '' C`. One application with `C = q_c (B_i)`; the two applications and the
  gluing of §7 are withdrawn. `relLevelStagesTarget` stays frozen as it is and is the case `C = ∅`.
* **Outer end of the model.** The radial copies are crushed for `0 < λ ≤ λ₁`. The outside window of a chart has its
  upper taper range in `(λ₁, λ₁ + γ(ε)]`, where there are no elements; `γ(ε) ≤ γ₀` for a fixed margin `γ₀`, the cone
  coordinates extend beyond `λ₁ + γ₀`, and the fixed set `A` does not contain the shell `λ₁ < λ < λ₁ + γ₀`.
* **Level maps of the charts are piecewise linear, not affine** (as `winH` in Step 1): inner model range
  `[-1/2, 1/2]` onto the range to be shrunk, both taper ranges compressed (towards the face: into the zone where the
  radial copies are small in `X_c`; towards the apex or beyond `λ₁`: into a thin range).
* **(E′), correction of §3.** The sentence "They miss `B_i`" is false for one fibre of `b`: the class of `D_i` in
  `𝒢_act` is `D_i` with its hairs, and in `X_c` it is a nondegenerate fibre through the point `[D_i] ∈ q_c (B_i)`.
  The fibres of `b` are injective on `q_c (B_i)` but one of them meets it. So (E′) is proved with the
  `diskShrink_holds` homeomorphisms (they fix `D_i` pointwise) restricted to the pieces of a depth `n₀` which miss
  `B_i`; `n₀` is taken with `1.2 · 3^{-n₀} < δ_i`, so that the hairs lie in such pieces. Clause 3 of
  `idealStepTwoTarget` is not applicable to the other disks relative to the image of `B_i` (that image contains the
  edge point); the second stage `b₂` uses Theorem 7.2 on the quotient by the one disk `D_i`.
* **(M2) margin.** A chart of a neighbourhood of hole and disk needs its own injectivity argument (the thin
  `flatChart` only covers an `η`-ball): in the capsule frame the hatch of the other sheet lies inside `V` at a height
  `≥ δ_i` from `J`, so the neighbourhood reaches beyond the faces by less than `δ_i` and is thinner than `δ_i` at the
  hatches.
* **Leaves added to §4.** H5′ `relLevelPairTarget` (generic; frozen). H3a: charts through a closed quotient map (a
  closed quotient map restricted to a saturated open set on which it is injective is an open embedding). H3b:
  smallness of images of deep pieces under a map constant on the classes of a piece system. H8a: the nearest-point
  cone structure of a compact convex disk (M1). H4b: Step 2 on the quotient by one disk.
* **Risk added to §5.** (C′) is the first use of the level move with nondegenerate fibres in charted level sets
  (Step 1 used the local move only); H6 is the first test of that interface.

## 9. Design of the tube side and of the cone chart (lead, 2026-11-10; design only, nothing proved)

Facts read off the proved October/November files (not re-proved here):

* `stepMap st = gaugeH s ≫ twistH ≫ tubeChart ≫ conjH ≫ rotC ≫ affH`, `pathMap (q ++ [st]) = pathMap q ∘ stepMap st`;
  `gaugeH`, `twistH` keep `‖w‖`. So `lift4 (pathMap p)` is a product chart of the hole:
  `closedHole e p = lift4 (pathMap p) '' {‖w‖ ≤ 2, h ∈ closedGap e}`, a bundle of convex cylinders.
* `tubeChart` is defined by formulas valid for every cross-section point (`tubeChart_arcI`, `_arcIII`, `_hookA`,
  `_hookB`); its source contains `‖w‖ < 3`. The clasp disk meets the tube of radius `R ≤ 2` exactly in the radial
  annulus `{(u, r · collarNormal u)}` and the two hatches (`spanMap_collarMap`, `collarTau`,
  `spanDomain_inter_preimage_spanClosedTube`); the edge of the truncated disk is `u ↦ (u, 2 · collarNormal u)`.
* `IsDiskHeight`: `θ = gapCentre + boxHeight W` off the hatch interiors, `θ = gapCentre` on `truncEdge 2`, hatch
  heights at a positive distance from `closedGap e`, `gapHalfWidth e < W`.

**Tube side (used by H3, (C′), (E′)).** In the coordinates `(φ, h, w)` of `lift4 (pathMap p)` let
`x₀ φ = (φ, gapCentre e, 2 · ν φ)` be the point of the edge longitude over `φ` (`ν` = `collarNormal` transported by
`gaugeH`, `twistH`). The **cone over the faces is the fibrewise homothety**
`hom λ (φ, h, w) = (φ, m + λ (h − m), 2ν + λ (w − 2ν))`, `Γ± (X, λ) = lift4 (pathMap p) (hom λ X₀)` for a face point
`X = lift4 (pathMap p) X₀`. The hole is convex in each fibre, so `Γ± (X, λ) ∈ B ⟺ λ ≤ 1`; for `λ → 0` the points tend
to the edge longitude uniformly. The model decomposition is: `D_i`, and the radial copies `Γ± (Δ, λ)`,
`0 < λ ≤ λ₁`, of the elements `Δ` of Wh in the two faces. No strip coordinates and no flat chart are needed for the
definitions of `X_c`, `X_mod`, `a`, `b`, nor for (C′) and (E′): the level charts of (C′) are
`q_c ∘ lift4 (pathMap p) ∘ hom (window t) ∘ (placeChart r st at the face level)`.
`λ₁ − 1` is small: the copies beyond the face stay inside `V × (J + small)` and miss the hatches.

**Cone chart (M), only for the last step** (a star-like chart of the image of the hole in `X_mod`). Rays: on the tube
side the straight segments from `x₀ φ` in the fibre (coordinates `(a, n′, h′)`: `a` inward along `−ν`, `n′` along
`iν`, `h′ = h − m`); over an interior point of the disk the straight segments in its normal plane (strip
coordinates `(n, h′)`, `Π (s, t; n, h) = ((s : Angle), h, (t + i n) · WI s)`). Radius: the cylinder gauge
`N = max (|h′| / j, ‖(a₊, n′)‖ / 4)` (`j = gapHalfWidth e`); then both faces are exactly at `N = 1` and the hole is
the star `{N ≤ q_B}`, `q_B ≤ 1`, `q_B = 1` on the directions through the faces. Base of the cone: the level set
`{N = ρ₀}` for a small `ρ₀`, a compact subset of `Ambient`. Two descriptions, in tube coordinates near the edge
longitude (`‖w‖ < 2 + ε′`, both sides) and in strip coordinates over the rest of the disk, which agree on the
overlap by the **fibre formula** (FF)
`tubeChart (u, r ν u + n′ i ν u) = Π₃ (κ (u, r); − wtr n′ / ‖WI‖)`, read off piece by piece from `tubeChart_arc*`,
`tubeChart_hook*`.
Injectivity (INJ) of the combined parametrization: tube–tube by injectivity of `tubeChart`; tube–strip and
strip–strip collisions have angles differing by `2π`, so they sit at the clasp: there the heights differ (clasp
margin; hatch clearance against the fat fibres near the edge, which reach beyond the faces by less than
`W − gapHalfWidth` and less than the hatch clearance); a compactness lemma (the thin normal fibres over points far
from the edge and the hatches miss the tube of radius `2 + ε′`) replaces new numerics beyond `R = 2`.

Order of work: H3 (definitions on the tube side, quotients, generic lemmas H3a/H3b) → (E′) → (C′) → (M) → H9.

## 10. State and proof plans after the tube side (lead, 2026-11-10 evening; plans only where it says so)

**State.** Frozen: `idealHoleConeTarget` (H3: `lonW`, `holeHom`, `holeRay`, `faceModel`, `HoleCRel`, `HoleModRel`,
quotients), `idealHoleETarget` (E′), `idealHoleCTarget` (C′), `idealHoleMTarget` (M), `idealStepThreeTarget`.
Probe drafts which compile on the three standard axioms (NOT official; both targets under independent review):
`dev/drafts/IdealHoleCone.lean.draft.txt` (H3, 914 lines), `dev/drafts/IdealHoleE.lean.draft.txt` ((E′), 866
lines), `dev/drafts/IdealStepThreeReduce.lean.draft.txt` ((E′) ∧ (C′) ∧ (M) ⟹ Step 3). Open: (C′) and (M).

**Plan for (C′)** (`relLevelPair_holds` with `X = Xc`, `Y = Xm`, `f = a` the factor of `qm` through `qc`,
`C = qc '' holeSet`, `A = frontier C`).
* Charts, one per face (top/bottom), side (inside/outside), tube `p ++ r` of depth `K` along the branch below `p`
  and first step `st` below it: `levelProd (placeChart r st) h` (the 3-dimensional chart of Step 1 in the
  coordinates of the tube `p`, times a piecewise linear level map `h`), then the cone map
  `(φ, τ, w) ↦ holeHom s m τ (φ, c, w)` (an `OpenPartialHomeomorph` on `τ > 0`), then `lift4 (pathChart p)`, then
  the inclusion of `coreU` into the core, then the chart of `qc` on the open set of singleton fibres
  (`quotientChart_holds`).
* Level maps through `(-1, a₀), (-1/2, a₁), (1/2, a₂), (1, a₃)`: inside `(λ_lo/2, λ_lo, 1 − δ, 1 − δ/2)`, outside
  `(1 + δ/2, 1 + δ, lam₁, lam₁ + γ)`.
* Fibres of `a`: `qc` of the radial copy of a face element at a ratio `λ ≠ 1`. Inner range: first alternative (the
  next tube lies in `placeChart r st '' levelTube (1/64)`, the 3-dimensional content of `piece_subset_chart`).
  Taper ranges: second alternative. Ratios within `δ/2` of `1` or below `λ_lo/2`: third alternative.
* Smallness: `pieceSmall_holds` for the sub-system below `p` with the compact parameter `λ ∈ [0, lam₁]` and the
  map `(λ, v) ↦ qm (holeRay λ (v, c))` (uniform smallness of the copies of deep tubes in `Xm`); the same with `qc`
  at `λ = 1` (`face_small_branch` of the (E′) draft); uniform continuity for the zones near the face, the apex and
  beyond `lam₁`.
* Disjointness from `A`: inside charts lie in `qc` of the open set `{open tube of p} × {open gap}` (open in `Xc`,
  inside `C`); outside charts miss `C` (heights beyond the gap; `C` closed).

**Plan for (M).** In the unrolled strip coordinates `(s, y, t + i n)` (October `flatShear`, `angleCover`) the disk
is the planar region `truncDisk 2` (`y = n = 0`). Rays: over an interior point of the disk the straight segments in
the normal `(n, y)`-plane; over an edge point `L̃ u` the straight segments, in tube coordinates, into the half space
of the cross-section of the tube on the side of the hole (`holeHom` towards the longitude). Radius: the cylinder
gauge `max (|h′|/j, ‖(a₊, n′)‖/4)`; both faces at radius `1`. Inputs still to be proved:
* (FF) `tubeChart (u, r ν u + n′ i ν u) = Π₃ (κ (u, r); − wtr n′ / ‖WI‖)` for all `r`, `n′`, by the four cases
  `tubeChart_arcI`, `_arcIII`, `_hookA`, `_hookB` (`ν = collarNormal`);
* (INJ) injectivity of the strip chart on (the tube of radius `2 + ε′`) ∪ (thin normal fibres over the disk):
  `exists_clasp_margin`, the hatch clearance, and a compactness lemma (thin fibres over points far from the edge
  and the hatches miss the tube of radius `2 + ε′`);
* the outer collar of the truncated disk in the strip plane given by `κ (u, r)`, `2 − ε′ < r ≤ 2`, is a planar
  neighbourhood of the edge (from the openness of the tube, (FF) and local injectivity);
* the cone chart `K : U → Cone Z` constant exactly on the classes of `𝒢_mod`, `Z` the quotient of the base by the
  radial projections of the face elements (`compactQuotient_holds`, `coneMap_holds`), and the induced chart of the
  model quotient.
