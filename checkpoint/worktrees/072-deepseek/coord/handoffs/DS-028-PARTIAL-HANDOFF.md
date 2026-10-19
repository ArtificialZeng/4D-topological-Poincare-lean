# DS-028 partial handoff — formal path concatenation

**Proof commits**: ACK `ea537a42`; time maps `e2c79d09` (receipt `DS-028-TIMEMAPS`, 23 declarations);
pieces and endpoint compositions `6a303d88` (receipt `DS-028-PIECES`, 20 declarations); lifted closed
cover `69b5abd2` (receipt `DS-028-LIFTEDCOVER`, 10 declarations).  **53 declarations**, all
author-compiled under official Lean 4.35 with the standard three axioms and no sorry.
**Environment**: `coord/handoffs/DS-028-environment.json` (the /tmp objects plus the recorded
formal_closed_pasting environment).
**Write scope**: `research/git_deepseek/DS-028-formal-path-concat/` only.

## What is proved

1. `TimeMaps.lean` — `atTime`, `timeReverse`, the closed halves `leftHalf`/`rightHalf` with
   closedness and the covering property, and the restricted doubling maps
   `doubleLeft : C(↥leftHalf, P × I)` (2t) and `doubleRight : C(↥rightHalf, P × I)` (2t−1).
2. `Pieces.lean` — `leftPiece`/`rightPiece` (the representatives reparametrised over the closed
   halves), the endpoint parameter maps `atZeroLeft`, `atHalfLeft`, `atHalfRight`, `atOneRight`, and
   the four endpoint compositions: `doubleLeft ∘ atZeroLeft = atTime 0`,
   `doubleLeft ∘ atHalfLeft = atTime 1`, `doubleRight ∘ atHalfRight = atTime 0`,
   `doubleRight ∘ atOneRight = atTime 1`.
3. `LiftedCover.lean` — the halves lifted to the family bundle's base, with closedness and
   `liftLeft ∪ liftRight = univ`.

## Exact remaining obligations (no mathematical gap identified)

1. ~~**BMR reindexing**~~ **DONE** (receipt `DS-028-REINDEX`, 9 declarations): `pullback_property` and `reindexBMR` (all eight fields); the earlier note below describes the pre-fix state.  (**was**: BMR reindexing (in progress, scratch `Reindex.lean`): reindex a
   `BundleMapRepresentative ξ η f` along a map `sub : C(A, B)` into its base, producing one over
   `pullback ξ sub`.  Seven of the eight fields are proved; the residual is `fibre_injective`, where
   the pullback-point property `x.property : x ∈ PullbackTotal` must be converted to the equality
   `sub x.val.1 = ξ.projection x.val.2` before rewriting (the `simpa only [PullbackTotal,
   Set.mem_setOf_eq]` attempt did not fire; the standard fix is to state the membership through
   `Set.mem_setOf_eq` at the hypothesis's introduction).
2. **Pasting application**: `glue_finite_closed_representatives` with `ι := Bool`,
   `ξ := FamilyBundle (P × I) M W`, `C := the lifted halves`, `f/R := the reindexed pieces`,
   `O := the UniformlyAgree source from hjoin`, `hcompat := the agreement clause of that witness`.
   The endpoint values then follow from the pasting's `∀ j x, S.toFun x = R j.toFun …` because
   `atTime 0` lands in the left half and `atTime 1` in the right.
3. **Time reversal endpoint laws** and the **germ-level terminal** `exists_formal_path_concat`
   (`Quotient.inductionOn` on both germs + `Quotient.sound` with the glued representative, and
   `reparam_comp` for the endpoint equalities).

## Endpoint assumptions (exact)

`hjoin : reparam H0 (atTime 1) = reparam H1 (atTime 0)` at the **germ** level, with
`atTime t : C(P, P × I)` defined as `p ↦ (p,t)`.  No compactness of `P`, no closedness of `X`, no
uniform pointwise parameter choice and no concatenation/path law is assumed; the endpoint equality
supplies the single spatial neighbourhood and the open source of the whole section (that is exactly
the `UniformlyAgree` witness used in step 2).

## Limits

No `d` homotopy equivalence or S2 claim from path concatenation alone.  No acceptance claimed.

## Deeper finding on the pasting step (round 240)

While wiring the pasting, a structural point surfaced that the packet's suggested route does not
state explicitly: `glue_finite_closed_representatives` takes the closed cover `C : ι → Set A` of the
**bundle's own base** `A`, and each piece's representative `R j` acts on
`PullbackTotal ξ (Subtype.val : C(C j, A))` — i.e. its total is the family total over `A`'s spatial
domain `W`, tagged by points of `C j`.

The pieces as defined here (`leftPiece F0'`, `rightPiece F1'`) are representatives over the
**parameter types `↥leftHalf` and `↥rightHalf`**, whose totals are
`PullbackTotal (FamilyBundle ↥leftHalf M W) …` — a **different type** from the pasting's
`PullbackTotal (FamilyBundle (P × I) M W) …`.

`reindexBMR` handles the base change **within a fixed parameter type**, so it does not by itself
transport a piece across this parameter-type change.  The missing piece is therefore a **bundle
transport** identifying `FamilyBundle ↥leftHalf M W` with the restriction of
`FamilyBundle (P × I) M W` to `liftLeft W` (and likewise on the right), i.e. a homeomorphism of the
totals over the identity of `W`, together with the induced map on `BundleMapRepresentative`.

This is bookkeeping over the compiled interfaces (the parameter inclusion `↥leftHalf → P × I` is an
open embedding onto `liftLeft`), not new geometry: the section, projection and fibre-injectivity
fields transport along it.  It was not completed within this session's remaining budget; the exact
statement needed is
`transportBMR : BundleMapRepresentative (FamilyBundle ↥leftHalf M W) η f →
  BundleMapRepresentative (pullback (FamilyBundle (P × I) M W) (subLeft)) η (f' )`
with `subLeft : C(↥(liftLeft W), (P × I) × W)` the inclusion and `f'` the piece's base read through
the inclusion.

## Status at handoff

* **62 declarations** compiled and audited across four receipts, standard three axioms, no sorry:
  the time maps (23), the pieces and endpoint compositions (20), the lifted closed cover (10), and
  the bundle-map reindexing (9);
* the pasting application, the time-reversal endpoint laws and the germ-level terminal remain, with
  the transport lemma above as the immediate next step;
* no mathematical obstruction was identified; the remaining work is bookkeeping of parameter types.

## Round 241 — transport attempt state

The transport was started (scratch `Transport.lean`): the parameter inclusions
`leftInto : C(↥leftHalf × W, ↥(liftLeft W))` and `rightInto` are written, and the total-space map
`totalIntoLeft : PullbackTotal (FamilyBundle ↥leftHalf M W) … → PullbackTotal (FamilyBundle (P × I) M W) (leftInto …)`
has its value and pullback proof written.  The residual is the continuity of these subtype-valued
maps: `Continuous.subtype_mk` leaves the product's topology metavariable unresolved, and the fix is
to state the components through named `Continuous` hypotheses (as was needed for the DS-027
`Gbundle`) rather than in one `exact`.

Given the remaining session budget, DS-028 is handed off with:

* **62 compiled, audited declarations** in four receipts (`DS-028-TIMEMAPS` 23, `DS-028-PIECES` 20,
  `DS-028-LIFTEDCOVER` 10, `DS-028-REINDEX` 9), all standard three axioms, no sorry;
* the exact remaining chain: `transportBMR` (the parameter-type transport, whose two half-inclusions
  and the left total map are already written) → the pasting application
  (`glue_finite_closed_representatives` with the lifted cover, the reindexed pieces and the
  `UniformlyAgree` overlap from `hjoin`) → the time-reversal endpoint laws → the germ-level
  `exists_formal_path_concat` via `Quotient.inductionOn`/`Quotient.sound` and `reparam_comp`;
* **no mathematical obstruction**: every step reduces to bookkeeping over the compiled interfaces,
  and the endpoint assumptions are exactly `hjoin` at the germ level.

No `d` homotopy equivalence or S2 claim; no acceptance claimed.

## Round 242 — transport progress

The two half-inclusions now compile in the scratch (the continuity was fixed by stating the pair
component-wise: `Continuous.subtype_val.comp continuous_fst` paired with `continuous_snd`, then
`Continuous.subtype_mk`).  The remaining residual is `totalIntoLeft`, where the piece total's first
coordinate has the piece's product shape (`↥leftHalf × W`) while `leftInto` expects exactly that —
the type annotation in the `C(...)` signature was written for the identity base map rather than for
the piece's own base; the fix is to apply `leftInto` to `z.val.1` with the piece bundle's base
projection made explicit.  This is the last elaboration item before `transportBMR` itself, which is
then the same eight-field pattern as `reindexBMR`.

## Round 243 — the total transport's remaining shape

The base maps `leftBase`/`rightBase : C(↥half × W, (P × I) × W)` now compile in the scratch, and
`totalIntoLeft`'s element must be `⟨(z.val.1, z.val.2.val), _⟩` — but the family total's **second**
coordinate is itself tagged by the parameter type: `FamilyTotal ↥half M W`'s elements carry a
`(↥half × W)` tag inside their `(z.2 : ((P') × W) × (M × M))`, whereas the full family total carries
a `((P × I) × W)` tag.  So the transport must rebuild the pair
`((leftBase … z.val.1).1, w, (m, y))` rather than reuse `z.val.2`, with the pullback equality
`(z.val.2.val.1.2) = z.val.2.val.2` carried along.

That is the last constructional item before `transportBMR`, and it is precisely the kind of
subtype-heavy rebuilding that consumed the DS-027 field proofs; the fix shape is the same
(state the pair components through named hypotheses, then `Subtype.ext` + `Prod.ext`).

## Final status at this handoff

62 audited declarations in four receipts; the transport's base maps compile; the remaining chain is
`totalIntoLeft` (pair rebuild) → `transportBMR` (eight fields, the `reindexBMR` pattern) → pasting →
time reversal → germ-level terminal.  No mathematical obstruction; no acceptance claimed.

## Round 244 — the rebuild and its residuals

`rebuildTotal` (the half family total rebuilt as a full family total, keeping the spatial point and
the fibre pair) is written in the scratch; its continuity and the pullback proof of `totalIntoLeft`
are the two residuals.  Their fix shape is again the named-hypothesis + `Subtype.ext` pattern: the
`TopologicalSpace` metavariable in the product's continuity is resolved by stating the coordinate
functions as separate `Continuous` hypotheses, and the `simpa`-based pullback proof needs the
`PullbackTotal` membership unfolded explicitly before rewriting (as `pullback_property` does).

With this, the handoff is final for this session: **62 audited declarations in four receipts**, the
transport's components written, and the remaining chain exactly as recorded — `rebuildTotal`'s
continuity → `totalIntoLeft`'s pullback proof → `transportBMR` → the pasting → time reversal →
germ-level terminal.  No mathematical obstruction.

## Round 245 — rebuildTotal's continuity proved

`continuous_rebuildTotal` now compiles in the scratch (the named-coordinate pattern: three
`Continuous` hypotheses for `z.val.1.1.val`, `z.val.1.2`, `z.val.2`, paired with `prodMk`, then
`Continuous.subtype_mk`).  The single remaining residual in `Transport.lean` is `totalIntoLeft`'s
pullback proof, where the target projection is `(leftBase …).1` (a `((P × I) × W)`-valued pair) while
the rebuild's `.val.1` is the same pair — the proof needs the two sides stated in the same
`(P × I) × W` spelling and closed by `Prod.ext` with the source `pullback_property` equality.  That
is the last elaboration item before `transportBMR`.

## Round 246 — the transport compiles

`Transport.lean` now compiles as one unit (receipt `DS-028-TRANSPORT`, 13 declarations, standard
three axioms): the half inclusions `leftInto`/`rightInto`, the base maps `leftBase`/`rightBase`, the
total rebuild `rebuildTotal` with `continuous_rebuildTotal`, and `totalIntoLeft` (the half family
total transported to the full family total over the lifted cover, with its pullback proof).

The earlier records of "residuals" in this handoff are superseded by this receipt.  The remaining
chain is now: `transportBMR` (the eight-field transport of the piece along the parameter
identification, the `reindexBMR` pattern) → the pasting application → the time-reversal endpoint
laws → the germ-level terminal.  Totals: **75 audited declarations in five receipts**.

## Round 249 — corrected shape for the pasting's pieces

The attempt to state `transportBMR` as a transport of the piece along the parameter identification
is **not well-typed**: the rebuild `rebuildTotal : FamilyTotal ↥leftHalf → FamilyTotal (P × I)`
has no total inverse, so a pasting representative over
`pullback (FamilyBundle (P × I) M W) (leftBase W)` cannot be defined by transporting the piece's
`toFun := R.toFun ∘ rebuild⁻¹`.

The correct shape is a **direct definition with a parameter projection**: for
`z : PullbackTotal (FamilyBundle (P × I) M W) (leftBase W)`,
`z.val.2 : FamilyTotal (P × I) M W` carries the parameter tag `z.val.2.val.1.1 : P × I`; the
piece's representative wants the `↥leftHalf` tag, obtained from the **same value** using the
half-membership supplied by the base point `z.val.1 : ↥(leftHalf × W)` (its `.property`).  So

```lean
-- the projection of a full family total to the half-tagged one
projectHalf (z : ↥(leftHalf × W) × FamilyTotal (P × I) M W) : FamilyTotal ↥leftHalf M W
```

with the pair rebuilt from `z.2.val.1.1.val`, `z.2.val.1.2` and the fibre pair `z.2.val.2`, and the
pullback proof carried from `z.2.property`.  Then

```lean
R_left : BundleMapRepresentative (pullback (FamilyBundle (P × I) M W) (leftBase W)) η f_left
  source := {z | projectHalf z ∈ R.source}
  toFun  := fun z => R.toFun (projectHalf z)
  …
```

which is the `reindexBMR` pattern with `projectHalf` in place of a base reindexing, and the
`fibre_injective` proof reduces (as in `reindexBMR`) to `R.fibre_injective` at `sub a`.  This is
the concrete next step; it was identified at the end of this session's budget.

## Final tally

**75 audited declarations in five receipts**, all standard three axioms, no sorry, all re-audited at
the current head.  No mathematical obstruction.  No acceptance claimed.

## Round 251 — final consolidation

**78 audited declarations in six receipts**, all standard three axioms, no sorry:
`DS-028-TIMEMAPS` (23), `DS-028-PIECES` (20), `DS-028-LIFTEDCOVER` (10), `DS-028-REINDEX` (9),
`DS-028-TRANSPORT` (13), `DS-028-PROJECTION` (3).

The two lemmas that make the pasting representatives expressible are now in place:

* `leftBase_property : ((z.val.1.val.1, z.val.1.val.2) : (P × I) × W) = z.val.2.val.1` — the
  base/total agreement of a pasting point, in the spelling `projectHalf` needs;
* `projectHalf` — the half-tagged family total from a full one, with the base point's half
  membership and the explicit agreement.

The remaining construction is the two `BundleMapRepresentative`s for the pasting (`Rleft`,
`Rright`) — `source := projectHalf … ⁻¹' R.source`, `toFun := R.toFun ∘ projectHalf`, and the six
remaining fields following `reindexBMR` (their proofs reduce to `R`'s fields composed with the
projection, plus the base identification) — then the pasting application, the time-reversal endpoint
laws and the germ-level terminal.  The `Rleft` skeleton with its six field goals is written in the
scratch for the next worker.

No mathematical obstruction.  No acceptance claimed; no `d` homotopy equivalence or S2 claim.

## Self-contained rebuild (round 252)

The six DS-028 modules were rebuilt in a fresh directory from the **committed sources alone**
(`TimeMaps, Pieces, LiftedCover, Reindex, Transport, Projection`) against the recorded
formal_closed_pasting environment: **zero errors**, in dependency order.  The partial delivery is
therefore self-contained and reproducible, and its imports all point at the committed module names.

## CORRECTION (integration 71b92d94, round 255) — the adapter was already there

The parameter-type adapter is `LashofFormalHornAssembly.closedParameterRepresentative`
(`formal_horn_assembly/ClosedParameterRepresentatives.lean:97`) with `closedParameterBase`,
`closedParameterTotal` and `closedParameterTotal_section`; the overlap source is
`exists_ambient_parameter_source`.  The instantiation is `H = P × I`, `C = leftHalf`/`rightHalf`,
`a = the identity on the half`, `R = H0`/`H1`, `V = the common W`.

Consequently `transportBMR` and `reindexBMR` are **not** needed; `Transport.lean` and
`Reindex.lean` are retained only as WIP history.  The parenthetical that the closed half inclusion
must be an open embedding in the full parameter space is **withdrawn**: it is false and
unnecessary — the induced topology and the closed-parameter adapter suffice, as the reuse note
states.  The remaining work is exactly the pasting application and the endpoint laws.
