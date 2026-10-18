# DS-012 ambient radialization — target

Scope: `research/git_deepseek/DS-012-ambient-radialization/` only.  This is a specification +
actual Lean construction, not an axiom and not another slide/trumpet project.

## Exact target

`E4 = EuclideanSpace ℝ (Fin 4)`, `P0 = ({0}ᶜ : Set E4)`, `ι` arbitrary with `[Countable ι]`,
original `q : ι → P0`.  Inputs:

* `Function.Injective q`;
* `LocallyFinite (fun i => ({q i} : Set P0))`;
* `∀ i, ‖(q i : E4)‖ < 5/16`.

Output: an actual `H : P0 ≃ₜ P0` with

* `∀ x : P0, 5/16 ≤ ‖(x : E4)‖ → H x = x`;
* `∀ i, ‖(H (q i) : E4)‖ < 5/16`;
* `∀ i j, i ≠ j → Disjoint (posRay (H (q i))) (posRay (H (q j)))` where
  `posRay x = {y : E4 | ∃ t : ℝ, 0 < t ∧ y = t • x}`;
* `∀ ε > 0, {i | ε ≤ ‖(H (q i) : E4)‖}.Finite`.

The core theorem takes an arbitrary positive bound `R` in place of `5/16` (specialization at `5/16`).

## Calibration

`q n = (16*(n+1))⁻¹ • e0` in `P0` (collinear): prove the singleton family is locally finite in
`P0`, all centers are in the bound, and that the produced `H` is not the identity on them (its
outputs are radially separated).  A `Fin 2` version precedes the infinite one.

## Dependency map (exact reused producers)

| step | producer | source |
|---|---|---|
| 1 | `DisjointCorridors.exists_locallyFinite_disjoint_open_thickenings` | `DS003CorridorsReview` (DS-001-DS003-REVIEW receipt `20261018T121304Z`) |
| 2 | elementary metric shrinking (own lemma) | — |
| 3 | `CountableRadialSelection.exists_disjoint_positive_stems` | source `c6951702`, peer FINAL `bdcaa870` |
| 4 | `BoundedFinitePointMove.exists_move_in_open` | accepted `782f2cbc`, frozen peer objects |
| 5 | restrict to `P0` (fixes `0`) | own lemma |
| 6 | `Homeomorph.ofLocallyFiniteClosedCover` | `LocallyFinitePasting` (CL-001 merged) |
| 7 | finite superlevels from LF + compact annuli | own lemma |

`DifferentialGeometry.Topology.Homeomorph.CompactSupportExtension` is available if a chart-supported
transplant is needed; DS-011's independent slide/trumpet/transplant work stays credited separately and
is not extended here.

## Status

- [ ] step 1 neighborhoods
- [x] step 2 small balls (avoid 0, inside the bound) — `exists_ball` (receipt `DS-012-STEP2/20261018T172345Z`)
- [x] step 3 radial selection (with the `e : ι ↪ ℕ` injection) — `exists_radial_selection` (receipt `DS-012-STEP3/20261018T172419Z`)
- [x] step 4 local point moves — `exists_moves` (receipt `DS-012-STEP4/20261018T172459Z`)
- [x] step 5 restriction to `P0` — `exists_punctured`
- [x] step 6 locally finite pasting — `exists_paste` (receipt `DS-012-STEP6/20261018T173312Z`): `H (γ ↦ h i x)` on each closed support, identity outside the union; the choice-based pasted map with the support invariance, the two round trips, and the pointwise continuity (`ContinuousWithinAt.congr_of_eventuallyEq` on the closed support with the `mem_nhds_compl_iUnion` neighbourhood, and the trivial within-filter on the open complement)
- [x] step 7 (core) the first three conclusions — `exists_ambient_radialization_core` (receipt `DS-012-STEP7/20261018T173414Z`): the bound exterior is fixed, the centers stay inside the bound, and the radial images are pairwise disjoint.  Remaining: the finite positive-norm superlevels.
- [x] `Fin 2` calibration — `calibration_fin2` (receipt `DS-012-CAL2/20261018T174503Z`): the two collinear centers `(3/32)e0`, `(1/32)e0`, all four conclusions, and `¬ (H (q2 0) = q2 0 ∧ H (q2 1) = q2 1)` — the output is genuinely radially separated, so `H` cannot fix both.  (The `•`/`/` precedence needs the coefficient parenthesized: `((if … else …) / 32) • e0`.)
- [x] infinite collinear calibration — `calibration_infinite` (receipt `DS-012-INF3/20261018T174648Z`): `qInf n = (1/(16(n+1))) e0`, its local finiteness in `P0` (`qInf_locallyFinite`: the neighbourhood `{‖y‖ > ‖x‖/2}` meets only the finitely many `q n` with `n < 2/‖x‖`), the bound `qInf_bound`, injectivity, the four conclusions, and `¬ (∀ n, H (qInf n) = qInf n)` — the output is genuinely radially separated while all original rays coincide.

## Progress

- [x] step 1 neighborhoods — `exists_neighborhoods` (receipt `DS-012-STEP1/20261018T172258Z`, 12
  declarations): DS003's `exists_locallyFinite_disjoint_open_thickenings` applied to the singleton
  family in `P0` with the bound set; needs `[ParacompactSpace P0]`, which comes from the `EMetricSpace`
  instance (`import Mathlib.Topology.EMetricSpace.Paracompact`) — the earlier probe failed only for
  want of that import.

### Step 6 analysis (round 69)

`isClosed_iUnion_of_locallyFinite` compiles (the support union is closed).  The pasting itself needs
care at the **support boundaries**:

* the local moves are `id` outside the open balls `B i ⊆ U i`, hence in particular on
  `closure (U i) \ U i` (boundary points are outside the open ball), and they map `B i` onto itself
  (`h i` is a bijection fixing `(B i)ᶜ` pointwise), so each `closure (U i)` is invariant;
* the choice-based pasted map (`h (choose hx) x` on the closed union `S = ⋃ closure (U i)`, `x`
  outside) is a bijection with the analogous inverse (the supports are invariant, so the image union
  is `S` again), and the round trips are clean;
* **continuity at the boundary** is the only subtle point: on `U i` the map is `h i`, on `Sᶜ` it is
  the identity, and at `x ∈ closure (U i) \ U i` one has `h i x = x`, so it is continuous there, but
  neither the open-cover nor the closed-cover criterion applies directly (the cover
  `{closure (U i)} ∪ {Sᶜ}` mixes closed pieces with an open complement).  The clean formal route is
  the pointwise argument: near such an `x`, `S` is locally `closure (U i)` (the other closures are
  closed and avoid `x` by local finiteness), so for `y ∈ S` the value is `h i y → h i x = x` and for
  `y ∉ S` it is `y → x`, giving `ContinuousAt`.  This is the next implementation step;
  no `sorry` is committed.

### Step 6 attempt status (round 70)

The full pasting was attempted: the general invariance lemma (`h i '' B = B` from "fixes the
complement"), the invariance of each `closure (U i)`, the choice-based `F`/`G` with their unfolding
lemmas and round trips are all drafted, and the continuity route via
`ContinuousWithinAt.union` (closed support `S` plus its open complement, using
`ContinuousWithinAt.congr` against `h i` resp. `id`) is the right one.  Three mechanical obligations
remain, all in the same pattern:

1. the image witnesses `h i x ∈ h i '' closure (U i)` (rewriting `closure` via the invariance and
   providing the witness) — `Set.mem_image_of_mem` was tried; the remaining mismatch is the
   `EqOn`-style introduction under the rewrite;
2. the membership side conditions of `hG_apply`/`hF_apply` (same witnesses);
3. `isClosed_iUnion_of_locallyFinite` applied to the subtype-indexed family
   `fun j : {j // j ≠ i} => closure (U j)` — the `LocallyFinite` subtype instance needs the
   explicit `LocallyFinite.subtype` form.

No `sorry` is committed; the file's compiled state (19 declarations, steps 1–5 plus the closed-union
lemma) is intact and re-verified (receipts `DS-012-STEP6A-REG/20261018T172741Z` and
`DS-012-STEP6B-REG/20261018T172837Z`).

Round 71 refined the recipe: the support invariance is a general lemma
(`g '' B = B` from `∀ x ∉ B, g x = x`, by injectivity), the membership of images both ways is
`mem_image`/`mem_symm` (via `Set.mem_image_of_mem` + the invariance rewrite), and the "other
supports avoid a neighbourhood" step needs the subtype-indexed family with
`LocallyFinite.comp_injective (Subtype.val_injective)`.  Two of the ingredients now compile (receipt `DS-012-STEP6C/20261018T173022Z`):
`image_eq_of_fixes_compl` (a homeomorphism fixing a set's complement preserves the set) and
`mem_nhds_compl_iUnion` (around a point of one member of a locally finite pairwise disjoint closed
family, the union of the others is closed and avoids the point).  Remaining: the two inclusions of `hinv_cl`
(the rewritten `hmem : h i x ∈ B i` then yields the closure membership) and the `huniq_near`
statement's membership form; the continuity skeleton (`ContinuousWithinAt.union` on `S` and `Sᶜ`) is
in place.

### Step 6: the exact remaining obstruction (round 73)

The `EqOn` route makes **both** within-continuity pieces clean: on `S` the pasted map is `h i`
(`hF_eqOn`, using `huniq` to identify the member containing each point of `S`) and on `Sᶜ` it is
`id`.  The obstruction is the **value equality** required by `ContinuousWithinAt.congr` for the `Sᶜ`
piece when `x ∈ S`:

* if `x ∈ U i` (open, and `U i ⊆ S`), then `Sᶜ` does not accumulate at `x`, the within-filter is
  trivial, and the value equality is not actually needed — the clean fix is to split on
  `x ∈ closure (Sᶜ)` and, in the accumulating case, prove `x ∉ U i` (since `U i` is open and inside
  `S`) hence `x ∉ B i` hence `h i x = x`, which is exactly the required value equality;
* symmetrically for `G`.

Recipe for the next attempt: `by_cases hcl : x ∈ closure (Sᶜ)` around the `Sᶜ` piece, with
`IsOpen.mem_nhds`/`subset_closure` giving `U i ⊆ Sᶜᶜ` and hence `¬ (x ∈ closure (Sᶜ))` when `x ∈ U i`.

Compiled state re-verified at 23 declarations (receipt `DS-012-STEP6C-REG/20261018T173118Z`); no
`sorry` committed.

### Fourth conclusion: status (round 76)

`finite_of_locallyFinite_of_isCompact` compiles: a locally finite family meets a compact set in only
finitely many members (finite subcover of the compact set by the finiteness neighbourhoods of the
local finiteness).  Receipt `DS-012-STEP7-REG/20261018T173929Z`, 26 declarations.

The fourth conclusion of the target (`{i | ε ≤ ‖H (q i)‖}` finite) needs the punctured annulus
`{x : P0 | ‖x‖ ≤ bound ∧ ε ≤ ‖x‖}` to be compact **inside `P0`** and the singleton family of the
images to be locally finite there.  Both are routine in content, but the direct
`Subtype.isCompact_iff` route (image of the subtype set under `Subtype.val`, then the closed subset of
`closedBall 0 bound`) hit **deterministic heartbeat timeouts** (8M) in the elaboration of the image
equality and the compactness rewrite.  The next attempt should avoid the heavy unification:
either prove compactness in `P0` via a shortest explicit `IsCompact.elim_finite_subcover` argument
(the annulus is covered by finitely many pieces of a locally finite closed cover), or transfer the
local finiteness to `E4` first (`LocallyFinite` of the closed supports as `E4`-sets, which is the
needed input and is definitional through the subtype inclusion).

### Fourth conclusion: the engine attempt (round 77)

The formulated engine is:

```
theorem finite_of_isCompact_of_locallyFinite {S : ι → Set P0} (hLF : LocallyFinite S)
    {K : Set E4} (hK : IsCompact K) (hK0 : ∀ x ∈ K, x ≠ 0) :
    {i | (S i ∩ (Subtype.val ⁻¹' K)).Nonempty}.Finite
```

with the ball-cover proof: for each `x ∈ K`, local finiteness at `⟨x, _⟩` gives a `P0`-open `O ⊆`
(finitely many members), a `P0`-ball inside it, hence the `E4`-ball `ball x r` whose `P0`-part still
meets only finitely many members; `K` compact gives a finite subcover of those balls, and every member
meeting `K` meets one of them.

This avoids the `Subtype.isCompact_iff` heartbeat blow-up.  Two mechanical details remain:
`mem_nhds_iff.mp hO`'s component order (`⟨t, t ⊆ s, IsOpen t, x ∈ t⟩`) and the subtype-literal
`⟨x, by simpa using hxP⟩` elaborating without ambiguity.  Compiled state re-verified at 26
declarations (receipt `DS-012-ENGINE-REG/20261018T174041Z`); no `sorry` committed.

### Calibration lemmas (round 79)

Compiled (receipt `DS-012-CAL0/20261018T174415Z`, 33 declarations): `e0 := EuclideanSpace.single 0 1`,
`e0_ne_zero`, `e0_norm` (`‖e0‖ = 1` via `EuclideanSpace.norm_eq` + `Fin.sum_univ_four`), and
**`posRay_smul_e0`**: the rays through two positive multiples of `e0` coincide (the collinearity
input for the "H cannot be the identity" demonstration).

The `Fin 2` calibration itself is still in progress: the subtype literal with the conditional
coefficient `(if i = 0 then 3 else 1) / 32 • e0` needs its nonvanishing proof restructured
(`smul_eq_zero` + `split_ifs`); no `sorry` is committed.

### Infinite collinear family (round 81)

Compiled (receipt `DS-012-INF2/20261018T174603Z`, 48 declarations): `qInf n = (1/(16(n+1))) • e0` in
`P0`, its value and **norm** `‖qInf n‖ = 1/(16(n+1))`, and **injectivity** (the coefficient equality
forces `n = m`).  The subtype literal again needs the parenthesized coefficient
`((1 : ℝ) / (16 * (n + 1))) • e0`.

The **local finiteness** of the singleton family in `P0` is the remaining piece: at `x ≠ 0` with
`r = ‖x‖ > 0`, the open set `{y : P0 | ‖y‖ > r/2}` is a neighbourhood of `x` meeting only the `q n`
with `1/(16(n+1)) > r/2`, which forces `n < 2/r` and hence lies in the finite set
`{n | n < ⌈2/r⌉₊}`.  The arithmetic (`lt_div_iff₀`, `one_div_mul_cancel`, `nlinarith`) is verified in
isolation; the in-file wiring of the neighbourhood membership and the set rewrite is the next step.

### Arbitrary-bound `R` generalization: the scaling reduction plan (round 84)

The delivered core is the exact `5/16` specialization (the contract marks arbitrary `R` as
"preferred").  The uniform generalization is by **scaling reduction**, avoiding a re-run of the
construction:

1. `scaleFun c hc x = ⟨c • x, _⟩` and `scale c hc : P0 ≃ₜ P0` (the inverse scales by `c⁻¹`);
2. `‖scale c hc x‖ = c * ‖x‖` and **`posRay (scale c hc x) = posRay x`** for `c > 0` (positive
   scaling preserves the whole ray);
3. `LocallyFinite.image_homeomorph`: a homeomorphism carries a locally finite family to a locally
   finite family (injective image + open map);
4. with `c := (5/16)/R`, apply the core to `q' := scale c hc ∘ q` (the hypotheses transfer: injective,
   locally finite, and `‖q' i‖ = c‖q i‖ < 5/16`), then set `H := scale c hc ⁻¹ ∘ H' ∘ scale c hc`;
   the four conclusions transfer because scaling preserves rays, norms up to `c`, and the bound
   `R ↔ 5/16`.

Wired and compiled (receipt `DS-012-GEN1/20261018T175014Z`, 58 declarations):

* `posRay_smul`: positive multiples have the same whole ray;
* `LocallyFinite.image_homeomorph`: a homeomorphism carries locally finite families to locally
  finite families (the injective-image/open-map argument);
* `scaleE4 c hc := Homeomorph.smul (Units.mk0 c hc)` (the `Homeomorph.smul` takes a **unit**, not a
  nonzero scalar), with `scaleE4_apply = c • x` and `scaleE4_zero`.

**COMPLETE (receipt `DS-012-GEN3/20261018T175133Z`, 75 declarations)**: `scaleP0` (via
`exists_punctured` on `scaleE4`, which fixes the origin), `scaleP0_norm`, `scaleP0_posRay`, and
**`exists_ambient_radialization_gen (R : ℝ) (hR : 0 < R)`** with all four conclusions — the
arbitrary positive bound required by the contract's preference, by scaling reduction with
`c := (5/16)/R` (the conjugate `S ∘ H' ∘ S⁻¹` structure is `S.trans (H'.trans S.symm)`; the inverse
scaling satisfies `(S⁻¹ y : E4) = c⁻¹ • y`).
