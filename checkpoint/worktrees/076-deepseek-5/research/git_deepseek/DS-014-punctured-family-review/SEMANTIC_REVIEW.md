# DS-014 semantic review

Verdict: **PASS** for the exact quantified statements of
`PuncturedRadialStemFamily.lean` and `PuncturedRegularRayFamily.lean`.
Reviewer: DeepSeek proof engineer. This document audits the source that was
actually compiled in run001; it does not recompile or restate the kernel gate
(`REPORT.md` §3). Both modules are **Codex-authored**; see `REPORT.md` §1 for the
source commits, SHA-256 values and author FINAL receipts.

Notation: `E4 = EuclideanSpace ℝ (Fin 4)`, `P0 = ({0}ᶜ : Set E4)` (written `P`
in the sources), and `stem q = {t • q | 0 < t ≤ 2}` for `q : P0`. All topological
statements below are in the subtype `P0`, not in ambient `E4`.

## 1. Source-level obligations

The review contract asks for:

1. actual stems `(0,2] q_i` that are closed **in P0**, pairwise disjoint, and
   locally finite under the positive-norm-superlevel hypothesis;
2. DS003 actually supplying open disjoint locally finite thickenings containing
   those stems and bounded by `3‖q_i‖`;
3. the second source actually building the literal `RegularRayChart P0 3` family
   with center `q_i`, whole range in the bound, whole ranges pairwise disjoint
   and locally finite, then filling the unchanged `AnchoredFlatChartFamily`
   structure;
4. the explicit infinite `q_n = (a, a², 0, 0)`, `a = 1/(n+1)`, with nonempty
   actual charts;
5. no hidden desired corridors/charts/homeomorphisms and no overclaim about
   arbitrary indices, ambient radialization, original-hole transport, prescribed
   holes or S2.

The sections below map each obligation to the actual Lean declarations.

## 2. The stem is the actual punctured segment, closed in P0

`stem` (lines 16–17) is

```lean
def stem (q : P) : Set P :=
  {x | ∃ t : ℝ, 0 < t ∧ t ≤ 2 ∧ (x : E4) = t • (q : E4)}
```

so it is exactly `(0,2] • q`, with the endpoint `0` excluded by the subtype and
the other endpoint `2` included. `center_mem_stem` (lines 20–22) proves
`q ∈ stem q` using `t = 1`, so no stem is empty.

`isClosed_stem` (lines 25–41) does **not** assert closedness in `E4`. It writes
the stem as the `P0`-preimage of the compact ambient segment

```lean
let f : ℝ → E4 := fun t => t • (q : E4)
stem q = Subtype.val ⁻¹' (f '' Icc (0 : ℝ) 2)
```

The image of `Icc 0 2` under the continuous `f` is compact, hence closed in
`E4`; preimage under the continuous subtype value map is closed in `P0`. In the
reverse inclusion the proof splits off `t = 0`: if `t = 0` then the point is
`0`, contradicting the subtype property, so the witness can be taken with
`0 < t`. Thus the deleted zero is handled exactly once, at the `P0` level. The
ambient segment is compact because `[0,2]` is compact; no properness or
closedness of the stem in `E4` is assumed or claimed.

## 3. Pairwise disjointness from positive-ray separation

`disjoint_stems` (lines 43–51) assumes

```lean
hsep : ∀ a : ℝ, 0 < a → (q : E4) ≠ a • (r : E4)
```

and proves `Disjoint (stem q) (stem r)`. If `x` is in both stems, then
`x = t • q = u • r` with `t,u > 0`; applying `t⁻¹ • ·` gives
`q = (t⁻¹ * u) • r`, and `t⁻¹ * u > 0`, contradicting `hsep`. The argument uses
only the actual stem witnesses and the positive scalar; no closedness, local
finiteness or chart data is used. This is the exact separation hypothesis
consumed later by the corridor and chart producers.

## 4. Local finiteness from positive-norm superlevels

`locallyFinite_stems` (lines 53–69) assumes

```lean
hfinite : ∀ ε : ℝ, 0 < ε → {n : ℕ | ε ≤ ‖(q n : E4)‖}.Finite
```

and proves `LocallyFinite (fun n => stem (q n))` in `P0`. For a point `x : P0`
it uses the open neighbourhood

```lean
U = {y : P0 | ‖(x : E4)‖ / 2 < ‖(y : E4)‖}
```

and the finite set at level `ε = ‖x‖ / 4`. If `stem (q n)` meets `U` at some
`y = t • q n` with `0 < t ≤ 2`, then

```text
‖x‖ / 2 < ‖y‖ = t ‖q n‖ ≤ 2 ‖q n‖,
```

so `‖q n‖ > ‖x‖ / 4`, in particular `n` lies in the finite superlevel at
`‖x‖ / 4`. Hence only finitely many stems meet `U`. The point `x : P0` has
`‖x‖ > 0`, so the constants are positive. This is local finiteness in `P0`, not
in all of `E4`; the deleted zero is exactly the place where finiteness is
recovered from the hypothesis rather than from compactness.

## 5. DS003 actually produces the corridors

`exists_controlled_corridors` (lines 74–93) takes only the original `q`, the
finite-superlevel hypothesis and the positive-ray separation hypothesis. It
applies

```lean
DisjointCorridors.exists_locallyFinite_disjoint_open_thickenings
  (fun n => stem (q n))
  (fun n => {x : P | ‖(x : E4)‖ < 3 * ‖(q n : E4)‖})
  (fun n => isClosed_stem (q n))
  (locallyFinite_stems q hfinite)
  (fun i j hij => disjoint_stems (q i) (q j) (hsep i j hij))
  (fun n => isOpen_lt ... )
```

The four DS003 hypotheses are discharged by the actual preceding lemmas: closed
stems (§2), locally finite stems (§4), pairwise disjoint stems (§3), and open
norm balls. The conclusion is exactly

```lean
∃ O : ℕ → Set P,
  (∀ n, IsOpen (O n)) ∧ (∀ n, stem (q n) ⊆ O n) ∧
  (∀ n, closure (O n) ⊆ {x | ‖x‖ < 3 * ‖q n‖}) ∧
  (∀ i j, i ≠ j → Disjoint (closure (O i)) (closure (O j))) ∧
  LocallyFinite O
```

No corridor, thickening, chart or desired-open-set certificate is an input. The
only geometric input is `q` together with its two stated hypotheses. The bound
is checked separately (lines 88–93): for `x = t • q n` with `0 < t ≤ 2`,

```text
‖x‖ = t ‖q n‖ ≤ 2 ‖q n‖ < 3 ‖q n‖
```

because `q n : P0` gives `0 < ‖q n‖`. The inequality is strict, as required.

The DS003 theorem is applied in the paracompact Hausdorff subtype `P0`; the
compiled term certifies that the required instances are available. The accepted
DS003 source and alias object are the ones recorded in
`evidence/provenance-closure.json`; this review does not re-prove DS003.

## 6. The explicit infinite stem configuration

`calibrationPoint` (lines 108–115) is

```lean
def calibrationPoint (n : ℕ) : P :=
  ⟨radius n • single 0 1 + (radius n)^2 • single 1 1, _⟩
```

with `radius n = ((n : ℝ) + 1)⁻¹` (line 95). Thus, in coordinates,

```text
q_n = (a, a², 0, 0),   a = 1/(n+1),
```

and the first coordinate `a > 0` proves `q_n ≠ 0`, so the point is in `P0`.
`radius_pos` and `radius_le_one` (lines 97–105) supply positivity and `a ≤ 1`.

`calibration_norm_le` (lines 117–126) proves `‖q_n‖ ≤ 2a` by the triangle
inequality. `calibration_finite` (lines 128–141) proves the positive-norm
superlevel is finite: from `ε ≤ ‖q_n‖ ≤ 2a` it gets `ε ≤ 2/(n+1)`, chooses
`N > 2/ε`, and shows `n < N`. `calibration_separated` (lines 143–156) proves
positive-ray separation: if `q_i = c • q_j` with `c > 0`, comparing coordinates
0 and 1 gives `a_i = c a_j` and `a_i² = c a_j²`; eliminating `c` gives
`a_i(a_i - a_j) = 0`, hence `a_i = a_j` (as `a_i > 0`), hence `i = j` by
injectivity of `n ↦ 1/(n+1)`. The proof is stronger than required in that it
does not use `0 < c` for the coordinate comparison; the positive-ray hypothesis
is still the one instantiated.

`infinite_calibration` (lines 160–170) instantiates
`exists_controlled_corridors` at this actual `q`. It returns the open corridors
with the center `q_n` in its own corridor (via `center_mem_stem`), the whole stem
contained, the norm bound, pairwise disjoint closures, and local finiteness.
This is a genuine infinite family, not an empty or single-point fixture.

## 7. The actual RegularRayChart family

`assemble` (ray source, lines 15–38) starts from the produced corridors `O` and
their four properties, and for each `n` chooses

```lean
r n : RegularRayChart P 3
```

with `r n.center = q n` and `range (r n).F ⊆ O n`, using

```lean
PureEndCorridor.exists_regular_in_radial_corridor (q n) (O n) (hO n) (hS n)
```

(lines 22–23). This is the actual chart construction from the accepted
single-corridor producer; `assemble` receives no chart family as an argument.
The resulting facts are:

- **Center:** `(r n).center = q n` (`hcenter`).
- **Whole range in the bound:** for `x ∈ range (r n).F`, the range is contained
  in `O n`, hence `x ∈ closure (O n)`, hence `‖x‖ < 3‖q n‖` by `hbound`
  (lines 26–29). This uses `range (r n).F`, not a tube or a subdomain.
- **Pairwise disjoint whole ranges:** `range (r i).F` and `range (r j).F` are
  contained in the respective closures, whose disjointness is `hdisj`
  (lines 30–34).
- **Local finiteness of whole ranges:** `hLF.subset hrange` (line 25), where
  `hLF : LocallyFinite O` and `hrange : ∀ n, range (r n).F ⊆ O n`. A subset of
  a locally finite family is locally finite; this is applied to the entire
  range, not only to a tube.

`exists_regular_ray_family` (lines 40–53) obtains `O` from
`PuncturedRadialStemFamily.exists_controlled_corridors` and invokes `assemble`.
It therefore has exactly the stated center/bound/disjointness/local-finiteness
conclusion, with no hidden extra hypothesis.

## 8. The literal AnchoredFlatChartFamily is filled

`exists_anchored_family` (lines 55–70) constructs

```lean
F : RayTubeChartFamily P 3 ℕ :=
  { chart := fun n => (r n).toRayTubeChart
    hdisj := ...
    hlf := ... }
let A := F.toAnchoredFlatChartFamily hl
```

where `hl : LocallyFinite (fun n => range (r n).F)` is the full-domain local
finiteness from §7. The returned term has type
`LashofTubeAssembly.AnchoredFlatChartFamily P 3 ℕ` (the unchanged structure) and
the conclusion

```lean
(∀ n, A.p n = q n) ∧
(∀ n, A.U n ⊆ {x | ‖x‖ < 3 * ‖q n‖}) ∧
(∀ i j, i ≠ j → Disjoint (A.U i) (A.U j)) ∧
LocallyFinite A.U
```

The proof returns the same `hc`, `hb`, `hd`, `hl` at `A`; Lean's acceptance of
the structure-typed term is the check that `A.U` is the whole chart range, not a
tube-only substitute. In particular the local-finiteness argument passed to
`toAnchoredFlatChartFamily` is the full-domain one, and the point fields `A.p`
are exactly the original `q n`. No chart, frame, width or desired-family
certificate is an input to this theorem.

## 9. The explicit infinite calibration in the ray module

`infinite_calibration` (ray source, lines 74–85) obtains the explicit corridors
from the stem module's `infinite_calibration`, calls `assemble` at
`calibrationPoint`, and returns

```lean
∃ r : ℕ → RegularRayChart P 3,
  (∀ n, (r n).center = calibrationPoint n) ∧
  (∀ n, range (r n).F ⊆ {x | ‖x‖ < 3 * ‖calibrationPoint n‖}) ∧
  (∀ i j, i ≠ j → Disjoint (range (r i).F) (range (r j).F)) ∧
  LocallyFinite (fun n => range (r n).F) ∧
  (∀ n, (range (r n).F).Nonempty)
```

Nonemptiness is witnessed by `(r n).F (1, 0)` and `mem_range_self`, so the
charts are genuinely populated. The centers are the actual `q_n` of §6, not a
free parameter or an empty fixture.

The anchored producer is stated for an arbitrary `q` satisfying the same two
hypotheses. Applying it to `calibrationPoint calibration_finite
calibration_separated` is immediate; the source states the explicit infinite
witness in the regular-chart form. This is a presentation choice, not a missing
proof obligation under the contract.

## 10. No hidden inputs, weakened output or overclaim

The following are absent from both modules:

- no parameter of type `RegularRayChart`, `RayTubeChartFamily`,
  `AnchoredFlatChartFamily`, corridor family, homeomorphism or ideal chart;
- no `sorry`, `admit`, `sorryAx`, custom axiom, `unsafe`, `partial` or
  `implemented_by`;
- no `IsClosed`/`LocallyFinite` assertion about the stems in ambient `E4`;
  the closedness and local finiteness are in `P0` throughout;
- no arbitrary-index claim: every family theorem is `ℕ`-indexed;
- no claim of ambient radialization, original-manifold transport, a prescribed
  whole hole, or S2;
- no replacement of the literal `AnchoredFlatChartFamily` structure or its
  `A.p` fields.

The kernel audit (27 declarations, all stored = indexed, standard-three
transitive axioms, strict safe flags) is the machine check behind the last two
points; the source inspection above is the semantic check.

## 11. Prerequisites actually used

- **DS003 L1** `d5dd0eb88af8f6919b122ad35028ce7003b3a15e`, source SHA
  `2ae3af06aaee1cd1a03894a290d511e018292db6223f1fde785b93d5dca0aeda`,
  alias object `DS003CorridorsReview` SHA
  `144b27729359f3198838284b8191cc46bfed433f5ba41295406d65c79cac8e13`.
  It supplies exactly the closed/disjoint/local-finite open-thickening theorem
  used in §5; it is not re-proved here.
- **PureEndCorridor L1** `b8fb3f3fbc2e1e1448144fcf01682737bda731b0`, source SHA
  `b6bd84f670bc55a20d95c6f40f1a538177b73fa02c3106d6391e6c02b2dc15c6`,
  object SHA `46db24116d4964f7f7697938a41665b77ed6438165f8b19541e814b9a1259c6d`.
  It supplies `exists_regular_in_radial_corridor`, the actual chart construction
  used in §7; it is not re-proved here.

Both prerequisite commits exist in the shared history and their recorded source/
object hashes were confirmed by the provenance closure. The review does not
claim their authorship.

## 12. Adversarial edge cases checked

- **Deleted endpoint:** `Icc 0 2` includes `0`, but the `P0` subtype removes the
  only point that would make the stem non-closed in `E4`; the reverse-inclusion
  proof explicitly eliminates `t = 0`.
- **Zero center:** impossible because every `q : P0` has `q ≠ 0`; the bound
  proof uses `0 < ‖q n‖`.
- **Strict bound:** `t ≤ 2` gives `‖t q‖ ≤ 2‖q‖`, and `2‖q‖ < 3‖q‖` because
  `‖q‖ > 0`.
- **Positive-ray separation:** used only with positive scalar in
  `disjoint_stems`; the explicit calibration proves the stronger coordinate
  separation.
- **Finite superlevels:** the local-finiteness neighborhood uses `‖x‖/2` and
  the finite level `‖x‖/4`; the two inequalities compose without an endpoint
  error.
- **Whole range vs tube:** the bound, disjointness and local finiteness are
  proved for `range (r n).F`, and `hLF.subset` upgrades the corridor local
  finiteness to the whole ranges. The anchored structure receives that same
  full-domain local finiteness.
- **Nonempty infinite charts:** `(r n).F (1,0)` is an explicit point of the
  range.
- **No ambient closedness slide:** `IsClosed (stem q)` is a statement about the
  subtype `P0`; no `IsClosed` in `E4` is asserted.

## 13. Remaining boundary

This PASS is limited to the two reviewed modules and their accepted
prerequisites. It does not supply a global original-center family, an ambient
radialization, transport of an original hole or manifold, a prescribed
whole-hole family, S2, or the Freedman topological 4D Poincare theorem. Root
integration and the actual integration gate remain separate and are not
pre-claimed by this review.
