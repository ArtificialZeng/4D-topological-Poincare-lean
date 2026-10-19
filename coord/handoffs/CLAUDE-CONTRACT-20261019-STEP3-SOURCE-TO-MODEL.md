# Claude source-to-model contract for Step 3 (CL-003-TWOSTAGESHRINK continuation, root update `bd36cf7e`)

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. Model ID `claude-opus-5-5`, effort `max`.

Bounded reading: Freedman 1982 §6, printed pp. 405–409 (`freedman1982.txt` lines 2040–2200: gaps, holes, gaps⁺,
diagonal boxes, the disks and their properties (1)–(4)), together with pp. 425–433 already read. No Lean was written:
the first producer turned out NOT to be well-specified against the current model, and root's rule is to report such
a gap exactly rather than invent a definition.

## Source objects (exact)

- Diagonal boxes `B^j_k` (p. 406): the components of `𝔅_k`, at depth `k` of `X_k ⊂ … ⊂ X_1 ⊂ D' × D²` and at a
  `k`-th middle third of the `[0,1]` coordinate. Upper diagonal boxes `B^j_{k-1,k}` are the components of
  `X_{k-1} ∩ D' × S¹ × (closed k-th middle thirds)`. Each is `≅ S¹ × D³` and meets exactly one dyadic level
  `D' × ∂D² × {level}` in a solid torus `b^j_k` (resp. `b^j_{k-1,k}`).
- Disks (pp. 406–409): `Δ^j_k` is an immersed disk, with only clasp singularities, with `∂Δ^j_k = c^j_k`, the core
  circle of `b^j_k`, inside `b^j_{k-1,k}`. Remove a collar to get `δ^j_k`, and set `d^j_k = δ^j_k + θ^j_k(δ^j_k)`, a
  graph in the radial `[0,1]` coordinate. The function θ resolves each clasp (increasing on one arc, decreasing on
  its partner). On the preimages of the next solid tori it takes Cantor-set values, and the sub-induction makes the
  levels distinct.
- Properties (1)–(4), p. 407:
  1. `d^j_k` is embedded in `A − J_k`;
  2. the disks are pairwise disjoint;
  3. each disk meets each Whitehead continuum in at most one point;
  4. each continuum meets at most one disk.
- Role (p. 406): the disks "attach to and kill the fundamental group of the holes", and gaps⁺ = gaps ∪ disks are
  cellular.
- Type II element (p. 425): `B ∪ d ∪ hairs`, with `d ∩ B = ∂d = S¹ × {point of ∂D²} × {1/2}`, a LONGITUDE of `B`.
  Hence `B ∪ nbhd(d) ≅ S¹ × D³ ∪ (2-handle along a longitude) ≅ D⁴`. That is why `Q` is a cone and its base is `S³`
  divided by the continua in `S¹ × D² × {0,1}` (pp. 429–430).

## Mismatch with the current model (exact)

- The model's selected disks are MERIDIAN plane disks `threadDisk e i = chart_i '' (relPlane ∩ solidTorus 2)`. They
  lie INSIDE their tori `chart_i '' solidTorus 2 ≅ S¹ × D³`. Their boundary circle lies in a 2-sphere fibre of
  `∂(S¹ × D³)`, so it is null-homotopic in the boundary; it is not a longitude.
- Consequences:
  - torus ∪ disk = the torus, so no `π₁` is killed and no cellular gap⁺ arises;
  - Step 3's elements `Q_i` (cones on `S³`) cannot be formed from these disks by adding boxes;
  - the model has no diagonal boxes at all.
- The shift map moves child levels near the clasp by up to `1/16`, so the model's levels are not Freedman's product
  `X^e_k × I_e` with middle thirds. A diagonal box therefore has no direct counterpart as a level band of the
  current stages.
- What remains valid: `exists_two_stage_shrink` and the whole model chain (29 terminals, `20d8c49a`) are correct
  theorems about the MODEL decomposition. Their disk family threads continua like (3)–(4), which supported the
  Step 2 mechanics. But it is not Freedman's `{d^j_k}`, so it does not supply Freedman's `D(α⁻)` or Step 3.

## Decision needed from root

1. Remodel the stages in Freedman's product form `X^e_k × I_e`, with middle-third Cantor levels and no strand shift.
   Diagonal boxes, solid tori `b`, core circles `c` and the disks `Δ`, `θ`, `d` are then direct; the clasp lives in
   the 3D factor and is resolved by θ.
2. Or keep the current shifted model and add, per child, an explicit longitude-spanning disk bounded by a longitude
   of the child torus in the parent region, embedded by a level function, with (1)–(4) re-proved. Here the boxes
   would be the child tori themselves.

Either way, the per-disk Lemma 8.1, flatness and nullity must be re-proved for graph disks. Freedman's argument
unclasps away from `d` and then applies an ambient isotopy that is the identity near `d`. The generic machinery
carries over unchanged: `exists_nullQuotient`, `nearHomeomorphismRel_restrictPiece(_off)`, the compact-domain
pattern, and `largeFiberValues_finite_of_nullFamily`.

## First producer once the route is chosen

Route 1: for the model child's core curve, an explicit immersed spanning disk `Δ` with one clasp inside the parent's
level slice (a 3D solid torus), with its exact clasp locus. That is the nonvacuous geometric input to `d = δ + θ(δ)`.

Route 2: the same disk, bounded by a longitude of the child's 4D torus.

Downstream consumers: properties (1)–(4), then Lemma 8.1 for `d`, flatness of `α₁(d)`, the Step 2 quotient
(existing generic), and Step 3 (`Q` cone, `StarLikeChart`, after Theorem 7.4 Addenda C and E).

## Not claimed

Any new producer; Steps 1–3 for Freedman's actual decomposition; Casson identification; DET; Poincaré.
